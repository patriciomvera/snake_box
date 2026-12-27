import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s19689 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 1098966829294845966) (lf 122889) (lf 122889)) (node (lf 2105521) (lf 1125977980355788814) (lf 2105521) (lf 2105521)) (node (lf 139654017433774) (lf 1126030756914511914) (lf 139654017433774) (lf 139654017433774)) (lf 7822320290746845429784)) (node (node (lf 50031738724379) (lf 1157536168062566468) (lf 50031738724379) (lf 50031738724379)) (node (lf 43435743043599) (lf 137447141097492) (lf 43435743043599) (lf 43435743043599)) (lf 114852675792889672658288700) (lf 7379535385880762466334)) (node (node (lf 1342130966965354539) (lf 2818736136) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16577650887) (lf 891820483057057818) (lf 16577650887) (lf 16577650887)) (lf 3260711) (lf 8855364992568851546158)) (node (node (lf 12416524441) (lf 909835981346619400) (lf 12416524441) (lf 12416524441)) (node (lf 1056857) (lf 137447141097510) (lf 1056857) (lf 1056857)) (lf 3342691) (lf 9372081008709192351820))) (node (node (node (lf 42333143965709) (lf 17247387674) (lf 42333143965709) (lf 42333143965709)) (node (lf 118211393167559) (lf 9076689875064563744782) (lf 118211393167559) (lf 118211393167559)) (node (lf 1675405039931916340) (lf 1099005860212703282) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9297870667660967264284)) (node (node (lf 990895282853224588) (lf 1157552661139882058) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 131405532717199) (lf 1107994367903711252) (lf 131405532717199) (lf 131405532717199)) (lf 1056895) (lf 9150566932148176764958)) (node (node (lf 104465417232526) (lf 130849265893384) (lf 104465417232526) (lf 104465417232526)) (node (lf 1794139) (lf 130849266352154) (lf 1794139) (lf 1794139)) (lf 3326259) (lf 9371765743541136310324)) (node (node (lf 16778772667) (lf 1126030756914511880) (lf 16778772667) (lf 16778772667)) (node (lf 1712289) (lf 1071965570347876390) (lf 1712289) (lf 1712289)) (lf 3424633) (lf 9372063014101892137072))) (node (node (node (lf 113261375783055) (lf 141300532297766) (lf 113261375783055) (lf 113261375783055)) (node (lf 972891882211819716) (lf 111055640674324) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114800375) (lf 9076870049835984470086) (lf 17114800375) (lf 17114800375)) (lf 8043600157037493141532)) (node (node (lf 1351717) (lf 1157562559160598638) (lf 1351717) (lf 1351717)) (node (lf 14027448521) (lf 891802890870751258) (lf 14027448521) (lf 14027448521)) (lf 3514795) (lf 8855364989270316662824)) (node (node (lf 11879653521) (lf 108856349081608) (lf 11879653521) (lf 11879653521)) (node (lf 6241869901) (lf 1125990074983694372) (lf 6241869901) (lf 6241869901)) (lf 3162443) (lf 9371900852629469298742)) (node (node (lf 4228341815) (lf 9224263826554996965388) (lf 4228341815) (lf 4228341815)) (node (lf 131957033337000) (lf 1108013059601661990) (lf 131957033337000) (lf 131957033337000)) (lf 3473791) (lf 141300532297736))) (node (node (node (lf 1243039680132481045) (lf 134151224066090) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1679437) (lf 108856349081620) (lf 1679437) (lf 1679437)) (lf 69827377979499) (lf 9150566931048665137180)) (node (node (lf 57727112241161) (lf 738668406630367240) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400632852) (lf 135247849373722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3490073) (lf 8855256906177794457646)) (node (node (lf 134153036538020) (lf 137447141097480) (lf 134153036538020) (lf 134153036538020)) (node (lf 8523604059) (lf 9224263839749136498724) (lf 8523604059) (lf 8523604059)) (lf 3391829) (lf 9371900854828492554298)) (node (node (lf 499761) (lf 738668406764765198) (lf 499761) (lf 499761)) (node (lf 16913105068) (lf 909835981346619434) (lf 16913105068) (lf 16913105068)) (lf 9372026932528314974224) (lf 1157555955514064908)))) (node (node (node (node (lf 581647) (lf 10804838420) (lf 581647) (lf 581647)) (node (lf 1459212463857270853) (lf 78070828843022) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 13577380161131920359472) (lf 1098986069003108402) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6346391615862070296604)) (node (node (lf 1270064576834289691) (lf 1098986072023400516) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 61029271330831) (lf 5503336468) (lf 61029271330831) (lf 61029271330831)) (lf 16980599005) (lf 7896044219945569435678)) (node (node (lf 11068316686594672508940) (lf 111055640625160) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8120901717) (lf 1098986069003108378) (lf 8120901717) (lf 8120901717)) (lf 3244331) (lf 8855392014166615818286)) (node (node (lf 67624059232283) (lf 1126008766681628680) (lf 67624059232283) (lf 67624059232283)) (node (lf 1827033) (lf 5503336486) (lf 1827033) (lf 1827033)) (lf 3457393) (lf 9150666037728258162766))) (node (node (node (lf 112711552966797) (lf 141302814277658) (lf 112711552966797) (lf 112711552966797)) (node (lf 1646665) (lf 1044913185855520782) (lf 1646665) (lf 1646665)) (node (lf 139104933028053) (lf 9224263857341322543172) (lf 139104933028053) (lf 139104933028053)) (lf 6641602571436743295004)) (node (node (lf 52231030431771) (lf 1157562556744679498) (lf 52231030431771) (lf 52231030431771)) (node (lf 8781650092566125297862) (lf 1071967769371164692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105599) (lf 7379481348182792060968)) (node (node (lf 3288719405) (lf 90162503909384) (lf 3288719405) (lf 3288719405)) (node (lf 67626072694859) (lf 1126027458379579418) (lf 67626072694859) (lf 67626072694859)) (lf 3408193) (lf 8043735278220454035508)) (node (node (lf 8389107771) (lf 9002650696090946486284) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642313) (lf 111056177938470) (lf 66528037642313) (lf 66528037642313)) (lf 3187075) (lf 88520082333708))) (node (node (node (lf 82209907429036952849072140) (lf 141303216980006) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1044953874766045380) (lf 135247849275412) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 140204444672183) (lf 1098989367538106442) (lf 140204444672183) (lf 140204444672183)) (lf 7600896313666168111132)) (node (node (lf 99517413531813) (lf 639588113840177160) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432081) (lf 1098968476816801818) (lf 14027432081) (lf 14027432081)) (lf 3408145) (lf 9372026945722454507560)) (node (node (lf 168229171806259) (lf 134148203528200) (lf 168229171806259) (lf 168229171806259)) (node (lf 6241820701) (lf 1098968476816850980) (lf 6241820701) (lf 6241820701)) (lf 3342667) (lf 9150666024534118629430)) (node (node (lf 4228309023) (lf 78068144308238) (lf 4228309023) (lf 4228309023)) (node (lf 7449960491) (lf 1126034055449444390) (lf 7449960491) (lf 7449960491)) (lf 6641530507245635469328) (lf 141302814277640))) (node (node (node (lf 1761433) (lf 141304022384682) (lf 1761433) (lf 1761433)) (node (lf 12249052440094493409292) (lf 134148203528212) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 69827243499579) (lf 9372080982320913285148)) (node (node (lf 89464347826477860678565896) (lf 882783596853706760) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1098999269854716100) (lf 108856349114394) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3391773) (lf 7600896323561772761134)) (node (node (lf 11437512784544570728486) (lf 5503336456) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8523603999) (lf 9224281854147646013476) (lf 8523603999) (lf 8523603999)) (lf 3375457) (lf 9371927876426256826426)) (node (node (lf 96718788214909369626001440) (lf 9076536752677232869390) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826572574799) (lf 1107994367903711274) (lf 69826572574799) (lf 69826572574799)) (lf 6862891440528599253016) (lf 88520215707662)))) (node (node (node (node (lf 4899151881) (lf 17247649812) (lf 4899151881) (lf 4899151881)) (node (lf 117111747322053) (lf 1125977980355821582) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056437) (lf 1071965570347876402) (lf 2056437) (lf 2056437)) (lf 7379409283991684235292)) (node (node (lf 51129237069845) (lf 1157536168196784198) (lf 51129237069845) (lf 51129237069845)) (node (lf 114912858300559) (lf 135247849472020) (lf 114912858300559) (lf 114912858300559)) (lf 69826975227999) (lf 9297996769550045495326)) (node (node (lf 11611185293) (lf 2550349832) (lf 11611185293) (lf 11611185293)) (node (lf 8120901657) (lf 1071965570347876378) (lf 8120901657) (lf 8120901657)) (lf 3391789) (lf 9371909855430677545006)) (node (node (lf 32439015923739) (lf 1107996566926999560) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810649) (lf 909834881834975270) (lf 1810649) (lf 1810649)) (lf 3178869) (lf 9372026969911710318676))) (node (node (node (lf 1171471) (lf 141304022384666) (lf 1171471) (lf 1171471)) (node (lf 57729259970569) (lf 9076870019049658892302) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135043461982617780) (lf 9003056050843736145988) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 6862972507520915324956)) (node (node (lf 270367) (lf 141303753916498) (lf 270367) (lf 270367)) (node (lf 7583965263) (lf 135247849734164) (lf 7583965263) (lf 7583965263)) (lf 3187075) (lf 9297942731852075089960)) (node (node (lf 3288670225) (lf 891802890870751240) (lf 3288670225) (lf 3288670225)) (node (lf 138003676356811) (lf 882795691481808932) (lf 138003676356811) (lf 138003676356811)) (lf 3522881) (lf 9372026952319524274228)) (node (node (lf 4094009373) (lf 76971317182476) (lf 4094009373) (lf 4094009373)) (node (lf 1621361844068098120) (lf 1107996566926999590) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391869) (lf 10804690952))) (node (node (node (lf 7674638256168252850316) (lf 17247387690) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1486246156383649867) (lf 891802890870751252) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1144050661371592886) (lf 9224444004624952574026) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9150422815860589019164)) (node (node (lf 30239724216359) (lf 882782497342062600) (lf 30239724216359) (lf 30239724216359)) (node (lf 185823237144659) (lf 3355754522) (lf 185823237144659) (lf 185823237144659)) (lf 3522833) (lf 9372026947921477763116)) (node (node (lf 64324987412501) (lf 107756703268872) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853205) (lf 7305793448880598712356) (lf 14832853205) (lf 14832853205)) (lf 3359055) (lf 9372080996614564446262)) (node (node (lf 8523341855) (lf 1125977980355641358) (lf 8523341855) (lf 8523341855)) (node (lf 16980517069) (lf 130849266090026) (lf 16980517069) (lf 16980517069)) (lf 6862900443329807499280) (lf 135250735710216))) (node (node (node (lf 1253401) (lf 17247649842) (lf 1253401) (lf 1253401)) (node (lf 112713566560397) (lf 107756703268884) (lf 112713566560397) (lf 112713566560397)) (lf 16980599003) (lf 8043555122140730982430)) (node (node (lf 1044936280432255140) (lf 1044913185854963720) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 134155184283844) (lf 130849266024474) (lf 134155184283844) (lf 134155184283844)) (lf 3178789) (lf 9150422825756193669166)) (node (node (lf 3825639449) (lf 137447141163016) (lf 3825639449) (lf 3825639449)) (node (lf 14967038159) (lf 107756703268902) (lf 14967038159) (lf 14967038159)) (lf 3490145) (lf 9298276008120105762874)) (node (node (lf 1548473) (lf 882783596853903374) (lf 1548473) (lf 1548473)) (node (lf 69826438094895) (lf 1098989367538040874) (lf 69826438094895) (lf 69826438094895)) (lf 7822131139562495524888) (lf 88520215904270)))) (node (node (node (node (lf 40134926016521) (lf 137449758998548) (lf 40134926016521) (lf 40134926016521)) (node (lf 14228750533) (lf 1125977980355887118) (lf 14228750533) (lf 14228750533)) (node (lf 68727597867093) (lf 1071967769371164722) (lf 68727597867093) (lf 68727597867093)) (lf 7895918118056491204636)) (node (node (lf 85837127663781805736230924) (lf 1157559257941311558) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 131405532717255) (lf 1071964470836232212) (lf 131405532717255) (lf 131405532717255)) (lf 9445881521099733975230) (lf 8043708244528061857822)) (node (node (lf 61026049810471) (lf 108856348983304) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564368585) (lf 111056177938458) (lf 14564368585) (lf 14564368585)) (lf 3162419) (lf 9371927869829187059758)) (node (node (lf 12752224443) (lf 134148203888648) (lf 12752224443) (lf 12752224443)) (node (lf 1777873) (lf 1126007667169984550) (lf 1777873) (lf 1777873)) (lf 3211639) (lf 9372026973210245202010))) (node (node (node (lf 43433863553039) (lf 10804871206) (lf 43433863553039) (lf 43433863553039)) (node (lf 119310502125765) (lf 2550349844) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528440148023) (lf 9224281872839343685702) (lf 66528440148023) (lf 66528440148023)) (lf 7822230220953321111580)) (node (node (lf 1319071) (lf 1157560359734657128) (lf 1319071) (lf 1319071)) (node (lf 5436448785) (lf 90162503909402) (lf 5436448785) (lf 5436448785)) (lf 3350935) (lf 9297996775047603634216)) (node (node (lf 11879702673) (lf 1107975676205760520) (lf 11879702673) (lf 11879702673)) (node (lf 1126021967399051466) (lf 1044925280483065892) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293509) (lf 7822347328837284118582)) (node (node (lf 12685058221) (lf 891789696731332620) (lf 12685058221) (lf 12685058221)) (node (lf 132506789159081) (lf 134148203888678) (lf 132506789159081) (lf 132506789159081)) (lf 3506557) (lf 17247289352))) (node (node (node (lf 46732801155093) (lf 10805198890) (lf 46732801155093) (lf 46732801155093)) (node (lf 119860593524939) (lf 1107975676205760532) (lf 119860593524939) (lf 119860593524939)) (node (lf 9445854497302812229816) (lf 1126034055449444434) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043699236229295472668)) (node (node (lf 1324087980348211239) (lf 1098955282677071880) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 64327135158341) (lf 5503238170) (lf 64327135158341) (lf 64327135158341)) (lf 3326229) (lf 7379517380278345973806)) (node (node (lf 103366442524836) (lf 127550328487944) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804045) (lf 7453376408669798318116) (lf 14832804045) (lf 14832804045)) (lf 3227987) (lf 9298086856935755857978)) (node (node (lf 516157) (lf 891790796242763790) (lf 516157) (lf 516157)) (node (lf 16913400012) (lf 1044942872669356074) (lf 16913400012) (lf 16913400012)) (lf 8043618164838932889616) (lf 88520081440780))) (node (node (node (lf 84628054252200188107194376) (lf 141303753916466) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 13758931085) (lf 127550328487956) (lf 13758931085) (lf 13758931085)) (lf 2072701) (lf 7822230222052832739358)) (node (node (lf 58827831877675) (lf 1125977980355592200) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415303) (lf 108856349179930) (lf 135804250415303) (lf 135804250415303)) (lf 3309861) (lf 8855337970971087274030)) (node (node (lf 12416639145) (lf 1071964470836232200) (lf 12416639145) (lf 12416639145)) (node (lf 778329) (lf 127550328487974) (lf 778329) (lf 778329)) (lf 3195235) (lf 9150512912042392404040)) (node (node (lf 1515697) (lf 1044913185855160334) (lf 1515697) (lf 1515697)) (node (lf 140203773255855) (lf 134148203888682) (lf 140203773255855) (lf 140203773255855)) (lf 8043591147639215128600) (lf 1157533965415399438))))) (node (node (node (node (node (lf 319497) (lf 1157560353694859278) (lf 319497) (lf 319497)) (node (lf 2105505) (lf 78068681359374) (lf 2105505) (lf 2105505)) (node (lf 1974385) (lf 1126034055449444394) (lf 1974385) (lf 1974385)) (lf 9372026936926361485336)) (node (node (lf 50031738740763) (lf 141300398178372) (lf 50031738740763) (lf 50031738740763)) (node (lf 52232104534031) (lf 107756703334420) (lf 52232104534031) (lf 52232104534031)) (lf 14020102025499227422780) (lf 7527109338470707314718)) (node (node (lf 1342130966965370923) (lf 3355607048) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1108007568621101254) (lf 909834881834975258) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3506473) (lf 9150512897748741242926)) (node (node (lf 16711622825) (lf 108857154650120) (lf 16711622825) (lf 16711622825)) (node (lf 1056849) (lf 107756703334438) (lf 1056849) (lf 1056849)) (lf 3211625) (lf 8855401038958056620110))) (node (node (node (lf 42334217707533) (lf 108862456250394) (lf 42334217707533) (lf 42334217707533)) (node (lf 13826064583) (lf 9224263827654508593166) (lf 13826064583) (lf 13826064583)) (node (lf 1675407238955171892) (lf 1126030756914511922) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 9371657643955939688476)) (node (node (lf 1302559) (lf 1157555959674814538) (lf 1302559) (lf 1302559)) (node (lf 131406606491847) (lf 1126008766681628692) (lf 131406606491847) (lf 131406606491847)) (lf 1056893) (lf 9298140884738121613342)) (node (node (lf 130854635831471) (lf 134148203429896) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232909905947) (lf 134148203888666) (lf 52232909905947) (lf 52232909905947)) (lf 3391797) (lf 7822257255745224917044)) (node (node (lf 4094124085) (lf 1126035154961088520) (lf 4094124085) (lf 4094124085)) (node (lf 9445732885817342951584) (lf 1098987168514752550) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251) (lf 9372081028500401651824))) (node (node (node (lf 113261375897743) (lf 141300800765990) (lf 113261375897743) (lf 113261375897743)) (node (lf 1044949476249747652) (lf 5503139860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712130775) (lf 9224444002425929318470) (lf 16712130775) (lf 16712130775)) (lf 9371765730346996776988)) (node (node (lf 160531650773029) (lf 1157560360539963508) (lf 160531650773029) (lf 160531650773029)) (node (lf 16174948559) (lf 909817289648668698) (lf 16174948559) (lf 16174948559)) (lf 3547567) (lf 9150512894450206359592)) (node (node (lf 16174686377) (lf 111055640772616) (lf 16174686377) (lf 16174686377)) (node (lf 8389369947) (lf 882795691481841700) (lf 8389369947) (lf 8389369947)) (lf 3244363) (lf 8855401025763917086774)) (node (node (lf 4228341807) (lf 9002920912068589207564) (lf 4228341807) (lf 4228341807)) (node (lf 1117024664621220008) (lf 1126027458379579430) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539327) (lf 141300800765960))) (node (node (node (lf 1243039680132513813) (lf 141303619682346) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 42336231399437) (lf 111055640772628) (lf 42336231399437) (lf 42336231399437)) (lf 69827377979483) (lf 9298140883638609985564)) (node (node (lf 57727112224777) (lf 78067875823624) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400518164) (lf 137447141064730) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522841) (lf 9150404811357684154414)) (node (node (lf 1098981675520925860) (lf 107756703334408) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087583) (lf 909817290185850916) (lf 6376087583) (lf 6376087583)) (lf 3424597) (lf 8855419042361449857082)) (node (node (lf 466993) (lf 738668407570071566) (lf 466993) (lf 466993)) (node (lf 1957999) (lf 108857154650154) (lf 1957999) (lf 1957999)) (lf 9372080975723843518480) (lf 1098966829160628236)))) (node (node (node (node (lf 581671) (lf 108862456250388) (lf 581671) (lf 581671)) (node (lf 178125984563269) (lf 1071934784022069262) (lf 178125984563269) (lf 178125984563269)) (node (lf 16175194345) (lf 1126007667169984562) (lf 16175194345) (lf 16175194345)) (lf 6420178592157042720796)) (node (node (lf 1286173) (lf 1157559257807093828) (lf 1286173) (lf 1286173)) (node (lf 100948774286038799349235726) (lf 127550328553492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9445872513900345000124) (lf 8043618172535514284062)) (node (node (lf 11068316686594672459788) (lf 134148203380744) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5973385241) (lf 1126007667169984538) (lf 5973385241) (lf 5973385241)) (lf 3260715) (lf 9150539919346505515054)) (node (node (lf 34638576115739) (lf 111056177938440) (lf 34638576115739) (lf 34638576115739)) (node (lf 1827025) (lf 130849266090022) (lf 1827025) (lf 1827025)) (lf 3482023) (lf 9298239990318203011150))) (node (node (node (lf 112160656195725) (lf 134151224066074) (lf 112160656195725) (lf 112160656195725)) (node (lf 57729259987013) (lf 1071934784022396942) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028021) (lf 909834882371895364) (lf 139104933028021) (lf 139104933028021)) (lf 6862963500321660567580)) (node (node (lf 10551960982613844549646) (lf 141302814277714) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8191291231262545068174) (lf 1098989367538040852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2105597) (lf 8043564134837543878696)) (node (node (lf 3288719377) (lf 90162772344840) (lf 3288719377) (lf 3288719377)) (node (lf 50033349713947) (lf 1126034055449444378) (lf 50033349713947) (lf 50033349713947)) (lf 3440961) (lf 9150566944242804670516)) (node (node (lf 4094074925) (lf 76968632827916) (lf 4094074925) (lf 4094074925)) (node (lf 66528037642281) (lf 1044946171204288550) (lf 66528037642281) (lf 66528037642281)) (lf 3219847) (lf 134151224172660))) (node (node (node (lf 82209907429036952849072136) (lf 141303753916454) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1663051) (lf 137447140966420) (lf 1663051) (lf 1663051)) (node (lf 136905775308983) (lf 1107996566927065162) (lf 136905775308983) (lf 136905775308983)) (lf 7822257242551085383708)) (node (node (lf 11544101029) (lf 76967156219912) (lf 11544101029) (lf 11544101029)) (node (lf 16174948553) (lf 1107975676205760538) (lf 16174948553) (lf 16174948553)) (lf 3440913) (lf 9372080988917983051816)) (node (node (lf 1482805) (lf 135247849373704) (lf 1482805) (lf 1482805)) (node (lf 8389369933) (lf 1107975676205809700) (lf 8389369933) (lf 8389369933)) (lf 3391821) (lf 9298239977124063477814)) (node (node (lf 8523341879) (lf 78070828662798) (lf 8523341879) (lf 8523341879)) (node (lf 8255266891) (lf 107756703334442) (lf 8255266891) (lf 8255266891)) (lf 6862891436130552741904) (lf 130852689133576))) (node (node (node (lf 1499295) (lf 141300398063666) (lf 1499295) (lf 1499295)) (node (lf 14027432139) (lf 135247849373716) (lf 14027432139) (lf 14027432139)) (lf 13946297033705294348346) (lf 6862945487022662680606)) (node (node (lf 128104984289445) (lf 891790796242665480) (lf 128104984289445) (lf 128104984289445)) (node (lf 120960776315076) (lf 111055640805402) (lf 120960776315076) (lf 120960776315076)) (lf 3473693) (lf 7822257252446690033710)) (node (node (lf 135252682408119) (lf 127550328553480) (lf 135252682408119) (lf 135252682408119)) (node (lf 14967070935) (lf 1107975676206137380) (lf 14967070935) (lf 14967070935)) (lf 3408225) (lf 9150666026733141884986)) (node (node (lf 1564861) (lf 9224110705267177717774) (lf 1564861) (lf 1564861)) (node (lf 69826572574767) (lf 1126008766681628714) (lf 69826572574767) (lf 69826572574767)) (lf 8043483061248158040088) (lf 141296773840910)))) (node (node (node (node (lf 4899282953) (lf 141302814277652) (lf 4899282953) (lf 4899282953)) (node (lf 116561924391109) (lf 891790796242960398) (lf 116561924391109) (lf 116561924391109)) (node (lf 2056439) (lf 1098987168514752562) (lf 2056439) (lf 2056439)) (lf 7526983236581629083676)) (node (node (lf 33537051025421) (lf 1157552660871446598) (lf 33537051025421) (lf 33537051025421)) (node (lf 131405666967751) (lf 137447141163028) (lf 131405666967751) (lf 131405666967751)) (lf 115457138711704186634616894) (lf 9371783745845017919518)) (node (node (lf 846773498580074636) (lf 2818785288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14564384981) (lf 1098987168514752538) (lf 14564384981) (lf 14564384981)) (lf 3457325) (lf 8855419035764380090414)) (node (node (lf 67623924949035) (lf 1126010965704917000) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810641) (lf 107757643005990) (lf 1810641) (lf 1810641)) (lf 3277173) (lf 9372081013107238862932))) (node (node (node (lf 2080514063) (lf 1157536165915082788) (lf 2080514063) (lf 2080514063)) (node (lf 99135754527527676485877768) (lf 9224443971639603740686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023543) (lf 909835981883523142) (lf 2023543) (lf 2023543)) (lf 8043564128240474112028)) (node (node (lf 270365) (lf 137449758998610) (lf 270365) (lf 270365)) (node (lf 5436465169) (lf 137447141425172) (lf 5436465169) (lf 5436465169)) (lf 3252619) (lf 9371729708147047514152)) (node (node (lf 7583703057) (lf 909817289648668680) (lf 7583703057) (lf 7583703057)) (node (lf 1126021967399051466) (lf 891802890870767652) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3547567) (lf 9372080995515052818484)) (node (node (lf 8389107757) (lf 1098955282677284876) (lf 8389107757) (lf 8389107757)) (node (lf 1621361843598065704) (lf 1126010965704917030) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3416479) (lf 17247141896))) (node (node (node (lf 936845490254913676) (lf 141300398063658) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1486246157188956235) (lf 909817289648668692) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66528440393833) (lf 9224471026222716846154) (lf 66528440393833) (lf 66528440393833)) (lf 9297996768450533867548)) (node (node (lf 3154452519) (lf 891789696731021320) (lf 3154452519) (lf 3154452519)) (node (lf 185823505580115) (lf 107756703236122) (lf 185823505580115) (lf 185823505580115)) (lf 3178773) (lf 6862999539014284247086)) (node (node (lf 33538661720085) (lf 108856349114376) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853197) (lf 7453367401470543560740) (lf 14832853197) (lf 14832853197)) (lf 3457359) (lf 8043681238323460374586)) (node (node (lf 12819292335) (lf 738668406630465550) (lf 12819292335) (lf 12819292335)) (node (lf 16980517037) (lf 891820483057057834) (lf 16980517037) (lf 16980517037)) (lf 8043492064049366286352) (lf 141303753916424))) (node (node (node (lf 10330428900450345582600) (lf 141302814277682) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14832738507) (lf 108856349114388) (lf 14832738507) (lf 14832738507)) (lf 17114816731) (lf 6862972508620426952734)) (node (node (lf 127555698294953) (lf 1071934784021839880) (lf 127555698294953) (lf 127555698294953)) (node (lf 1098999269854716100) (lf 134148203560986) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3195173) (lf 9297996778346138517550)) (node (node (lf 8120639541) (lf 891820483057057800) (lf 8120639541) (lf 8120639541)) (node (lf 17114587351) (lf 108856349114406) (lf 17114587351) (lf 17114587351)) (lf 3514795) (lf 9372062984415078187066)) (node (node (lf 1548465) (lf 891790796242862094) (lf 1548465) (lf 1548465)) (node (lf 140203907735759) (lf 1107996566926999594) (lf 140203907735759) (lf 140203907735759)) (lf 8043492068447412797464) (lf 141296774037518)))) (node (node (node (node (lf 40134926082057) (lf 141304022384660) (lf 40134926082057) (lf 40134926082057)) (node (lf 1630279) (lf 7305793436785970806798) (lf 1630279) (lf 1630279)) (node (lf 68727597867061) (lf 1107996566926999602) (lf 68727597867061) (lf 68727597867061)) (lf 8043492070646436053020)) (node (node (lf 120957017759884) (lf 1157562556476244038) (lf 120957017759884) (lf 120957017759884)) (node (lf 113813078204559) (lf 909835981346619412) (lf 113813078204559) (lf 113813078204559)) (lf 9445881521099197104318) (lf 8043735266125826129950)) (node (node (lf 61026049810447) (lf 111055640674312) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711885001) (lf 1098989367538040858) (lf 16711885001) (lf 16711885001)) (lf 3227955) (lf 9150666020136072118318)) (node (node (lf 137451705696443) (lf 135247849734152) (lf 137451705696443) (lf 137451705696443)) (node (lf 2105561) (lf 909835981346619430) (lf 2105561) (lf 2105561)) (lf 3252619) (lf 9298276025712291807322))) (node (node (node (lf 113811198828687) (lf 8657387558) (lf 113811198828687) (lf 113811198828687)) (node (lf 128106595147973) (lf 2818785300) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826975031351) (lf 1098987168514850886) (lf 69826975031351) (lf 69826975031351)) (lf 8043591149838238384156)) (node (node (lf 1319069) (lf 1157562558757945448) (lf 1319069) (lf 1319069)) (node (lf 5436416017) (lf 90162772344858) (lf 5436416017) (lf 5436416017)) (lf 3416479) (lf 9371783751342576058408)) (node (node (lf 16174686383) (lf 1125990074983677960) (lf 16174686383) (lf 16174686383)) (node (lf 137453719216330) (lf 1071946878649942052) (lf 137453719216330) (lf 137453719216330)) (lf 3342661) (lf 7896134305132256542774)) (node (node (lf 12685058205) (lf 7453376395475658784780) (lf 12685058205) (lf 12685058205)) (node (lf 136904835670185) (lf 135247849734182) (lf 136904835670185) (lf 136904835670185)) (lf 3539325) (lf 17247322120))) (node (node (node (lf 46732801187861) (lf 17247649834) (lf 46732801187861) (lf 46732801187861)) (node (lf 13826097355) (lf 2818883604) (lf 13826097355) (lf 13826097355)) (node (lf 9445854497302006923448) (lf 9076897093423981297774) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043708243428550230044)) (node (node (lf 1384489) (lf 1107962482066030600) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 127550328455194) (lf 46734814781461) (lf 46734814781461)) (lf 3408153) (lf 7600878309163263246382)) (node (node (lf 1098981675520925860) (lf 130849266024456) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832738461) (lf 891802891676336164) (lf 14832738461) (lf 14832738461)) (lf 3277139) (lf 9371873833230728282170)) (node (node (lf 516153) (lf 1071934784021938190) (lf 516153) (lf 516153)) (node (lf 16913399980) (lf 1071964470836232234) (lf 16913399980) (lf 16913399980)) (lf 9371783738148436525072) (lf 141296639623180))) (node (node (node (lf 118759605141657) (lf 137449758998578) (lf 118759605141657) (lf 118759605141657)) (node (lf 8117504253868195217548) (lf 130849266024468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727732084829) (lf 8043591150937750011934)) (node (node (lf 1342104577880981547) (lf 1744994312) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14564384967) (lf 111055640870938) (lf 14564384967) (lf 14564384967)) (lf 3326245) (lf 9150485876150976970798)) (node (node (lf 16711622839) (lf 1098986069003108360) (lf 16711622839) (lf 16711622839)) (node (lf 778321) (lf 130849266024486) (lf 778321) (lf 778321)) (lf 3228003) (lf 9371873840927309676616)) (node (node (lf 1515681) (lf 1071934784022036494) (lf 1515681) (lf 1515681)) (node (lf 139654084813006) (lf 135247849734186) (lf 139654084813006) (lf 139654084813006)) (lf 9371765728147973521432) (lf 1157536164438687758))))) (node (node (node (node (node (lf 581641) (lf 1157562552718147598) (lf 581641) (lf 581641)) (node (lf 9445588753034933305504) (lf 891790796242894862) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 13577380161132323012656) (lf 891820483057057842) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 9372080980121890029592)) (node (node (lf 1270046982769180699) (lf 1157552660737228868) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 61028197556239) (lf 108856349179924) (lf 61028197556239) (lf 61028197556239)) (lf 14020102025498824769596) (lf 7600896314765679738910)) (node (node (lf 1417261) (lf 107756703088648) (lf 1417261) (lf 1417261)) (node (lf 8120901719) (lf 107757643005978) (lf 8120901719) (lf 8120901719)) (lf 3522857) (lf 9298086850338686091310)) (node (node (lf 16711622809) (lf 1071965570347876360) (lf 16711622809) (lf 16711622809)) (node (lf 106390194915959185433296928) (lf 108856349179942) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3285391) (lf 9298140911126400680014))) (node (node (node (lf 42334217805837) (lf 141300800765978) (lf 42334217805837) (lf 42334217805837)) (node (lf 14362935495) (lf 9076707889463073259534) (lf 14362935495) (lf 14362935495)) (node (lf 16980549845) (lf 8781541999571487998020) (lf 16980549845) (lf 16980549845)) (lf 6862945485923151052828)) (node (node (lf 34636696870927) (lf 1157559258209747018) (lf 34636696870927) (lf 34636696870927)) (node (lf 122609439662223) (lf 111056177938452) (lf 122609439662223) (lf 122609439662223)) (lf 1056889) (lf 9371927861033094037534)) (node (node (lf 1071961176731410574) (lf 135247849275400) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232909840411) (lf 135247849734170) (lf 52232909840411) (lf 52232909840411)) (lf 3522871) (lf 8043618184630142189620)) (node (node (lf 4094124077) (lf 639588115450806284) (lf 4094124077) (lf 4094124077)) (node (lf 2900074) (lf 1107994367903711270) (lf 2900074) (lf 2900074)) (lf 3506553) (lf 9372081032898448162936))) (node (node (node (lf 9346855575561) (lf 10805198886) (lf 9346855575561) (lf 9346855575561)) (node (lf 1044953874296258756) (lf 127550328356884) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712130743) (lf 9076897071433748742214) (lf 16712130743) (lf 16712130743)) (lf 7379535384781250838556)) (node (node (lf 160532187643941) (lf 1126035157578367094) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027448465) (lf 90165456699418) (lf 14027448465) (lf 14027448465)) (lf 3383707) (lf 9298140890235679752232)) (node (node (lf 168228903354419) (lf 5503238152) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241869853) (lf 891802890870800420) (lf 6241869853) (lf 6241869853)) (lf 3260747) (lf 9371909859828724056118)) (node (node (lf 4228341791) (lf 78067070566414) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 1099009158747635750) (lf 8255299691) (lf 8255299691)) (lf 7822104113566684741648) (lf 10805198856))) (node (node (node (lf 1302681) (lf 141303753916458) (lf 1302681) (lf 1302681)) (node (lf 100344237589254090412032012) (lf 5503238164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69827377979451) (lf 9371927859933582409756)) (node (node (lf 57727649128457) (lf 78068144259080) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704738771141) (lf 3355787290) (lf 134704738771141) (lf 134704738771141)) (lf 3244315) (lf 9297978763947629002798)) (node (node (lf 1499191) (lf 108856349179912) (lf 1499191) (lf 1499191)) (node (lf 8523604055) (lf 9002920925262728740900) (lf 8523604055) (lf 8523604055)) (lf 3539285) (lf 9150566947541339553850)) (node (node (lf 1056825) (lf 738668409717555214) (lf 1056825) (lf 1056825)) (node (lf 69826572574827) (lf 1071965570347876394) (lf 69826572574827) (lf 69826572574827)) (lf 5829873772398985314328) (lf 1125988426924900364)))) (node (node (node (node (lf 1677860873) (lf 111061479538708) (lf 1677860873) (lf 1677860873)) (node (lf 178126521434181) (lf 1098956382188945422) (lf 178126521434181) (lf 178126521434181)) (node (lf 9445818464106941382832) (lf 909835981346619442) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6641539521041959993372)) (node (node (lf 15944730714125) (lf 1157560357318737988) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929432590) (lf 130849266090004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2089087) (lf 8855274911780210950174)) (node (node (lf 11879686309) (lf 137447140917256) (lf 11879686309) (lf 11879686309)) (node (lf 8120901705) (lf 909835981346619418) (lf 8120901705) (lf 8120901705)) (lf 3309867) (lf 9371900848231422787630)) (node (node (lf 34638576050203) (lf 1044946171204288520) (lf 34638576050203) (lf 34638576050203)) (node (lf 2105567) (lf 134148203626534) (lf 2105567) (lf 2105567)) (lf 3506545) (lf 9372062995410194464846))) (node (node (node (lf 112161730035853) (lf 141303619682330) (lf 112161730035853) (lf 112161730035853)) (node (lf 40136939708425) (lf 1098956382189273102) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641074869) (lf 9224281871739832057924) (lf 136905641074869) (lf 136905641074869)) (lf 8043555121041219354652)) (node (node (lf 999903581619609742) (lf 141303216980050) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8781650092566125297806) (lf 1107996566926999572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2105593) (lf 8855220874082240544808)) (node (node (lf 3288703017) (lf 90163309215752) (lf 3288703017) (lf 3288703017)) (node (lf 67626072694811) (lf 90162772361252) (lf 67626072694811) (lf 67626072694811)) (lf 3473729) (lf 9298140896832749518900)) (node (node (lf 4094074909) (lf 891789696731234316) (lf 4094074909) (lf 4094074909)) (node (lf 62129453998121) (lf 1071967769371164710) (lf 62129453998121) (lf 62129453998121)) (lf 3244411) (lf 137449759055994))) (node (node (node (lf 82209907429036952849055752) (lf 141304022384678) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 58829979623499) (lf 90162503909396) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114783959) (lf 1126010965704982602) (lf 17114783959) (lf 17114783959)) (lf 8043618171436002656284)) (node (node (lf 12080971941) (lf 76968632614920) (lf 12080971941) (lf 12080971941)) (node (lf 14027399313) (lf 1125990074983677978) (lf 14027399313) (lf 14027399313)) (lf 3457297) (lf 7822230229749414133804)) (node (node (lf 29140480991253) (lf 137447141064712) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241755165) (lf 1125990074983727140) (lf 6241755165) (lf 6241755165)) (lf 3457357) (lf 9372026953419035902006)) (node (node (lf 4228243487) (lf 1071934784021889038) (lf 4228243487) (lf 4228243487)) (node (lf 8255266859) (lf 108856349179946) (lf 8255266859) (lf 8255266859)) (lf 7822122127965194256400) (lf 141303216979976))) (node (node (node (lf 1761439) (lf 108862456250418) (lf 1761439) (lf 1761439)) (node (lf 121509793849541) (lf 137447141064724) (lf 121509793849541) (lf 121509793849541)) (lf 13946306040904549089338) (lf 8043537107742221467678)) (node (node (lf 128105521160357) (lf 909805195020582920) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184308437) (lf 5503270938) (lf 134155184308437) (lf 134155184308437)) (lf 3490077) (lf 8043618181331607306286)) (node (node (lf 3825655833) (lf 130849266089992) (lf 3825655833) (lf 3825655833)) (node (lf 14967070927) (lf 1125990074984054820) (lf 14967070927) (lf 14967070927)) (lf 3440993) (lf 9298239979323086733370)) (node (node (lf 1564833) (lf 78068144455694) (lf 1564833) (lf 1564833)) (node (lf 62129856700463) (lf 111056177938474) (lf 62129856700463) (lf 62129856700463)) (lf 6641539518842936737816) (lf 141296773939214)))) (node (node (node (node (lf 22541666230281) (lf 141303619682324) (lf 22541666230281) (lf 22541666230281)) (node (lf 13691846853) (lf 909805195020877838) (lf 13691846853) (lf 13691846853)) (node (lf 16779231476) (lf 1126008766681628722) (lf 16779231476) (lf 16779231476)) (lf 7600770212876601507868)) (node (node (lf 51129237069837) (lf 1157555959406379078) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912858267791) (lf 891820483057057812) (lf 114912858267791) (lf 114912858267791)) (lf 115457138711704186097745982) (lf 8043681222930297585694)) (node (node (lf 1433647) (lf 3355656200) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 1107994367903711258) (lf 14564384969) (lf 14564384969)) (lf 3506477) (lf 9150566940944269787182)) (node (node (lf 67623924949019) (lf 127550328815624) (lf 67623924949019) (lf 67623924949019)) (node (lf 2105565) (lf 1071964470836232230) (lf 2105565) (lf 2105565)) (lf 3309941) (lf 9372026971011221946454))) (node (node (node (lf 25840603766799) (lf 1157555957124677668) (lf 25840603766799) (lf 25840603766799)) (node (lf 99135754527527676485861384) (lf 9224470993237368012814) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69827109511255) (lf 9002920943954426413126) (lf 69827109511255) (lf 69827109511255)) (lf 9371729701549977747484)) (node (node (lf 270361) (lf 141304022384722) (lf 270361) (lf 270361)) (node (lf 5436448841) (lf 1099005860212703252) (lf 5436448841) (lf 5436448841)) (lf 3285391) (lf 9371765736944066543656)) (node (node (lf 11879702701) (lf 90165456699400) (lf 11879702701) (lf 11879702701)) (node (lf 122060556427466) (lf 909817289648685092) (lf 122060556427466) (lf 122060556427466)) (lf 3178821) (lf 8043618185729653817398)) (node (node (lf 8389107741) (lf 1125976880844161036) (lf 8389107741) (lf 8389107741)) (node (lf 136905372803273) (lf 127550328815654) (lf 136905372803273) (lf 136905372803273)) (lf 3441021) (lf 10804740104))) (node (node (node (lf 29139004497941) (lf 141300532297770) (lf 29139004497941) (lf 29139004497941)) (node (lf 1486246157188972619) (lf 1071946878649925652) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 113643749955258445950812216) (lf 1099009158747635794) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9371783744745506291740)) (node (node (lf 3691323431) (lf 909804095508938760) (lf 3691323431) (lf 3691323431)) (node (lf 185823505596499) (lf 108856349081626) (lf 185823505596499) (lf 185823505596499)) (lf 3277077) (lf 7600869301964008489006)) (node (node (lf 64324987297813) (lf 111055640805384) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353243) (lf 882795692421578788) (lf 16980353243) (lf 16980353243)) (lf 3162451) (lf 8043699252721969889338)) (node (node (lf 12819226783) (lf 78067875921934) (lf 12819226783) (lf 12819226783)) (node (lf 16174915757) (lf 909834881834975274) (lf 16174915757) (lf 16174915757)) (lf 7822176171160722800656) (lf 137449758998536))) (node (node (node (lf 10330573028833030774804) (lf 141303216980018) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 13758980237) (lf 111055640805396) (lf 13758980237) (lf 13758980237)) (lf 16846119099) (lf 8043564129339985739806)) (node (node (lf 1044936280432255140) (lf 1098956382188716040) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1761367) (lf 137447141097498) (lf 1761367) (lf 1761367)) (lf 3227941) (lf 9371783754641110941742)) (node (node (lf 3825541145) (lf 909834881834975240) (lf 3825541145) (lf 3825541145)) (node (lf 17114587343) (lf 111055640805414) (lf 17114587343) (lf 17114587343)) (lf 3539297) (lf 9372080998813587701818)) (node (node (lf 1548449) (lf 909805195020779534) (lf 1548449) (lf 1548449)) (node (lf 140203907735727) (lf 1126010965704917034) (lf 140203907735727) (lf 140203907735727)) (lf 7822176175558769311768) (lf 882794047180668942)))) (node (node (node (node (lf 1155085) (lf 10804838426) (lf 1155085) (lf 1155085)) (node (lf 5839069255) (lf 8781541969884674048014) (lf 5839069255) (lf 5839069255)) (node (lf 66528305913909) (lf 1126010965704917042) (lf 66528305913909) (lf 66528305913909)) (lf 8855148809891132719132)) (node (node (lf 120958896832669) (lf 141300800831562) (lf 120958896832669) (lf 120958896832669)) (node (lf 131406606491851) (lf 108857154650132) (lf 131406606491851) (lf 131406606491851)) (lf 9445881518900173848766) (lf 8043744273325080887326)) (node (node (lf 61026049777679) (lf 5503139848) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270233) (lf 1107996566926999578) (lf 14564270233) (lf 14564270233)) (lf 3277107) (lf 9372062977818008420398)) (node (node (lf 137451705696443) (lf 137447141425160) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777825) (lf 108857154650150) (lf 1777825) (lf 1777825)) (lf 3277175) (lf 9372063002007264231514))) (node (node (node (lf 95668115996815) (lf 17247322150) (lf 95668115996815) (lf 95668115996815)) (node (lf 128107132035269) (lf 3355656212) (lf 128107132035269) (lf 128107132035269)) (node (lf 1684415537923154006) (lf 9003056051943247773766) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 9371756723147742019612)) (node (node (lf 1319065) (lf 1157559260625666158) (lf 1319065) (lf 1319065)) (node (lf 7583965201) (lf 90163309215770) (lf 7583965201) (lf 7583965201)) (lf 3449251) (lf 7600959370658021179432)) (node (node (lf 11879686313) (lf 2818883592) (lf 11879686313) (lf 11879686313)) (node (lf 137453853434058) (lf 1098968476816818212) (lf 137453853434058) (lf 137453853434058)) (lf 3424585) (lf 8855364996966898057270)) (node (node (lf 16980091061) (lf 8560181039900245147660) (lf 16980091061) (lf 16980091061)) (node (lf 136355549880520) (lf 137447141425190) (lf 136355549880520) (lf 136355549880520)) (lf 3359103) (lf 10804936712))) (node (node (node (lf 1243022086335823893) (lf 141302814277674) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 14631403723) (lf 3355754516) (lf 14631403723) (lf 14631403723)) (lf 9445854496202495295672) (lf 8043735265026314502172)) (node (node (lf 22542605918217) (lf 1125976880843948040) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158293) (lf 130849265991706) (lf 64327135158293) (lf 64327135158293)) (lf 3424537) (lf 7822239238048180518958)) (node (node (lf 134153036562613) (lf 134148203560968) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087639) (lf 8560181053094384680996) (lf 6376087639) (lf 6376087639)) (lf 3293523) (lf 8043735281518988918842)) (node (node (lf 516145) (lf 1098956382188814350) (lf 516145) (lf 516145)) (node (lf 16107798700) (lf 1098986069003108394) (lf 16107798700) (lf 16107798700)) (lf 7822320286348798918672) (lf 88520081621004))) (node (node (node (lf 32437673631771) (lf 141304022384690) (lf 32437673631771) (lf 32437673631771)) (node (lf 1695823) (lf 134148203560980) (lf 1695823) (lf 1695823)) (lf 14020102025499227619420) (lf 6863008537417445982238)) (node (node (lf 10994736881380318609451) (lf 90162369560584) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 135804653068487) (lf 5503336474) (lf 135804653068487) (lf 135804653068487)) (lf 3211559) (lf 9371846805035894243374)) (node (node (lf 12416622761) (lf 1107993268392067080) (lf 12416622761) (lf 12416622761)) (node (lf 761945) (lf 134148203560998) (lf 761945) (lf 761945)) (lf 3260771) (lf 9372026963314640552008)) (node (node (lf 2105529) (lf 1098956382188912654) (lf 2105529) (lf 2105529)) (node (lf 139654084812974) (lf 137447141425194) (lf 139654084812974) (lf 139654084812974)) (lf 7822257240352062128152) (lf 88520216166414))))) (node (node (node (node (node (lf 319503) (lf 90170758299668) (lf 319503) (lf 319503)) (node (lf 1613893) (lf 909805195020812302) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991730552880) (lf 107757643006002) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6198817663272125448220)) (node (node (lf 1270064576834273307) (lf 1157555959272161348) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 61028197523471) (lf 111055640870932) (lf 61028197523471) (lf 61028197523471)) (lf 16980599029) (lf 7822257243650597011486)) (node (node (lf 24741897609229) (lf 108856348934152) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973401625) (lf 1044942872669356058) (lf 5973401625) (lf 5973401625)) (lf 3195179) (lf 9371873826633658515502)) (node (node (lf 1531963) (lf 1098987168514752520) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 111055640870950) (lf 1827037) (lf 1827037)) (lf 3408241) (lf 9371927887421373104206))) (node (node (node (lf 112711552868493) (lf 17247649818) (lf 112711552868493) (lf 112711552868493)) (node (lf 14362984647) (lf 9224281842053018107918) (lf 14362984647) (lf 14362984647)) (node (lf 16443416757) (lf 9076689904751377694788) (lf 16443416757) (lf 16443416757)) (lf 8043537106642709839900)) (node (node (lf 52228882915343) (lf 1157560357721391178) (lf 52228882915343) (lf 52228882915343)) (node (lf 131405532684431) (lf 1044946171204288532) (lf 131405532684431) (lf 131405532684431)) (lf 1056881) (lf 9372026940224896368670)) (node (node (lf 1071961176731410574) (lf 137447140966408) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 67626341195803) (lf 137447141425178) (lf 67626341195803) (lf 67626341195803)) (lf 3350935) (lf 8855364995867386429492)) (node (node (lf 4094124061) (lf 639588115719241740) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 1126008766681628710) (lf 1908841) (lf 1908841)) (lf 3539321) (lf 10805583880))) (node (node (node (lf 44531361882121) (lf 141302814277670) (lf 44531361882121) (lf 44531361882121)) (node (lf 1044953874766045382) (lf 134148203429908) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 140204444672215) (lf 1044946171204354122) (lf 140204444672215) (lf 140204444672215)) (lf 7527109337371195686940)) (node (node (lf 160532187676709) (lf 1157562559697469558) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432137) (lf 1071946878649925658) (lf 14027432137) (lf 14027432137)) (lf 3375377) (lf 9371927866530652176424)) (node (node (lf 168229171789875) (lf 130849265991688) (lf 168229171789875) (lf 168229171789875)) (node (lf 8389369941) (lf 90165456748580) (lf 8389369941) (lf 8389369941)) (lf 3293515) (lf 8855419040162426601526)) (node (node (lf 8523341883) (lf 78067875872782) (lf 8523341883) (lf 8523341883)) (node (lf 7449960523) (lf 1126030756914511910) (lf 7449960523) (lf 7449960523)) (lf 5829873768000938803216) (lf 17247649800))) (node (node (node (lf 1499289) (lf 137449758998570) (lf 1499289) (lf 1499289)) (node (lf 12249052440094493458444) (lf 130849265991700) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 68727731871803) (lf 9372026939125384740892)) (node (node (lf 89464347826477860678582280) (lf 78068681129992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 134705007206597) (lf 107756703268890) (lf 134705007206597) (lf 134705007206597)) (lf 3293467) (lf 9371765740242601426990)) (node (node (lf 65424633258023) (lf 111055640870920) (lf 65424633258023) (lf 65424633258023)) (node (lf 6375989279) (lf 9076707901557701165092) (lf 6375989279) (lf 6375989279)) (lf 3318163) (lf 9298140900131284402234)) (node (node (lf 1056817) (lf 9002749776382260445198) (lf 1056817) (lf 1056817)) (node (lf 62129856929839) (lf 1098987168514752554) (lf 62129856929839) (lf 62129856929839)) (lf 6641530511643681980440) (lf 88520215658510)))) (node (node (node (node (lf 2751668233) (lf 141300800765972) (lf 2751668233) (lf 2751668233)) (node (lf 178126521466949) (lf 1107963581577904142) (lf 178126521466949) (lf 178126521466949)) (node (lf 2023669) (lf 1044943972181000242) (lf 2023669) (lf 2023669)) (lf 6862900449926877265948)) (node (node (lf 33537051025429) (lf 1157562556342026308) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912858300615) (lf 134148203626516) (lf 114912858300615) (lf 114912858300615)) (lf 69827243729007) (lf 9150422816960100646942)) (node (node (lf 12684992677) (lf 90162369609736) (lf 12684992677) (lf 12684992677)) (node (lf 5973286937) (lf 1044943972181000218) (lf 5973286937) (lf 5973286937)) (lf 3326251) (lf 9150548926545760272430)) (node (node (lf 67624193450011) (lf 1098989367538040840) (lf 67624193450011) (lf 67624193450011)) (node (lf 1826977) (lf 891820483057057830) (lf 1826977) (lf 1826977)) (lf 3539313) (lf 9372081009808703979598))) (node (node (node (lf 918828892453732493) (lf 141303753916442) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57729259986953) (lf 9003083042754686468110) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664330421) (lf 1126007667170099268) (lf 139104664330421) (lf 139104664330421)) (lf 9297933718055750565916)) (node (node (lf 1318945) (lf 141303619682386) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125265038) (lf 1126010965704917012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2105585) (lf 9150368779262130241576)) (node (node (lf 3288702993) (lf 882795691481792520) (lf 3288702993) (lf 3288702993)) (node (lf 67626072629275) (lf 90163309232164) (lf 67626072629275) (lf 67626072629275)) (lf 3506497) (lf 9371927873127721943092)) (node (node (lf 8389107765) (lf 909804095509151756) (lf 8389107765) (lf 8389107765)) (node (lf 66527500509225) (lf 1098989367538040870) (lf 66527500509225) (lf 66527500509225)) (lf 3375485) (lf 141296639508488))) (node (node (node (lf 792721505079378060) (lf 10804936746) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1486237360290627659) (lf 90162772344852) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577650871) (lf 9076870052035007725642) (lf 16577650871) (lf 16577650871)) (lf 8855274910680699322396)) (node (node (lf 12081004709) (lf 76969169485832) (lf 12081004709) (lf 12081004709)) (node (lf 1522266157846528083) (lf 2818883610) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3490065) (lf 8043618180232095678508)) (node (node (lf 64324987412517) (lf 3355787272) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 90165456814116) (lf 8389369885) (lf 8389369885)) (lf 3490125) (lf 9372062982216054931510)) (node (node (lf 8523341871) (lf 1098956382188765198) (lf 8523341871) (lf 8523341871)) (node (lf 7181262891) (lf 111055640870954) (lf 7181262891) (lf 7181262891)) (lf 8043483056850111528976) (lf 134151224066056))) (node (node (node (lf 117659959279768) (lf 141300800766002) (lf 117659959279768) (lf 117659959279768)) (node (lf 13758980293) (lf 3355787284) (lf 13758980293) (lf 13758980293)) (lf 17114833147) (lf 6862963501421172195358)) (node (node (lf 101166882300068) (lf 78070828613640) (lf 101166882300068) (lf 101166882300068)) (node (lf 134154915848388) (lf 127550328487962) (lf 134154915848388) (lf 134154915848388)) (lf 3490079) (lf 8855274920576303972398)) (node (node (lf 8120639543) (lf 134148203626504) (lf 8120639543) (lf 8120639543)) (node (lf 14967070879) (lf 3355787302) (lf 14967070879) (lf 14967070879)) (lf 3473761) (lf 9372026955618059157562)) (node (node (lf 2105535) (lf 78068681326606) (lf 2105535) (lf 2105535)) (node (lf 69826438324271) (lf 1071967769371164714) (lf 69826438324271) (lf 69826438324271)) (lf 6862900447727854010392) (lf 141296773971982)))) (node (node (node (node (lf 40133852274697) (lf 141303753916436) (lf 40133852274697) (lf 40133852274697)) (node (lf 14228717765) (lf 1071934784022134798) (lf 14228717765) (lf 14228717765)) (node (lf 2007157) (lf 111056177938482) (lf 2007157) (lf 2007157)) (lf 7822131141761518780444)) (node (node (lf 85837127663781805736280076) (lf 1098987171535028294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 122609439695047) (lf 107757643005972) (lf 122609439695047) (lf 122609439695047)) (lf 140204578824383) (lf 8043699237328807100446)) (node (node (lf 25841409253391) (lf 107756703137800) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885015) (lf 1126008766681628698) (lf 16711885015) (lf 16711885015)) (lf 3522861) (lf 9298140893534214635566)) (node (node (lf 67623924883483) (lf 130849266352136) (lf 67623924883483) (lf 67623924883483)) (node (lf 1810593) (lf 1098986069003108390) (lf 1810593) (lf 1810593)) (lf 3342709) (lf 9298239996915272777818))) (node (node (node (lf 43432789811215) (lf 1098968479837356068) (lf 43432789811215) (lf 43432789811215)) (node (lf 114912455614661) (lf 90162369609748) (lf 114912455614661) (lf 114912455614661)) (node (lf 69827109511223) (lf 9076707920249398837318) (lf 69827109511223) (lf 69827109511223)) (lf 6862999529118679597084)) (node (node (lf 270353) (lf 1157555961688080488) (lf 270353) (lf 270353)) (node (lf 7583965261) (lf 1126034055449444372) (lf 7583965261) (lf 7583965261)) (lf 3318163) (lf 8043618178033072422952)) (node (node (lf 11879702697) (lf 1071946878649925640) (lf 11879702697) (lf 11879702697)) (node (lf 137453853442267) (lf 90165456715812) (lf 137453853442267) (lf 137453853442267)) (lf 3260741) (lf 9371846809433940754486)) (node (node (lf 12685107373) (lf 891789696731267084) (lf 12685107373) (lf 12685107373)) (node (lf 136905372803241) (lf 130849266352166) (lf 136905372803241) (lf 136905372803241)) (lf 3473789) (lf 17247191048))) (node (node (node (lf 46731190542357) (lf 141300800765994) (lf 46731190542357) (lf 46731190542357)) (node (lf 120410416455883) (lf 1098968476816801812) (lf 120410416455883) (lf 120410416455883)) (node (lf 113643749955257345633878072) (lf 1126030756914511954) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043681221830785957916)) (node (node (lf 3691372583) (lf 76971316969480) (lf 3691372583) (lf 3691372583)) (node (lf 1744981) (lf 111055640772634) (lf 1744981) (lf 1744981)) (lf 3293461) (lf 6863008546213539004462)) (node (node (lf 93091568025198314593337364) (lf 5503270920) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853149) (lf 8781532974780047196196) (lf 14832853149) (lf 14832853149)) (lf 3195219) (lf 8043708259921224646714)) (node (node (lf 17114325167) (lf 78068144357390) (lf 17114325167) (lf 17114325167)) (node (lf 16980222125) (lf 107757643005994) (lf 16980222125) (lf 16980222125)) (lf 7822230214356251344912) (lf 141304022384648))) (node (node (node (lf 10330573028833030774792) (lf 141303619682354) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 14832738501) (lf 5503270932) (lf 14832738501) (lf 14832738501)) (lf 1144052860663316666) (lf 6862999530218191224862)) (node (node (lf 32438747504683) (lf 1107963581577674760) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426781003847) (lf 107756703334426) (lf 65426781003847) (lf 65426781003847)) (lf 3260709) (lf 7600959373956556062766)) (node (node (lf 8120639513) (lf 107757643005960) (lf 8120639513) (lf 8120639513)) (node (lf 778333) (lf 5503270950) (lf 778333) (lf 778333)) (lf 3162467) (lf 8855365006862502707272)) (node (node (lf 2105533) (lf 78070828810254) (lf 2105533) (lf 2105533)) (node (lf 132507191861423) (lf 130849266352170) (lf 132507191861423) (lf 132507191861423)) (lf 6641602569237720039448) (lf 1157532865903755278)))) (node (node (node (node (lf 24740957921293) (lf 17247322138) (lf 24740957921293) (lf 24740957921293)) (node (lf 5839118407) (lf 9002902898769591320590) (lf 5839118407) (lf 5839118407)) (node (lf 68727329169461) (lf 127550328815666) (lf 68727329169461) (lf 68727329169461)) (lf 9150296715071022415900)) (node (node (lf 990895282853224588) (lf 1044946175029739594) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 122609439694991) (lf 1098987168514752532) (lf 122609439694991) (lf 122609439694991)) (lf 2105473) (lf 8855419026968287068190)) (node (node (lf 131403519221903) (lf 127550328356872) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711884953) (lf 1126010965704917018) (lf 16711884953) (lf 16711884953)) (lf 3309875) (lf 9372080992216517935150)) (node (node (lf 16778756283) (lf 1126027458379579400) (lf 16778756283) (lf 16778756283)) (node (lf 2105553) (lf 1044943972181000230) (lf 2105553) (lf 2105553)) (lf 3408249) (lf 9372081016405773746266))) (node (node (node (lf 113260302041231) (lf 141300398063654) (lf 113260302041231) (lf 113260302041231)) (node (lf 8560262142083443769540) (lf 108856348983316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1684412239320891446) (lf 9003083073541012045894) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6863008536317934354460)) (node (node (lf 1319057) (lf 1157560360137310318) (lf 1319057) (lf 1319057)) (node (lf 14027448525) (lf 882795691481792538) (lf 14027448525) (lf 14027448525)) (lf 3482023) (lf 7822320299542938452008)) (node (node (lf 16174686381) (lf 107756703236104) (lf 16174686381) (lf 16174686381)) (node (lf 6241869909) (lf 1107975676205776932) (lf 6241869909) (lf 6241869909)) (lf 3490121) (lf 8855392018564662329398)) (node (node (lf 16980091053) (lf 8781541968785162420236) (lf 16980091053) (lf 16980091053)) (node (lf 136355549880488) (lf 1099005860212703270) (lf 136355549880488) (lf 136355549880488)) (lf 3383707) (lf 141300398063624))) (node (node (node (lf 1243039678521868309) (lf 141303216980010) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 14631420107) (lf 107756703236116) (lf 14631420107) (lf 14631420107)) (lf 2056315) (lf 8855419025868775440412)) (node (node (lf 57727112241189) (lf 78067070517256) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135043605) (lf 134148203528218) (lf 64327135043605) (lf 64327135043605)) (lf 3473689) (lf 7896026214343152943150)) (node (node (lf 134152768102564) (lf 135247849406472) (lf 134152768102564) (lf 134152768102564)) (node (lf 6376087631) (lf 9002902910864219226148) (lf 6376087631) (lf 6376087631)) (lf 3342675) (lf 9298113878533520130106)) (node (node (lf 499769) (lf 1125977980355690510) (lf 499769) (lf 499769)) (node (lf 138554572898476) (lf 1126007667169984554) (lf 138554572898476) (lf 138554572898476)) (lf 8043681215233716191248) (lf 88520081948684))) (node (node (node (lf 50029859676187) (lf 1157533969039278148) (lf 50029859676187) (lf 50029859676187)) (node (lf 61028197556295) (lf 135247849406484) (lf 61028197556295) (lf 61028197556295)) (lf 14020102025499227619388) (lf 8043600158137004769310)) (node (node (lf 1342130966160048171) (lf 2550300680) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14967038151) (lf 137447141163034) (lf 14967038151) (lf 14967038151)) (lf 3227943) (lf 7822347324439237607470)) (node (node (lf 16711622837) (lf 1126007667169984520) (lf 16711622837) (lf 16711622837)) (node (lf 761937) (lf 135247849406502) (lf 761937) (lf 761937)) (lf 3309923) (lf 9372081006510169096264)) (node (node (lf 1450145) (lf 1107963581577871374) (lf 1450145) (lf 1450145)) (node (lf 131957436039342) (lf 1099009158747635754) (lf 131957436039342) (lf 131957436039342)) (lf 8043618169236979400728) (lf 1157555955648282638))))))
set_option maxRecDepth 524288 in
private def p19689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194685806900ce1a9c333879500521144182843902de072441788b110f201fc03e87450ede115467185a702d2130c2924d0d82362122685c395040607dc04e45a58b4a13862b984e098bb31744234d099082215408c889490a7214c4438119107d341e44988a104fe22da682c1c903d1340e25784ab1a0309841ec47bf836a02620d7c41b035d190e32187be99ff12bc25583da81eb08040fe80f490ff0e14266c4dd0b4615b225fc4bf09991efe43f8885045e1efa67ec0790e8202622ccc5ab0b3133ee0fe81ef081e05aa10ec21d0419190e3218231045a224a1e1c4af095a0f0c25487a10c061b243be83af00361f2267cc4af095a0e7c1cd8241077914e629c80c489a3130c2684cf7895a12ac1cd839505d610c267ac2030402014a679c1670051319629a820e8aef15dc1d24751874a3194128474f841614e4061474189d216cc26d4737897e1622321c7c10f7e08ac3e4463d80b2015c31e450589861412186c4af095a0ef2014c4a9095a1d3c25784ab07360e541ec802906120c343a0873704220baa2fdc32f11390b8e09982bd081106be0d78484805312bc25583d907b612a41ca820303ee33cc171864300520282171c2e3095212b43a784ab0ea2127c1cd820303fa33bc0bb85fa99e712a4256874f09561d441cd8395082e1064176874099df06d41a78457090a1d362cf87218b6616c22fdc07b0bf51ad61cf82030402009c0294563895a12bc1df453989f2138e2b38538897b130c27142e399de12a4257874d095a1d3c1d4873707561ad42558751093e0e5410181fd03ee0f6c1ec8cbb0e42106c0d78cf3040e09e4108874106120d1c24285b5097a158c171805b0142190a678c39f19e133be6778cf3895212b43a784af0e9a0ea439b839f074e33c61cd824899df12bc25583d907b612a43a684ad0e9e0ea439b83ab0d6a0e9c10081fd042203d42184ced9176228419488aa99d70204233883099d3082c29ac3a50a6a339e2d4857699cb0e5410181f70141130627684c10b721212671c1f703de11d40ce4ce18326328266ec10318e21562284c1930eb912ce07f8509096615ec66e4cdf82aa031a66ec3cf0749336e0828c6699b312bc25583d88c5f0edc22e41b3836606a40d2862e836718ac0d9865299a70b1c6694cd783de0e340564cd5837602ec04e4cd384220902663c2c106da333466383a304ae334618c8218999f08441ac827a999b0d441a98218999714a40f44cc98792319e1d28c6701fd331e1608cc7074503d606480f4998f08e41554cc5898615d2661c5290a2316cc28845618b6615822b8c4c10ae20e122a7c5730a9d16fe289858b0b6d16f62df85bc9983095c19a4b6d96da0cac5b445238b66148a65fc55909cb166c2724cbd832a2f2a0dcc3bb08b904f609e81b90192044a65dc0c90372056a427c851109e081241cc839107a081265cc5850a1532de2a18558996b16cc2744cb383d216242c5852c99631564657c59b0b591e3e2df85508af315e41d2478b895e12ac254878f07d61e2a63ec119023a1fba287c27d18f112e625c850e8ff3095463e810288eb11d425784a907f607bc25584a903ee32a423a8cad05420a643fc4cad872a0e3419a4cab895e12a41fd45438b36150a23ac4ab095207dc0f784751953066423b48758a6a16a428c44f58a12030c25984f48e170b642be44fb897213ea25ac261041d11d66548475072a0c8425684a9073608040fe81ef0246104420982e910f205ac438887510ee2144435811905b212d438684370e1532a61ca838d066a329e25784ab0ed5329616c8ca385a622f6107889998ee1552269c5a909a5205e04680868e7b0fc41f5873c8f8f0bd416a4745883610643a1c147193e0b4a39dc5670ab9156e2ad83a48afb0e94169855b8afa12de2c2855a88eb10442098475096e000c3e346e784760ef225bc1ef03fa05ac1ca838d066a0c8425784ab096e1b9c45e83d904c2095c137888b0962230c25784a907360e34181889905ee1d0c3a283e90e7512c663582d50aaa12c429a820b0f9b08a411146e7872a0e3419a84b703de07f40b588170dce1ce600187cc8dcf0c8425784ab07360e5410081ef024612d41ec825704de0ba442982d90e7112d625684a9079204641d286e70dc615f421a84b50ab60b5240bc8bf105e21941e48191191112de0b3882f096e0644432476b84de0f6225bc167118622fc19084af095a12a440b82d30ab6157425a84b70afa147c0a38ca30ee61dac1f283a4994712bc25584a908360e943ba83e50ed9205e16e881699430b540a48c9f8aba159c28f4c9d829e037c0624c9b82ce32261d28c8902911ce639c86dd07da1cfa64cc08d00c51fe6003800b0ff1325e0b38148992b15f41d24c93818e1464648c5a909e1323e6458c8d99120e92645c14f028d31966328542991315f4643c5850a3932161308c7a99070f1c1e48856990310ec38e4c7998f2095263fc1f703de06622a0c541041531f628685478ace151a63dcc7904a5317e1e48c5e98f331bc2a145418a8231de2d4853498eb002c42a4c73874a319c0814c718b361422637c4b318db15ec1d246d5895a12ac36a870308361c12635c2f5044d317e62f8c69874a319e2848c658b3615ea27ec5ab09f9318e08c8c618792040a62fc1190205317642e8119116d03c610081fd01e1) (ReplayFast.packedGroup 6 0x20f236fc285050e2242368c89505ee22b2140c281114513c61d28ce709e117ee36885fb104d1b46196832910491b1e25684a900ca1e741d586c68d970e541c683388d771aec40246c9895e12ac032879708ca1d8a266c4af09521332361c3cb18f11af61e2848f0d791b061e5832f04a91af62368c6f0b591ab625784ad0d591ac61d583ad0df51aae25584a90d661ac423186aa8d5b1c6c35683af0df11aee0f781fd02d61ffc3f688030fe6123c67946a782ca3222334c55b05a9199e1e68c728cab195444a4665879e12ac25487070e0a119423187f88cab002c424463d8d821b0c1d486bc848b12b42548244886f12bc25687030e020ea437b4245848a18f421b84350dbd18f625484ad048a00a421c87108c6b04141ed462383fa07bc0b580a1005116062c083a4887710ec236460588d2119c04e45e38b421e1c23287848bb731d441c45a599b60f6a2d0c4ab09521d5c3ad84630eb1167e1e787508aa309843a844b3879e12ca1f6c3f107da0192276c037007219d2267c3cb18f5133637b877b07d61dda1ccc017025e007c03442458dc63204387424384860e6412244c5858e0d4c1d14407894e101a260c4ab02fe10ac22c4431836a120a191c0b30362007c04c420382ee0c441c284cd00e903d665685e0813b03d425584a904060e6c1ca81fd03ee01ec218809d02ba0c8c302449f895e12b4373443181ea205425584a9095a1e941cd839503fa07dc0ae8733083a0bb43c9402b84e200aa191c66900aa1cca15bc057069213a2158c573099d099609982bd009103d607a83a7082e12ac25484ad0f4a127c101839b03fa01ec30282b104ca12a4255860504060e6c1ca81f7013a19a402b82eb0f250996132863d095612a424f841701ea0e9c10181fd073601ec30284ad0f4a0ac41ca81f70f26015c04e866884cb12b407a84af077903d6101839503ee027425484ab095a1e94032839f073603d4124877f075212ac254839b072a0bac260879281eb12a425584310e6609943bf8065095612a425687a5075222ac101839f07360e541c6820103fa01ec3e486050036005c36585e301ea014c016827111420cd4414832b0f3d099610384a9095610c439986690166105c25687a500ca127c101839f07360e541c681fd00f6091c302804502ee0c4400e84c50f0200b415b834d01ea1b2c1d588ab08ae167c2d085b30b46152c2b68265070a20a41258323066a1e7a262c4ab09520e541c6821104e21e4c02b84111022206c407833306521e7a218c4ab095219a4101839b03fa10c403d8604886312b4255814b19ee10c425487a500ca015440983a90c7a1dfa260c813110a0b6c45544bb869e13043df42b1816a05dc18880750b4a115a04fc57309d9011663f804480a3014433286550106188a028c4bb0d2601fc3b44045872a0e340228411066d0116208839503ee080c04f84a9073e080431a85b10ed20ac40288cd70bb61a4c03f8044856312a42d88769072a07dc101809f0c6a0ac44188603104a0ca441342b1806212a42558775036a0d3c3b484170436019424f8667116a120419583230b5e22a4262829b0aa21d6c158828a8ccf0cbc196889d0c070a6c12f45b18b62180c0ca819710a118d625584a90cd2199432a84670b62180e434819110f9178625584a908ed16c640f883103262082295ccb3081101163ed87eb008a1eda294c065095a12a43b983ab0d7512ee040807d0d4911561cf839504f633620adc4a90c6a12ac254871f0e3233ac37a40a1908e22e40b3887280cb07dc0328395040612a4257815b0142199a1e1c1b5069e12043a6845482b712ac25484af0f460d3c29484bb0786127c25687a10b6206bc39881b5090a105c0ad43c38a5212ec25484af0bc2105c1e1852b0ede1df2295c4a9095e14a425d86c90a561e421e1c4af09521b243c8839b072a0f0c31e82f28bc312bc2548529097616c425587a3036a0d3c24f8484878712a4257820303fa0e6c03d860300aa1cc41cf820100ca014c2f0877d07861a9c064801f0da11dbe25484af073e0804101806500a617841cd81fd00f61ecc00b86028d9312a425785b109561e8c0da834f095a1e8424f841909091a9e25484af073e0804101806500a617841cd81fd0f5e005c03d86028a5718f41cd839505d514a625484af0166019425687a1093e0e7c1cd83950406080426d859f0a52180c188817700ee01d402b80530f22178400b877d0c7a092429582f28c7b084466c452b882e0e9c22b45298736080c0fe807a8a4b02d41a780550f7d13a605a8cfc89bb07a403b852b0987168c26e430582b233da072c52b03d1019625784a9095a1e8403286a700d601b4014879508a210e4417884b10f211d467188c7032a1dba032c4ab095212bc3d181f7072a080c04e8667036a01943018305082e12b43d08177062202d424f820103fa07bc26184bb09b614a42cf807708ae11541d3843301e605ac364802901ca3412261c4ab095212bc3d181f7072a080c04e8667036a0d3c0328603060a105c05a801d093e0e3427485b1012e120403f845f066e1e62182c4ab095212bc3d184ad0f420e6c1ca820303fa07dc0ae82ed013a1cc43c8863d083620520adc1fd03ee056a0b7ccc303d105a625784a907f901a605a8079009a019e26e85a30995019625784a909561e8c25687a1093e)) (q (ReplayFast.packedGroup 6 0xe7c0b4838d055208ac11788a2887f0464633422f912222841cf839b0f86091c11784cc875b09841ef42818e6e1702115c169075a1be411587ff05020e7c1c682a903ee07bc2f188c10d96066c21f422b84560e7c1cd863504f2091c10a4635873e05a41c686f9055233d402045e390be0f3c25784ab09520f641ed8261020a104c45686ad18d21c7c0808321030e11da1d6c6f9073e05a41c682a907360eb412384cc886f0e7c0b4838d0df20aa425784ab0b4a0f641ed841110c609e409e86d4875b0f1c37c839f02d20e3415482290c6a09fc1d684370b4a21721d6c16918ba0e7c0b4838d0df20aa437d863504fe08a41e3822b075a08bc2f183eb0c861f5c2318c788c8712b4257878909560e6c1c683d907b6104413c8413027a0c0c3938783083610d4461463584520e7c0b4838d0df20aa444986351a1210da31ac855078e0fb42d2c4af09561692278c3ed095e12b4254871b07d21c72115c22b07360e7c11f8169071a1be41548643099908ae37c816910be221c4518895116e08ac2788835199212bc255826104c60f7c08887e089e305a442f86f911460f3c65384f1095e12ac31a80c299930f3c6744ca781be212237ec27504b51be66538cc8875b1aa41f683ac899b12bc25484cd07da1be41f486fc994f329c67c46b1820e1ac2664c1690caa12bc25583db02d2329c0828d030f92335c42a8d091991335e66b822b001620fa66bc20103fa07dc0f7800b107e20e41e48ce88f93224c00287c88fef0fe424e417b82f6116a056c1d5015906060c0807a8feb1fd43fb83a299ab00144a44cd3808600fc09cc13900a5333e0018976998b000c4b94cc395a6000c48b4cbb81960334082814b0f711e2e0c8878a997308a41124cb395aa00144884cad801620a2640c003119131ce3908cca98df000c4c24403880604025adc003130d24c622983b2917f000c4b240d982ce0362442c2d9084521e60b3814490eb0b64534451d819a032c0a58105028a147407f487382960332428c005127d20f60018968905f000c4c1482980062462412c17d01e520861958c6d074a150c39d87329037164c2b34815800225023bcc7791027143428f85a890230b44407c22905ea0892402c2610431200e3ca85488e0b1c1412a47f384c2094a3f5c875028d1f6e14987908f7f05ec22c47b982021ede28e81468f67064464b47af80162d6a3d2c003126d0ec622983b08b1708a42c547a3973a00144a247a18016234a38fc71f05a91dfe11d8781044609f43a882f504c21dfc109479f84aa1e7665b82d28f330b7416845858b0a14323cbc003125d1e5625c80fe8f2705dc2984791846e088a3c6c23b04451e2e0b3859a89df13bc0f44787800624c23c2c00311d11e0611d82248eff0b5c3b9477d96660014494476f8ede0e923bdc31708b11dbe2a3873b04a209843b782128ef31cec2a3832b0dee0b4c3bbc26105ae08623bac45308411dce2c283a48edf0b5c168476998da32546388c870b511d6e13e87508eb305440a2474d8ada14622c5c58b04451cce2b382550b270bd42c947318656088c112827d05ea095465b85668e3f32dc37b47118e7613e2387c2a704451c1e0a685aa8e0b09f4111462f85b6160a2d9c14f0b57324c0a245a98322168e0a38101091b052c201c105019d0ec621e83b1091a100c1fd459384fa089a2c8c45305ba10822c5c27d04a1161639d82d08b0722f4168457f8656064412a81490a4215222b9c32b04a9159e19582d48a7f101439b856a87330aec1cc43c389460f0a101c0b5040512ee05984ba8a67128c67742b786160ada218c4a3086106be25281ae892b12b431741b9895a06e222bc4a508ad025e0598096813302cc04c44938942124a23fc4a1092902de251847e809b02dc0264049816e0122204c4a7081101e605a807880eb02d403a4073816a01ca03bc0b500ed12062518480890b128c242447d894611f2241c4a30905101625384048a2f14cc28b45278ae614fa277c57309dd1486293852089b3149c26c44e78ace139a26bc56709ad154e2c585528a9b162c2a645138b16144a29ec5a30a79152e2d9854a8aeb16142c944d58b0a13522b7c5ab0b0515b62d48590874b15fc1d243858aea0e122b5c56f070915a62b683848a5f15ac1c2452d8ad20e120f4c52f03d102c629681e8809702dc02540ab816202aa132c0b704c90b8e25382e28e070c6466942c7858e333a380c17d19751bee1f6878a80a702fc029404f817e013a04dc0bb01351036257840c8def0f3c129407b817a01ea22ec4ad08b91276254849c88b712b422d4459895a1162056c0b90159126e254849a893312a424c448b8956122a1abc35719a914c60f48385198a14c22d6c1e90a6614c22cdc1490206147665c851c8af7000c49a455d854e089a069c0ff01a6030a21dc3a5191215fc2bd85670b3615742d6843b05a91b7e1948255196e0b522c4c2bd070a15bc2c5858905c51b4645382f711391ac627880c28c7b00143dc45e3895a12a4032878d07521dea2d0c3c50796228a21fc5a10c0a12ac25485e2875f114c21f43ad895e18f41d683af07561dda1d6c4af095a1e241d687788d5f1064386459d8b0a1672356c6d1117d1aa625686a88c7b12bc256863c85031b7c14088948d531ab435886af07521aa208bc6f7022e047442f46f79a1a) (ReplayFast.packedGroup 6 0x229422980fb10de17841908105004e045410081f70226061c07f8c83114632ac19c85570abe15bc29083b301b603340a582ce8673227416a827b054e1fec00087c2859f05cc43c8842830f095c0b988a9114e1044452845301f622742f083210a1a1cec16a833304f503ee0b984af09560f6c1ec8279020a009c08a820103ee061c42b811301f6141c285886f0ade321c1d9814701b621ca12bc257059d0c264018250860b0c141844333804e12bc254820103de048c09082a707f50c2629486050d8d0c1625784ad09560c1430284630eda1dc41d586b8860b12ac364830507561b1423286b6860b12b4255879b08ca1d92167c027040207bc0918cd904c212a425783fb04fa05cc42b83cb0ea10aa641c82a718e90a060b98454848b0f341d285810a8e12e4122427b8da2224212bc3cd004e04542d24245879a009c08a84af095603fc08181050c0a1fcc1ef422b850210120b9c027095e12a410081ef0246048415083fa82d30f2407f415b879a03fa08bc2d90ee503d639d84e305b2083440782ce81c313d408040d1822233fa050c0ff020a0eb204ec7210a5d01ae29a820c80cb064c644404586520b52020c3290cd100a66468144804f0104013816910a612ac25783d904de0aa402083ed04c205a4014841300ca01143a8884280cb0f1c2d088a8808b0aa40208119095612bc1ec826f00ca215a014c4ab095e0f64115849f04de0114154804107da098425681fd03de05ac01483eb07de0274035886f108622840b384530e9101ae154822b095612bc1ec826100820114137849f00520fb41f7875080cb12ac25783d9055201041f68550805307f40f7816b07da0194311802907ce01ac04ec751114d01ae22983a5192a15e42a3859d0ade10f417a822504520ecc06882511085011601382a901420114207809d01c22232022c22b014233ec207841100820aa425784ab07b209bc13c8045072a0e34199827b01ea05cc247884b023201aa07ac3eb095e12ac3a5874708c622a41958830814312ac25783d9004e222c13788a5055201041f68261022d0276208840f111e123c4464041804e12ac25783d9095a12a41cd83950082027438e80a1048a103c07a822b09520e541c6826f093e0ccc38c8ced093e12b4254871d00ca08040fe815a848b12b425480410e3a0194013822b040207f4122888d093e056c45c4245895a12a4020871d00ca009c115820103fa038424f862302b70eac07986b281eb222c17486ae81c320fc0fe81ef02d633cc43540a18082009c0fe81ef082603840b5883f10d633cc4464041804e0aa425784ad09560e6c1ca81fd03de0284208841302d6038441f886b111a0ba4445816700821b8c20c86e481c312ac25783d90456127c137841308220aa413080e1114a0f1c2d2886281c311d4425884710860f1c22984f10ea10286013822b073e0e6c1ca838d014233ec07a822701c2056c41f886b1116091414d80070fe909164418395071a220419983290999056e25584af07b20e541c681f703de09bc199819d0bf61bb4232871681c3213400187d68143009c154822b095e12b425580e105ea0c0412b86e30dc21b941f4815b0db6223c110849f01421b62070c22b004e12ac25783d9095a12a41ca838d040207f41228451111a231c425826f093e1f4c07988b901c20ce43554257804e0aa425584af07b208ac1ca838d05ea0c0413d8173091e056c446826f114e0ccc194871682e72134463816710f9056e154827b004e12ac25783d9072a0e342478463111a09bc19982d50e261cec31e40a1875222ea020c73f07d61b72013c4af09560f6425481f703de009c0ad804104ae32a2020c04101420aa40fb81ef03320e54103839b05d20c2418281730dd10c1618282d910b621c40c88826861312bc254870d0e120fa437f430590c621dc0c8882c82b7010425584af07b2009c13a80a1040e0f6c115839b072a158c380841508660ba40ad819b8602089a0b9c4af09520c1437a415b83ee07bc0cd84ad0956095c672815b0b621bb436986eb0de61bc43188173083a0c2423183c28ac70284103822b0ac61054678844f8602089207ac44f0829010601382a9095e12ac1ed83d9045603d414d86b5008109ee458848f116903d610081fd03ee07bc63e85c1107101ae434848f10c9009e0b4822b040e12ac25783d9073e0e5413d83db004e01ac07a430587d21bba08bc3c70ea101ae25684a9073e0e341808451044e01ac18240f5814207dc0f78415033203d2050c207095e12ac1ed83d9073e0e54050827b0222045a182c03d0559028625584af07b209d41ed820103ee0284089411783fa07dc18240a1895612bc2078411040e0aa41ed822b02d20e7c1cd80a1074e045c1f2c2490445045e10383a7073e0e6c14d86bb022e18d412486a88143081c08280a103ee07bc0cd84af095633ec01486430dae1b8437283e508ca16043ca88688c8700a425781170e7a0a6c35d463d87ca0e92050c0a10ac618d60648cf6899b12b425584a90e321c5438b843788ca1d12154c1690e72212213fc3290e3d08ae11581690ca908ae115822f801618f2115c169045612bc25683bf045e1be467c827f078e0e7c1c682a91a1210dc266427f84fe178e42080030f81170608d81190fd9133642a8d090cca226a117c6f9112200143e1422b8df2))) (q (q (ReplayFast.packedGroup 6 0xc440bb8531070a02942688265011a080a0e4c0b90d1602ec0e881c900a2112439a45f789c20ac418785f48bd30e7405c817502e219b433d842d037114d61ce81fb0172170c2dd84930866116420b84290bed111e1ce838f03f607b4223853508b1124605c80bb0382071c33f848188920142072c175026200540f480e5056217a20bcc0b9017601f42248051017e174c15e81a7073a07ec05784c108b61efc2cd86a308ee0e9c20b88c5090216dc2dc87370ae212440bc4449873a0e3c0f684490a6a1efa302c38f03da17ee24e8413093517de24086a28beb005c15d85f380f217a6046804c81cb005409880e500f1178e216865c8bc302e405d80830102119c31045db817e02e42e881330d19175605c80bb0d1e01fc32843ab817202ec1d545c1817e02e42e882bd05661a341f986848b6302e405d80bd0bd201fc2f745a584ca023403a45a1817e02bc05d80bd0c9a198c33085cf0bd6197c0c4818f094605dc09982bd0b5a163c202459d8cc201f4350459b80fa0d3c3514595817202ec05e85f300fa17aa277c16d015713bc0554585817202ec23484650489158e05c80bb08c60eae1d5869084e304643c5416584e2059412e841d040a08522a8c223044e14e611482f5084514d6208849882ff05fc216845c85cb0b9417381a08a5309bc12e4135837e04d4089450f84ba0afc12f450780c613d6040814689e3083429b84b7098913561e483a4899b08e410b44c585b60b4a259c1071932031c26a84f688d70b4c658846a895f06141b6825c895b08ec1e044ab817602f42fb80570c5112a62ea80170be9127e05f80b9053600fa23acc93028d039626180e488ab1ed4001881c827b04f428f445180ae015419c401189ae138c03080110419033e08880ce880f0cb416a417982660af4203406782ee0c4403b8067009504de0bc813701e510f619682d2833f0c641898224821f043c086819e886f0b64211c2d1083f2264106441d8536096a20cc2a104b510564f782a117150dae1118227004f0dac01343ef84c6082a1f6c3290f3d0fae19482d287cf033c0be80ca85970b2c206435986b206821f2c3750fed009e18a802682f711140bd426d84da08e40d043df91320b4a1e1c0050016250a09dc2c307ee04ec2064065879a019218fc4450f7d06e60c181b8812f0d3c3908cb50a22120c04b819702110616137825a80f70c7c0c2807a87671d0403a43af84f208520ebc40b075a075c1fd43ad88160ffa1d1c40b07b9009e01384c4840b009c66341a1804e0e8a0cfc027040905860cf81eb0341057e0b081f102bd091612286a2875701fc329439f8326199a1cdc42305a61cec2ca43958e220b4a1c6c521028d0ce629c820c86670c84301430d85ba15f2184c1d108fd0c160a88028859f196434b807d0ea90aa63048671010219ba140cc6d074a150c13fc73b04aa09f43e3822684f70bd4287822684af065c08142458ece01f433142418326166a117c32b05a5080616c820c83fb321c0a241f785b631920f7c0a3022a010a0b9c4630d250596138825a827b138c10640ff8972040a078c433092502862b68576804f05cc0788027114212ac2548257115203fc4538c7f08ee104419088a510de227405082d50aae16641d781671085028607f8027014208a40b982f5044a09ea07fc02702e6095c20988a881fb064c081402785020aa401380fd19b209843ad83cf078e217a07ec7cd0141009e0138115095e12ac10081fd03ee07bc0918cab19b20f6c13e8261020a0ce42ed40f1814208a418640a181e2028424f822f0bc503ee0aa80c481a3151c37b40a182e603444508027022a12bc25580a101f621741e78cd907b609840828308814303f413e80d1014103f601380d110ba08040f78cab044e0494078839f040203f413c805302c903f617a817301a222841e780f1004e045425784ab07be086408282d701fe161445540f1873e0e6c07880fd027a09f41f2416580da00fa09ec0d101e2028642e81730142228207ec0d101e21f2207dc17304fa32ac68340f1895e12b41cf839b077a0ccc12040d181f605cc20782cf18fe034442b88a502e62274209817311520f340c98027022a12bc25684ab09521a9c22882f507b6041407e850d0a161cec64382d1028e107c20e877081a303ec1678c7f0826103c1d38173004e045425784ab040207bc1ca83ab04fe059418283cb01e2048c0688cab07b604f413e85fb048a1fe4431416582ca0e34434427f98fe104c20784af095a12ac254845105ea0f6c1ec810504c20eb41828701048a22bc13f8862848b0ecc122885a876712b4255832907661d9420d8766876712b425584a90e561cb421b872e875b009c08a84b310d10eae07d84130b610e5607d841302e61b2a1c6c3cf0b350b3e0b9820103fa07dc0f7886f0502213a07dc0fb059e0a041c683c710be0aa665582a90fde00043dd42a9840207f40fb81ef05510e3625784ab07b2098463d832b103d0ce61e783088143009c08a84af09560f3c2c0875109720282167c0fb10b60a060138115079e16920c3c521191503ee0b980fb04ae22a40b9888110ae0a040688833059e14ec27184fb0a4221bc0b983a5030e03e40638411029e2292167c4af09563404105418782e6322c20888a481f705cc42b817304ae22a425588a7095e0f6c1ec82790822) (ReplayFast.packedGroup 6 0x1a5c00f810b064611441344095806202e422a806900fa0e3c05d83a103da0f8c1448699055e088434e83650bf60142049c0af00d2069c66580750b5a16ec0588737097e02fc05c845500fa174c1c780bb03da02540248377003e008415482cf07ae0f5412285df090618d422f817307c6126a03ac0bf01721154034807d0ba6069c05d82b9057a0b3c2ef83d107aa0914154801f012d01a622a81fb017e02e405780bb03da02f434585ff0bb201a404f817f035a1674252831101261044329805103a20da403a876303920e9c0ef875702761bb4207812b006a13bc0b5863e83bf02bc22a80b90d1602fc2ec80bd0bfe06b42ce84a5062205fc03480bb01261044329805103a201d43b18369013e0acc01b8095025e1b3c1e98245069e15c42dc8484812b02c429884bf012a0122049c0bd0bfe06b42ce8311094a05fc03480bf0bb202e43458455015e02ec0fa839701261d8c2d280750ece0744245809d88de0142049c0b90d1611541c780bb03da024c0e881cd00a21bb404cc3f50bf5024e05e85ff035a167418884a502fe027c03480bf0bb202bc05d83a103fe07241d3840d012616b404c85bb0d9e007c3f1802f07a209141a78484812702f42ff81ad0b3a0c44252809f00d202fc2ec80b90d16115405780bb025e04ac36786ed01260f541fa82450eaa01441a7848505720da404e41c9894a14cc22b87670b4e0f4c2d6812f0d9d06b60bf809f00d202fc2ec80bd0bfe11541ce81fb015e07240d687ab08ba0e9c2958763092a1adc00a87ce835b11540e4817f013e01a405f85d9017a17fc05c868b015e02ec208865300a212840d68763026601d42d6837d061616ec3ae848508521d9a0d6c0b90176115420886530cc601420bfc09f00d202fc2ec80bd0bfe02e43458455015e02ec0f2816d02ee05c431f859d0e4a1124028836902fe10ac21682450eba0d3c1858057090a12ec2dc801f004215c436782cf057a0f543b1417f817a17fc0bb859d02da18fc1ce831e813f02f42ff839d082e027c0b681770c7e0c7c2ce409f872e105c05e85ff073a027c02b82ed0eb9027e05f85d902fe1b3c0978069017a17fc22a80af035a0e041be83110646167404f81c903d106b61cb8417017e17640bf86cf017a17fc22a839d017202ec1cc8753035a0d341a482cf0eba084417441ad817e176405e85ff02fe1b3c1d9832282ff105c05f85d9073a07ec0fa8093048a026409881330d6e1d8c24a859d08361c94064c0c902c502660498245069e02fc2ec80b90d160e3c1d080990ec60f543aa82b9004205fc25f854d0092099c0188035006e092c376875707ee0ab20bfc0bf0bb2024c12280990ec60f543aa8021017a17fc0fd81f509d614940ae872481330d3c2518069017e176405e85ff01721a2c22a839d03f602bc05d85a5057a167422e81c9074e0b8c2c6858f0e6e0ac42d6866502da1adc31f81b908921d4c028830f06d215aa049c069017e176405e85ff07a60f5c3b1875500420d3404984eb013205fc02a872482ff07ec0fa815c812702fc2ec82bd02660e3c1d084bf0a9a1cdc1328267080a00c4142824b07c60ab43ab406988aa077c0f081b1012606b404781b50d9e1c943b383d30ec6158405f85d9057a02f42ff839d009a01a4158830b062216343ae859d08120e9c0bf4561817e176405e800d0bfd152e24282b9013914ae09982bd0a5514be05d80bf0b9e193422a812f026618b41e985de88fb0f442b142e185720084297854b04cd011e05c80bb08aa1044291805900fe194c0288361094202fc2e883450b62105c057842908561a1c33b830b00ae05c4023405988aa148c2d88411082e02fc05c80af0176172c307865306c60144250847d085210ac3258637067e0c2c0b88059008f2064197832d101a0b8431185650ac21f6425e852f008e01e223ec0b90176183c0e88363017e172c2d8839d03f60eac2b1834308fa16bc2db85bd0e6e124c23f843307c6116c1d382e30c9e0edc33086248a47104420b8455073a07ec05f80b9017602f404080830b8e1794329805108d20d840e385230c4206a405b85af0b6e16f439b849308fe10cc1f1845b074e0b8c30e83b70cc2181a291c0b9017a02ec2f284290856185c30680591031055e05c80bb08aa104432980510c3607142ca8417015e06242c28195085210ac32e863b02e20164665852302ad177e05c80bb0cbe01f434f448f817202ec22a838f03da1264028839d03f6116c2ca80bf08160edc1da8667091e005400d85de8ccf02e405d862700fa19b2331c40f0cc5199600a8175009a024c2d64663873a07ec22d80bf0bb202f42ff840b076e1adc330c015091f1f543e8848f0f95194e1c781ed0ca5167622a859d0ec9091622a80b90176091232ac39d03f607d41cb805700aa057417687228b3b02e405d859c8c7f115405c80bb0e6a19f403f863e87cb11dc20983e4887f0f2421f46438816190c23783d88ca7103c24c464388160ff231ec2a104bd18d609984048a7f04cc15e853e8c530c443c9462384ea0972304c0330fd105ce0b9846708ca1a920b9c1730d1517ce25e84d10be50c2605c822105321a041d4889e81530da4184407581520af4099853103d202442708074815304cc05445a582660c440bb81b50c1202a605480a703d20ac427085a48c1306d41a782bd0266)) (q (ReplayFast.packedGroup 6 0x1e60fd839d003a016422e83a708aa02fc05c80bb03ea02f404185c70bca181c0ba8131002a024c30e83b5081618443e587cf061e0aec04a850301d2039c06080970096132c261807902aa058c3064097817202ec0ff81ed00620474093860a812b02ec05f80b90b8e0aec05e85e5061e0e3c1d082b10a4e012c119803104360a1c1578614812702e405e80bb08aa007404185e5017e171c00a813102ea0af4171858d0b1e0ac4282804b000e039a010c455003a01a40fd839d00b211741d380210372024c05f80b9017616c42e5860f0c9e191409982bd05c6005c2c682b10066012a049c1fb073a007402c845d074e115405f80b9017602f404185c70bca18743088133057a0b8c18780170b1a0ac4293804b001208ca034c0b901761754041861e80cf00741ce81fb00b21162010c01d073a07ec05d80210ca2016424a4021803a11541ce81fb017202ec041861f0a46125200ec455073a07ec05f80bb004219342e7801d026204cc31385df00ce167424a83b7081e116a033c021003a115405d864d017e173c09985df00ce078c05e85eb062201dc010801d0a5e091405d80bf0b9e04bc31684550c9a04cc2ef83d50cb20d2c15c81e103ce02e430d80af09b6130c390856909060d9c034865a80eb029c43f807680cf02ec05f85cf0262189c05e85eb03f607fc00b8657077203ca024c31102ee137201ac46f0935007605d80bf0042173c05c861b0066007405d80210c9a115405c861b038a02f42f580af03ea0e5c01a845f0312122c329805109420da40ab8048806b02ec01080bd0bd602fc2e7800d017602fc01085cf00ea012c15880bd0bd600d4033859c806b007405d80210c9a02e430d81c5015e024c04a81e9034600d204ac0bb08aa02e4250809d0f59024e05e80bb004217ac0b88035812618ea00ec0750176008432684550172186c0e280bf0b9e02541bb8097003a014401a80a90096131c04c85bd01e102a605e80bb0bd602fc00685ce8133025404b80bb0042193412281a9094602e430d81c5017a17ac1ce81fb015e1324158872103d202dc0bb841708b2167201ac0b90176008430d80bf0b9e07fc0f68031006a18cc0928021017602e430d80bf0b9e00dc32d80350c66115400e8051012a025c03a864d07c60fdc054822b0bbd007605d80b90042186c05f85cf003a196c04c80350c660fe43024099804202ec122809501720ddc32681a90946186c0e280bd0bd602bc2778641089201262ce81770155007605d8021048a02541a3865d017211541a582cf06ee19340d484a300ea186c0e280bd0bd602fc2e780af006e13bc32084490b3a05dc05884bf0aa6012c0248017003a195c16387030496086c1454097848a02e405d80210c9a11541c781ed08be065c232847b00a212642078860812b02ec010864d048a06a425180750172186c0e280bd0bd602fc2e78455015e0254232805100d2196c01b836709de18a432084490b3901a622f838f03da02e405d8455048a0084326846500a2126424d83e300d211042d040958176008432681a9094601d405c861b038a02f42f58455073a07ec05784830b5e16e42dd85bd0b5a05b40bb81710c82167431d844900a20da4249857108660c2c2f1845880eb02ec010864d0172186c0e280bd0bd602fc2e78455073a02bc1c1837f05720af415982cf0bbe196c1ea83d1048a06cc03484830b7616b40ba816d02ee189c320859d076e05ea034c455071e02e405d81ed08be1194017c05107e6126a010c455017201a42ca807d012a025c03a81db031e12442ce8311004209142cd84310b6a130c03b845500d201f405c80bf0ba6165404a809700ea076c0c780210b36091421885b90bee1a542db8737038619d40e0867f002a19b409b83a707720b8c2ef402188aa01a42ca807d012a025c03a84910b3a0c4405c80bb038e01440e18675038219fc0c680bf0ba6069c1c780af074200bc2ef82bd01320aa41eb869700420d34072858d0562153c2b8804904ce0a0c018824b0d320fe415640e5817e02e42e982bd03fe07b431a809f87c6048a04cc2bd003e042428a85110562161c0268409002a0e9c09b866c805f02e405f85d301760f441e98697005e00843ee4097817e02e422a806900fa174c05d84a70946177c35183d107a61a5c01780210f51025605f80b908aa01a403e85d3071e07b409581330cea177c04c80bf01721154034807d0ba604cc2ef80bb025e0aa41e9824508ee05cc433819110f501d605c845500d201f40d38595015e02ec0fa839700ea0de41be830706160c44187869d0d36167434a84470bd201442d6853508be1614214848a80eb02e422a806900fa165405d807502da05dc0b8867f0b3a19ec2248051012609142cd84770b0a10c42dc85af0b7a02541b2869d0896123c0bc85de812b02fc05c845500d201f42e980af0ae20af424985df0866123a049c39d03ea0e5c260842b0826122a03ac0bf01721154034807d0ba6069c2ca839d015e02ec1d080b10b5a332c0f485130a9a1cdc2dd8cb50bee1a5403a80e501260254298859b069a0d24167869b07a208442ef8249074e14aa04ac45500d201f405c866d0d2a02fc2e981a7074207fc1bb8095080a177c1dc840d012e0914241817307e60fd42768698812f02fc05c845500d201f42e981a70b2a02ec1e983d10552) (q (ReplayFast.packedGroup 6 0x2fc2e3800d00ed007e05d80bf0172171c15c82bd0c260f4430e4017803a02e405d8455002e1044017807f0ca601441b080bf0ba20d1401085b106221294057801f05c20cbc19588b2803f007422a802f00fe02e405d80170822194c0288361017e17441a280210b6205dc18884a50d0600c401b83d5055206c400f84e900aa19dc15b84270d0d00de05c80bf0ba202bc34685db057a00e2018c0b9017e00342e8402f88aa00742d880bf0176172c00680b90176115400b84110ca6014400e860f06c602fc2e58417004216c40bb8311094a02bc01780310c9e00dc0f0812f0c560f541e986470a960eaa01bc0bb015e16c405f85cb0172183c1b180310c9e074402382b9006e11f4323403182660af4023402f817202ec3078455002e1044329805103a2007405f85cb0b62008425280af06860d0419f80690756191c325864f07ae10bc099862b0c6e06ac0244017803a1154018807f0b62013422a801d005e00c403f80bb0682191c19f864b017e172c00b864f004200cc025404d817602fc00685ca809702fc05d85cb057a04cc1ce839700960ac42c682e307520bcc1088644805f02fc05d801d08aa00c403f85cb002e193c15e813306c600842d8817706221294057838509a2003403a804a802f02fc05d801d08aa00c403f85cb06c600842d88177062212941c780b9015e07b4034802f0c4a01641c2856b0ae213442a685b9009a18ac09780170c8e0f4403383ab0366117c231853100a2073424d83f50c61013603480bb03f607d41e983ab035e032431b4017817e02ec2e5839d074204bc011804d04d2005c103864507720922033c06901760f541e881b309060eaa02cc01d08aa00c403f80bb005e189405f85cb004216c40bb84a501720ae415982bb0c8e192432283d5077218ac02c812f00a207440398036805f115400e807f00d202fc05d85cb06c600842d88177062212941c780b9015e07b403382b90566191c32483d1075601e422f8463005d01e603f80bb017e172c05785b106c601a403382b90c8e0f441d583d50366005424185b5098601da034c0bb06860d041d583d10c8d019e00a8131008f01d41c284d1009500de05f80bb0b9602bc1bf82b90c8e0f541e881b3075616b42dd84828063008422a801d0b6205dc1ce80bf017202ec1cb85d10c1e00dc33580150062014403c807305720af4341868d07aa0f4415484770362007c3f282b704f20bcc3434031817200dc3358021003a11541c781ed006217042fd40318b6202e405f85d1002a04c405d860f068a05dc18884a5015e07d41cb85f30b760e141938030806f02e405f85d108aa02ec1d081ff006e176c097812b055219cc1ea8683057201e402383f5081900de00e80b90176183c1a280bf0ba2008422a85b102ee0c4425280af006e01441b080690d02019c039807905720af415986830d1a1a141ea83d102760aa41d586730362120c0e78c7280f3115400e80b9017601441b0860f068a00842d884a50caa080a039c1f5072e117c245856280cf02e405f85d1015e0e9c1dc806680d3005c15d80398be60e1201bc01d017202ec3078345017e174401084550b6205dc18884a5015e00dc01c83a7008e019e2c4868c808f0e3c0f6840b0bf500e605c80bb0c1e02fc2e8839d015e0e840ff80470d1a103402c83e30b820fd4342852d070a19cc3c784d1097a00e414685f50436019a023c38f015e07b429f83e30bf500de05c8455003a16c4010838f03da0dec192835f06ba1a14344803700b21a3402380b90176183c05f85d102ee0e741d083e3061218d42c685f700cf091c3404059874207fc1f9840c806f02e41ae868906f60e3c0f683a7006e1024346840b008f113424e403781720c9c05d860f068a07d41cb85870e4200c621883ab08de122a010c01d08aa0e740fd80bf017202bc05d80bd004201fc1a280810ba217bc3478037008e06e422e84950d020e9c018868d0bb60c3c25382e30b1a17dc2b8816d06c2120431f4047806e007422a802100fe02e4040868f068a02ec1d081ff082e1044329804700a20eac1b08563036a12142d785bd00b207742ed847f076e0f8c2064059882e008422a801d010201fc05c868f008e0eac0da8345090a16dc39b85af0b7a02ec208865300a2158c1b08037017e17441ce81fb00b2076c249843308b60e9c1db803108121a3202cc4170042115400e808100fe02e43478047075606d41a284850b7616e405d84110ca601442508037015e16b402c81cb0c7d016605c80bd0bde02fc2e8839d0bee1a041dd817a806f007422a802100fe02e4040868f017a17bc05f85d1017619ac00a80370822194c02380510ac61f5201bc455003a008404080bd017201fc347839d03f61164222844300dd00c615e82bb0d1a0ed43404021803a11541ce81fb017e02ec034805900ce117401080790b62172c0188037057a0aec32783b50c8900de05f80bb0b96189400a81310126012a018c0bf0176172c3128015026205d405c860f03f60e7422e83a7015e07d40188037014a192404a864f094e0b8c295858d0b1e1384282807301d203040a981630c6d02561c783a1076a102c22782ae812702fc05d85cb0c4a005409880b90c1e0d8c0fd839d08ba0e9c057839709960ac4268853d0b1a102432783b50c8a1e9c1878235070a081c19f82f30c95) (ReplayFast.packedGroup 6 0x30042088bfe859f2fd42088bf0858f2aac2088aae857b001c51a42b585b62fbc15e820f04c2107415a42bd8a6e001c25b8a0b06661312134c32d04d10aee00089ec85731da452d42b79012009a15ac00714150ace16d85508563001c4e242af887a0a0e2ac82830abd0ab662782a714490aa611985210eb10a261258288854b27940008934851b000c4ab428b85ea1572144c80714a6009c52a4287800e1ff2142c00714550a0e63885210b5104f60ca813c84db06440ca8b4c84d3065435e4267800e284a132c5190ada1dd2128c007143d0926180855c848f001c5c3418b879e03a20bbc3cf104105be16d855104fa079a03bc2df02a2051c28f851909ae138c008856d19320184031820d041e1084048830f056a01da084c109031620ec0b7407782ee01dc133854d09bd07760ee82d0848b046c4f0423f8322322407fc58101ae03fa11bc007139908d64228027176d08ce16d81d08463001c4e4422b800e2772110c3cf0b01087e16f8c9884230f1c2c0420b85be29da104c0e30361080e08d8c608263098409841fd85fa0a9411341e993da0a9c5bd41e386560f1c0f1873b103631e20f3c32b04aa32dc26241e5878e03a20f1c3c7074907861e480e883bf135460840a5814a15720eec2f50642089412e822904c208220edc19118c5076600389ce8157127c05541d18abe14ec0bd40e985b603a403541cf89c61cec024c20f00920b4a074c22901d1073617c82248157107414d80aa83970c3460441b385ba0b4a0b8c1b30b0102d60058b7c81670f3c0b8406b85b601aa02ec0b3016a01720e4c3cf038f0cac1d28c790e76087c2b341c585b208ba04dc35b0135070616d81c08387053c0c8810708e900be150802e83830b6453e41b982a2058a09ec2df027906d6002893c827b054409e41b389f606c60a680c4835f000c4bd41ad83220e320d5c04306de0cda0d4cbdf1616064460541a7832204020d2c2db11f9068e16d82d9151d049e16c8126831f08c4071874e81f71c4407d418d81be038c4a2418985b20b6c54f418189c6151c2c5820a82ff138c39d817b902208320bcc0df01ba23c2041c083144e0f345034095865602520bac357005905ce1e4858082e3064464741638322051a0abc191027b04f40a341538a76083a09dc0c5026707f427b4131811600b2097c13d191504ae50a83cf1405049e1ef820c824b0cac0c88742823b0cac1e7857c81e3002c05840e9814a0892073c4f90189039600188ee81930f3c12a40b7829e21e2058c00311d502be00288e281330e9427180a5013102ae1b5825e815327f4053c00311e9029617a8772813f031464885191915027613e819a813332e4106409785e20e4417740958f3a094a049c3290af9020e1e583cf142101e619483cb0af901d60a387430a3e0c8427184b504b901ce19b801680d3053c033c195065a1d0a013c2990446089c12d802704bd016614c86fc80a30e2419b404d84b6097c13083211945012e2be8c6500930c84130825c808f0f3c2bf4039846e09b2010c2bf004100de13784ae806b0f3c1284031863a0602017c26104b5008e20583be80430b0410a401f867a0e1c19d401d8222032a00bc38f017202ec0f68455003a005c0408083005e0144011801f06ee0dec1af8615004218840d484830b6e1cdc2fd80bb017e02e42e383e307e618d430e4021817202ec22a802f00a211bc0fa83970041008e0fa839708be1784010c6530915007e05c80bb08aa00bc0288021003a005c04080bd0106179418880bf0b8e12941c780af03da00c40ec81c30c1600dc00f8621090616e42b882bd0566187430a83f507ca126a00fc021094a115400e80170102020c05c80bd01761794188803103b200bc02881c30c1600dc01c8517031a077405f85c7015e07fc0f6801f0ad61cdc01a861300460aa41e9861d013e14fa011c023021100d600f80b901760f4401a861c806f02e405d81f5072e0d0c19f86210c2e11bc212848a806b07fc0f6809f080900c605c80bb08aa00bc0288021003a005c04080bd0106179418880bf0b8e12941c781ed0062163c01b82a9034a04bc01c837f06860d04310861307a2187401a8404807316ec05c80af01760e14241801f0c4100de05d80bf0172171c0578037070a0ae415e861307aa187201bc0b9017600e2018c02108aa007400b8081017202f405d80830bca05dc05f85c7094a02bc01b82a9006200e61a183410c420f5c309403188aa02ec05c801d002e020c0578021094a020405f85c7017a17940bb8037055200bc0288311071e07b4018862107a6187429f803587c600d201bc1a5025e16b2018c02108aa007400b8081017202f405d80830bca05dc18880bf0b8e129405781a9090616b42dc8133025e15c430e82a905720f54309402f8042115400e8017010202e405e80bb010617940bb8311017e171c25280af08d20d840e3802f0c420d0c0d484830b7216ec2b885ad05720af409786130c3a0f54154402f802e071c00e836108d2008422a8081017202f405d80830bca05dc05f85c7094a0e7405783a1005e0d0419f86130c2e0f441eb861d055204cc0d2852b0b5a0e9c1d485c30c2211fc249821107d210d411f861504421862017c455003a005c0408083003e0d8401080b9017a02ec2f28177062212940578385097a02e405e80bb0bca))))) (q (q (q (ReplayFast.packedGroup 6 0xb1a07ac16701f20cac023882107962a042088a7d029e03d428f887881f328ec0328a4b0822291c0a781ad0b6603e401441dd80ba01ac53f8a49047e0ab41e78aac82db01740358127149e28dc52c81910f66059c28d804718e2294c6318288825b27ac000893a82132da42088b6480bb042413482db024e04b40b6805d165a2cec0ee81910792143408180ab0489077616d84e30e760774262416d95ba03a41e48ace825b04b4178814d056608cc13e8521028e06445ba8b7b078e079a096cad703ca2b72084c269056209a416d812705d20bc402ec14d0466136427d85211932017403180610362031c0a38145011e05b4096819102110bc6596818b16690ba656b80e905730f3c5674269824e0ae4167806b147229345338a6b14b60f240c8826918da323c0558c7114d2040c20882f0859f0a6412f825b0642098425842b994c628e40bb8a5a856f32fc40b419d85b6096c12f82610642067215ac3c90ed109c61e48270849f11c41f04127824e0ae4055824b00d6093c15b82b304660a6429082cf056a001c1e28a0f1422059c208875914190b3e29083c9000e276c3d98a30856f093c09382b9015608c4156c0ab079a0f2411b8027053207b40ff881904be04842398400849f049c15c824b049e0b6c15982330532136415682e908222b3c5be81511932018c4d5808b04ea044401642ad879a0f2456e8bc70322104403b8bc4849f049c055830f0572049c1e482b714cd067645e84c4824f0ae4035831f033a0acc11981270a42093c00382ad17e6059c64b8759032a0b3a156c3c90f660ab2127caeb079a2c7458f816708221d6458d4127879e0f1c00382330a420acc13e83250656000c26285590a86093c1318127054e256a093ca0f134e049c43c432595e20a9c4eb419d863e0ae40358325155a29d452083cd0f660b1c290819c864b0c7c15c83c7079e0f2c5408a7b082229f416c80070aa20a9c4e4431f85720c7418f8ad716ea0f340c88bb300ee0c8e2088bae863f0ae41e383cf063a0acc0f4800112790c765318311879e296a187c9c900022402185c411131d0ae607482b8808f0cac0c880470b26328215cc2b911f61da448042b98616000c15c430b800628e2183c41112450c0619a801685d32e041e28b7a857b0f144b042b185320aca13fc27f17fa0f145fb427f879a0f2462b425584aa2fb41e58bfc84ab0f341e78c4c84570d541ec41d997ea0f145f741ad85b2322c29081d0833b0b640e8417b8a8e09fa0afc2d902f504be1f8846c824f052c067406b835a113c114819b04fa057c0358413081e07640ca812f024e02ac0ce814d028e147c28c84e3192208340d882df01ba2662093c207012e049a097ca6517720b7c09741d984522ef45598c59029a0b7c19c80dd133906b6227822902be01ac5218ad9029a103c59182df0672037448e415f80d6104c20781ad0336113c13e822902be0cb4034815705d208ac05581d884571b0c555415f845209540af80ab045605341198521000e051c0c88a1082bf03040af8207012e007c180814d05b608cc39484d90a42141a12ac22904a901a616c8068835b103c209806b089e08a4183830b0562053411981ad0a422bcc0c9814685630ac415e430b84522cac16c814f05f20ce2183ca3915be06b457142bd9482291c19482d9029e1d0c0c98a3a84f7053411984fb0a4206c406a814482af053416d8066827b0ca413d804080d704f4103819b089e09f4114806b0826103c04b82bd02ae049c12580ab033a065400380771459067600389ca824f007c0ca8161024e06745f68bf9065e0b7c3ae419d879a0672093caa514ee0f2c0934157956631640a882df02ae2ff215eca43164e2c8c0a882df15da08340c987ea833b0654093814980ee3122093c6c10a9212e40a4406b889e08a40cd827d027a104c207806b0156067415e8195065a049c0ec82db098a019c2ac814b09ca001c40b89e7019e26a215ec22b05b60af40a88233041a1364290853700c6051c25b8081098908ae00389d0833b02ac0ce82b1045606b616d8151046608342908537028e12dc2ba84c508ce22120cec00713bd01ae1038097003e01ac0d68195065a067416d84c500ce15640a5815109ca150c40b86c11386033c5b2419d865a06540ce8aab05b205843ae419d879606743608a570a8a152464384b90b5229f20d6c301060e314c0a88bf5035a08ca183c19d03ce0f3c6014301955e067455b406b80d60c1c1808b1b15d605440c9838d04650c1e5208a4706520b640b08509147501ae5258b1f15ea0f3c035430185b60ca427842b181560ac20a4c5210326052406b810285d329b45348127865a049a0e2c00113a9067616c841f038901ce0f6839703ea0674039413d88260c040cd844f0452103c12a8bbd14ca04f45dc425584fa095414c82e9060e08cc16d84d9041a14dc25b84c5087a0c845e4862302a232644da430794da0f1453342e980d60ba4534425584aa0c1c16d820d0a6e12dc262843d06130cac5d9430794da0f2c531425584aa0b6c0f38bb3175e0544033425594da298c534832d04aa32dc0e243018826103c56c8a3915c62b7c11981510a42051c0c98ace85f3037449342f385b6012a178c11b140104ce09981b085df2a340d1840f08222a44549832d032e1af2174c2d900950b8e14d822685c3) (ReplayFast.packedGroup 6 0x3d464c8063041e04c44dd406180ce04942098c36801f00bc0a682db039e01a427c851f09b206c40a3806300c20644040800f098a155463b8025041d00be080802f02520c440e3402f8252298c0288411025204040c482f714b6068c1e48a6714d20b6401741a3822e29a20c4c0510252104c535418184be11cc1fd402f8012160c01789c6824f11e40934157882629fa094c00b020101262af853b05b20122080c05d14e6064405a8aa102022a6c1e78c9b14c1049e08283e082030174530805d14e602d455080510f66147c0e782d908222a7a05ac41300a1023e0ef8bcc80cf104c5f4405180a2019c02e8b17000a249a033c051011e019c57283cd02020bcc57d408f816a023c0c983cd00ce01442c08101097214840a3814b029a100c561410185b601e205ac067011e0f34179408f811e019c16d805100f22baa047c08f00a2019c0ce82f3078a2bc4150800913ad023e028808b80ba2ba2012c261029a031c0318105004a022c01688cc80cf019c0288075800a23ea033c05d147e0146047806700a201d454982db03160f241e78c23183a06741508009143101d603a8067011e014405a810107920f3c093800b1765049e0478051033a002c5e382a100122802080c00b0ed22d0205ac00b14d901d60338191011e014405a83cf001629b45d982db029a01d205ac08f00a2071c0058bb305e629b2047c05d00a22e9c028805d00ce305455182db011e2d843b4817302ea067415080071445023e0c8814d024a12cc3a18c3913820c84311406780a2019c002896080d314ec2af804880cf014402e8bea80a301440338069079a0cb4093832d011e0f342ad406980ce014405a83cb078a01a205ac06700a20cb42ad84c5011f0b4c20381a305ee103c548406994de2f3c5e8819d054200245014067816a105c0348067079a040409482db011d04a61e68769149904061e68157065a0654080406780d20654196812914b60b6c26280670ab2052c27288171356033c596412980d2055c52d41018876103c53540b580a20cb405a83cd0e160f34196800b14d213140ab8283167902d602880b505b2019c0a8800b14b50246150819c80d3002c028c05d00a22a1402e810100a201a40948a7314c20f34048412980ba04a402e8a7314a20624157406980ba0404028806902530f34539406980ba01a454f8a610123326c2078aa080a3017419684c5096e04a419684c500ba04040b082db0aaa31dc048820f04c20e9c25b8207033a09741b68051066e0e4c1aa83e107b21d7c09f840d07e61d842308c9481230cb4262805d096e0244094c1751929042e0a58180820306540cb8bcc81230b6c19684c50aaa31dc1078261012212dc02e819d04ba0db419b835507b2102c0b98c9481230cb4262855909ca0b6c02e8c0f032a055c033881716ba052c06789bc811f0cb421e81970ab211ac2728c71102e021c12b81010122023c09484850b7e042a028c35100a1062e2bb877318ee08720c0c0cf136d05d60ba8c39079e2faa0bac3cd07962f820b9c17318860f245f54173879a0f145f2416f940a0f34511414980162972028c05105d504f624383d881eb0b6c2af853b0b021314126820e81d3188c13a811102ea033a035c32b0abe1524399405d8022017407a80e9027a2f3c055806b140504f600883c9027903a6008805d01ea03a2095c00311cd03a6074812a827b25b460c80010156285a095ca6f150e2a341e48a3d05de012a093c55b098903d6008805d025603d40b7812682570f3c1e38bd0824f062c57240f580ba0044546801103c628f202ec05d002203d41598299054e091c50a40f580ba004412582b3054e03a41e7812b00d700044a7405d802229bc51e82cf02ee2a1a02cc00711dd011e20583c0802301640358047024e2fec576805d002204f407a8bed0156001c5044011808e049c5768859004e01640358bfb02ce017409e825508222fe40a882df0eb2147c0088956827b059c64d8305032a2fe42088bfc824f016402e804700d6049c09e83cf079206b40a4413d82e608fc592412780b20174023806b027a049c1e783c9029104f602c805d008e060409e80ab050e009a0c0c05d008e01ac093c12702e7059c032823f060a2c8c2088b26824f2dac3b48b2480b3011c5bb805d024e053456c8191028e14840b98bb7008e07745da805d024e05345bb8ad90322051c28c8c91018e041428f8207035a01642058ba907ba09840c041dd80ba01ac0238127029a2ddc56c8191028e14642b68521177605642c08bb9035a104413f41ad80ba0534023820700b204f20acc2df0ee90526590827f032210440a440598182009c02c81ff072e07d40fd839d0fbe044c0ac82eb020e12ac366413d879e2c6412a84110279049e0238127166e011c5bb8047056a1da411a816d879e2ea20a4c07718a904f60c883cf0291049e0238ad881eb0f1c1e78bf680bb011c0358ab1148629dc0c88a6519360ab41e78aa4808f03d402e812700d609ec0238167027a08cc29087b3192e1d645a4841104d904f655d813d03c22b1a09ec2b3054e001c4e9404796962b2c0238b670156001c4f4404783220cac02383cf098a035c66e40f9879604f207ac16d00ba07740b380f901ea06b40f281e714ea02ac11841e7879208fa0f2caa9015608da0d6c0f9059e29d40c88065035a)) (q (ReplayFast.packedGroup 6 0x4fc206415f86a60db4660415584de334400b412789c61cec0af4123865a0adc21e401b82aa049c1ca8cde801b08ec006401981c6048a00ac0150036177200ac019002a1802098cb3d1292038c5df405180a204c45fc41cf862a0c5c03341c989b2165a0e3c00711c904261478790806f00dc08482910309070615e895a814302843ba415585ba05541cd41418016254a087c2c1059a00fa006c2250446043c006410b84762542075c3cb0215032e1518140815b03ac065403b86de02b419b801f00760d4c12d40ad86de02b2006c371001906d616c8437029e08340e885370a4215d40a28439084106b60a8826510f1069e2ac85430e09068e05e80d08043188c37e836d04ea005c0108219063233340664169829e041c2d54165823205a2029c223044e08e40b2403d807a014c02141a18142108209ac3d9026a0f720cec0031311060e37384ad03061dec3c0414382860ee41654199879e3192068c1850a52034400b4053858a014a097c329079e064c1f682d30ab231c4657812f0205062e18d82c1019906265e2814f171505ae17e822682cb0bfc0664163832a06444b0414985fe089a0a0c293019904ce13c821880a301445eb82dd14e104c60e08bdc82531434043c4e7010d048e091814d02aa3082091cab5029e2a2a08ec1f303f2057208bc11712de05544814117829e0534485410f857e08f410a410b865231e202ecb2703262bf2006c00d00b9009e0068026821300341724101801a059207ac00d021d00e6006803881a3003410240cd801a068205fc26f043102f614d8184817704340a180ca81730f2c36f407f89ce205a03ec14f027501ce16d842280af0374062403384c20342006c00d020200cc436849f0fe200043de40338202003401980090fe101560b38758806702fc05c81ff03da00fc01e82a1024500ae0a68132802f09bc10a400d801a104c039400d801a086c1ce838f03f602e40f680bd060605ac037400d801a1044039400d801a202c3d880010fce127c080400d83ea07ec0ae8397073a0bb408480bf01720034411882b02a20b742eb86790202127c304400d872e0e741768109017207d40f680bd001a054444b801700aa016c2f8807d033217f200bc151029a20dc1cb839d05da07d40f6802b00660c8400b4033817602e430b80bf0b9a0e3c1cb865d066a127c0198800805707d40fd815d072e0e7417681ff05b6222410b80f5019900360fa81fb02ba0e5c1ce82ed017e02ec05e810b05b60b7444487cf0056179c00685c880570e3c05f80b901760e5c05e8057011a17b43f1807f00560cd42fc410b817202ec31c867900fe01f43a14073871e01ca084c7c500062112080c38f03ea0e5c0f681990601006e00d85c4802f066400b40f5847603ca029c14100a502d60cb81931579023e0c887b7034d022e045808f06560cb4616408f985e0cbc615408b96162c141948b02810302045668ac506522b0a040cb6d065e0cb45b1407780ee2ef456c832f175101de03b832d06522b5a03bc30915c501d603a8b93172e0b7452f407580ea21d4532407585be0b6c5dc405d842e0854189835880a30b64105402f85420132012c0031301003e007802500ba2be40058ad0804b01440078025005e02d416d807500162b8417b82b90ee501d60058ad680a302d40178025001e01445208a4905ee10445238117079e28ea017c05d001e2b5402e800f016a2c5451f8025161a01440b380f50a421d642088b12804b01d4012819d05b6073c017800f09aa002c56e82a10012275203ac02505b6073c0ce802f001e017426a8b11054227640038ad4805f003c567800b005d019e20583bc805f003c0454025801e017403a8a3e801f019c012802f001e01dc16d81c9150d01de0078067004a00bc028811d0826306c17b8423045a259a033c05d001e2a1416d8025005e0474606402580ce00bc007802505b6002c0ce81cf0012135420a4025804a019e02e800f150a0b6c0ce81cf011e0a84509800112c900be007805d179a002c5b740258292003e0408025005e01440338191001e01dc0058322801f003c017832b079e0402033c067010302040c88025001e00bc028805d0ed20f3c03b84111869040614184c4810301740078b73004a00bc16d805117c20cac07a84c50a4215542098c7717d2083c43c826302150096040802f004a0b6c0ce81cf001613540048005128e0a844714081804a019e00581b4804b0144125802f05b601740e7851f004a019c0c887b300ee10445d1406796e6059c3ac806188222f9a012c02f00a2092c02e8025032201dc209841118890096028805d00cd003e012800f005e0b6c028845f010201840c8818b079e01dc084406180c20206012800f005e0b6c02e8b45023a2d62031c3cf047d009601782db00a2073c28f819d004a003c031819109aa051c0a88009000a24dc1508069882223d2031c02500c3003c002892a804b003c02e8b450322014401782db039e147c0a3815108222d7a007c061005e0534031800f05b60144005806905ee18bc16884230aaa157c11684d30a42058c012406980d204942098b7e80d3104c5d84061805e053400782db00a20174040806900c1018e16d84f909ee135c39d8c8700c613d4262408196e604945cd4069801e00bc0a682db00ba059c43c87070a3e148408284d709c6) (ReplayFast.packedGroup 6 0x716001895c8387000c4ad418f801633120bcc00312e905a6001890882b7002c45f412b80420376001896680d300840348040818b1604062802881ab05340b880d50051031627d80d501890326553841301be2ab4208807d155502c60078c330022305a04fc32b024a0b4c64f809e80d3002c0648069000e063c19580b104f2104c10c82d705a6157c00180490a42239c3d988f681631e141958049079e1044001870b11e9029e001895080d303240348021000e02c420981690822037405381790256000c47b412b80fa04aa06ec183081602dc1e38a17146228bc06e807c816f08ec398409f979a2f9c05b8be880d3027c0ad818f04c603241958ca5000e000c034418f8042001c0b4c00311d9045600587868043002c08a8021015620a20adc0071901054e00388f2822b008408a4135800e04aa08ac007051d0086005802081d7000c496402181d602ac010878681d7008400180e5800e238205cc999081e266a010c00b0041027e001800711d1008601080ab0042027c072800f000e000c08088e8813f027c01080ab004e000c00388f303ca232204fc0210156012600181c6804302c407284110092188c190802116b60454662870b079202e2024c411016201240728b5b022a03ac06f8135029e064404f41359372041c21f818e81d726f40e18c0e8093104c02440b9838a03aa024c0b900920392075c2d900990126208862304ea11c401083e107b2041420580eb117e053c2d980c702ce13ec0248c2681d731145f38c1304e230fa05cc41302b6104405c80eb137e30fc5f28c411822059c0b440eb88160a840c040b98822039405c813504c209bc075826704a20b640fd8152826b102c09a864283f7148400380b71441063e0c78cc5030a07161508c6e831f31bc20c82a104c2013416c841117ce30f4083818f130d056e001895303ca234a08ac00312a502c600380b081ff000c4ca40eb800e286a072c82f0156032600380e48173001c50e409d85b60a4202ec2dd0141015e0718170808309340208057038a01742078ae315be0ca41e5830d147102062be82d70171017656c805780ae093406481c503f601740e28041049a000c04e892680af015c02082571959015e020824d038a017402b80c901022afc5858b0715ee2c241e585771922050c48b4081849a020407f809d15fe2ca413d8b2a8193103c0204081849a2b3404082991591015e0e28041049a032455f8b0b07962bdc2078b09029e160427d8057122d027604e80ea819301740e2804103fe09342078201019103f60a782d90e8503261448329050e16041d284b90a8e0a8c07e80c90dee09f413083ad07460454082815a84030a1c10383290aee0e9463b85470336113c13e822901920804579420795fe2cac17c80e683ff09340408acd0796103c14941fb83f603fe14483cb04fd01760e2805c81fb31b463880fc80bb09341438b2715da2bf402e80ff00c903f60058b17162203f457c41fb848e2b020e2c413008309341328ad900822b8c03b8ae10796325425b8207055a2b5205ccc85043101061328cb304ca2444132826915c2104456f804115b62ae40718453049a2b440a7814309e613dc27d856f0aea0844498842115ba08a416b870f044a1f6c109822304ee07fa020c265122209945708269049a2b640e28ae3079602e40208ad4838b09ac2088adf038a2b741e381fa838b08ec38781c483f708ec64a84b7044a07ec51c426b800a2b52132c2b104d609a41368265049a0a041268003123e249c48a80df079605c447d4281855e08ec1468003122a23ec0a688790a3e1cec155426b856209b415a84110502037c135807d04b10ad6158826904da09342088cad047609ac001891502ce01f40a780db0052011c1e3892084d309a466142b180062492022c0eb04fa31ac022407985ae01e2157c28910520f2c02042ad85ee0112134c00f04d10aae11282f5008903f608c80fc85471c2c579404185ee010214cc3cb0e150a4e3858ac88523098c632428f8006237a146c003124d0a260058b16850f0f2c1e78af48503000c48f427f8b0213ec0058b0f1626327457c427b81be039a136c003121d09ae001892284d32b64132c00312390966001891481cf0b640a7817f01cd095e11d844e849b2b5c001891a848f0014487424593a6000448740098012238a0ffc37103fe0aaa11eccb707d502e63c0878d05ea09f405c423982220e8a11bc47907b108d61618184846306540a3422d84e609ac06641a9835208b40cb819315ed08b665e8ae6822f16642b783b08033006408b4227851a2dda0c6c18d018908760018b92806f09bc0aa85290432333401b82ec8357106431e82a106a606aa10dc00312c5049e09383a482d7143c12e8273019900e60e6822302d600e40668ccd04b1085e596820f800624aa105cb41000624ea103c3cb0501073611c81cc8057059c015420580d606541c641ff85f603320fdc2f50f3101f60b3807c83eb0f341e78c2c83e7000c4be41b381b600aa07dc0fb036507764108af6835b10440284143829e04e607180c4821f0b740d64043875e09e4088801d02860f7201fc043007e043c0ee8138821f043c66941ed879e2eca094c1910252040a0f3c37106e60fea0f2c107087d037606e88f283c7002c4b241df800624e20eec2c90429037606e89fa83a3))) (q (q (ReplayFast.packedGroup 6 0x51c3a1851f05ae151c0304089816a2d3a039c0c90249017619b838b053e334a02dc0e50286085c02d80b301120174039824b008206441e4806b097214840ed81470822036a044c0b500422cda039c0ab00e501761e480b300b602ac02080b5022a02dc209805d04e2077a02eca4d16722cfc2088b3d01b60172039ca5303c22d4a02dc073029e01cc1528073025a09140b8892b11fa016c4704073828602cc0398089016b023c5b14089841601cc08d812f022901ce1058073168e02d462f8b3680e702cc08d820b078a039c0ca832d0536088c171822905ea101c039855909ca31c404481ef0205039e14d8abf146e088c07382e2823702cc08d808f017a2d8a08dc20b016602f407c811480b70cb41e281570236143428581290e76321c169805b0461039607281718002000c4f040e581ca24a2097c217025e05c400181a5125d05c652682db1661050e4968003165d01ce5278b4700e62d0a09cc29b056504564998003166903f619484cf0eee15f2068c32d102d02e601b80d0816704543be4045845a096a009c045004a004c05983cb017100ae194823b034e0aaa009c013005608ec022802502ce02cc1e583c70006268448681b3008d02ce04780130efe00ae02280b3005502e600189a281670f2c1e78003004a2582030c80504a500ae0158045011e000c01280f9134500ae0228003011e0114125806100820654015806a80c300944cf806112c10116009800d008a02cc1e78b7e816702cc0228bc101c605c453540b392960116009800d0166011404080b881bf041c3dc40b9829a092c09c8040808b02cc040808f074a1cec0228a6c816702cc0a680b90026023c06f82dd01fa0f3c18287730872068207ec08f05ba000407e87810f1a0bd43b983c703d103f60008143078e03f206fc0b30026023c06f8177079e05c4208813081bf08ec3c0878d05ea09f43b783c70822037c5e2414382e2038c5bc40b3830e092c52d80b3008103f64f68b7916f607a40a1870f01fa15720c3c41114d105961e783cb12c1004e008801303e6004c012808f0006034c0b3897f12a20ca4003816519c223a4145897881ff157438780e785b614e2009c24b011e004c0408186802703fc04780b9032e0f3c2088b7f16fa039c00981b4832f092c04781879042010207fcb71079e03fc5cc8193011e092c52f814d028e1484035804081ff092c20880ff008105de2088b7c8173023c125804102ee24f201ac035089d023e047857b166d023e1258041044e02e40c383cf047e066411d83af1362041c0cb808e83332ed42bb8c91041229920cbc14d14c9061e4a28025023301944ce40b98496010411380b90022087205cc191079e25140598c9b017100d601a819a81430b7405040d9823203620c1c263079e0e942cf84e304fa1f341f740a182a20282091c2db022f065409140d785ea045a032c39f01ae0192041c0070105053e0a789e282cb0464120407f80fe204a09cc577192a3244643823116822f0c09c894c828b0f1c5bd40ff96622e5c0598b7081f70f340f640db81f6053407f40d982ce147406d80d909fe14046388c8702ca12340a24125824a07641e48c5082af065c101414f800e2cba09dc14d046104961e681d881ff054459e40fb949a053c53440f78326317a01ac27d045200d206fc40b0305034e1e783cb17bd03261e783c70796300204fc263033102061e783cb170101f628f850d0326168a034c26f07c10096060802480370b7400d40358a8200d2031c2950f2100ce00189328057148464b4025804a00ac01980fe80c3037c64d85790b0213f406980f701b100ce01980030056255a019c0df006600ac010806100c60f3c04f81670276053c2088c4880c7290c0c88c9b013d018606f8033036213dc6438061006600ac01080410f6607fa030c03301be06c427d8220806720f4015c00b0066037c040802b00d2008402080630656117c03e817101f606c41e384f90e760b5417a80610aba0b8203ec157082201f453e4033810200ac0128033148a07145774033865603240c3814d000625640c88125028e0b5c28f80330431061e53c80b308222ad2064c00f17b202cc2088c308103002c010802b0192000c020832b01020f3c4a7412b86560202064c00f179630141e7800f03b900ae09580250042061c06f80c9029a00ac0d884f7190e051c0e3819108262c720e3c41317e506be1e786b0830f009401080031319042e06f86b081fb0bd4114811709e502c654e8011152d027e2098ab0804b002c010804100d20094058809f01fa00340c340fd813e061c053c011199d027e053800d0822104c00181af14e62f9c0a682dd013d029e007800301fa104405380b312f503f607e8bdb17a60f1c0858730816320f40058411004a02c40068bcd001a2a140128af906560f3c18681c68163003c57b8bcb15060cac1e781ca804b008401280b1001a002c61940b1804a002c05841ff8826312a012c00b001e05e40068024816302c461541fb801620ba0f2c00b0049071e001841112dd07160a683cf018906be4b280b3130d061e5f180b3082230ea069c4fb0972034a07ec3cf03220cac20880fd038a01ac0c381ae838b317c61240fd81fa317c64d841318b5029e20880a70656071c2ae870f05ea08a421b81c4838f2f9c0a782d9194a102c1cd8261046d) (ReplayFast.packedGroup 6 0x34e002817281a303440a28b7481a30f241e78bac819f000c04040cd80ba002205dc0bb0011030e09783fc802b002401381150822090c04b8075002a12a435f40bb800a2dca040c08101f62dd205ac9ed079e27d2057c16d16ed02b6013805d800a0172053c0030011027e0028008803714a4137801a804300740104099976e003c5ca402980b62cea004c00900520074010802512660024014801d004a0f3c4954029820602640048029004e0502041c0ff010502661e68009013e01cc005809902e9027e1e680090052009c066402983820f2406f4009927a0f3c4a18945014e027c49e83cd129a10444a48027128200a400440a7927e027c053809f04de106400440a7804e2502052c2d902ed019e16c8066813f24f41e48946813b0074012820e8137007401287a481330074001893b0212000c013899312e20924009407b80f60ca40924095803a2d440128c28812305d40128b58810f2e1456a8b8f173e2e945d18a61135a0544061406580ca250a03fc005173901f60028b8e80d30f0c5cd406788222f12032c00113e9017640a89f280a323fc4a6813b1221012e0008948809302bc4f9404390a22e3a01ac001128900be00089fa805700ac007883c8057086c0ad802b107a00bc0128101000625c407c8966805704d40ad80bd02b600bc41e80250006233c4b88967021600ac4b5402f803a03aa016c2a1023e0ffa014c2d9005d007e20581cf03ce0c0a00ec0290092007c067814b006e00b400e84110086012c00880d3000600d2025c037014d010e00f8037008500d64bf8205122d00b60f2801d082203340ad800b005a01945f1800f17a500b6005815b02ea04b400181fb0ef2246200ec01d005303a400f401d8052007401a8bd5179e002c0088be0803b00d4014801f019e0074088811d02fa05740dd81bd00a200b4412826100960f1c1ed840b0385012e6328bd7012a2b9a014c029009300d406e81790022079201ac037003d00a6025801f019e00740be815d037a01240dd814b02220f3c3b4800b079e00a40b38003005a098448b8919006a2492025c01f019e00740be815d019e06f40218049822209e41f04043800602d201dc63d083206ac1a9803b00b900e61e780fc806f010c05d401f8006012c00f8963129e00dc01c804912da0f2400388e7015603cc4b3404992d2240c013841112ce25bc1e782dd000e02944734039800e239c01c80bd12cd00e64b880f912d100de00181e3003f000c025801f006e25440a08957001a2564480841108262574087895e806f007c001804b007200dc0248067001a01f4034890880fb009c20980ab02a60f2400380d911ed01a64c684131322043c1854067879e1de447d83cf0ef2003448f8067021e0c1a024c0491316104c0484049879e08fc48e4037801601240348981006e03c2034c3cf0ef2002c48c406788262492024c00b130500e64688977001625cc01c8975004e104c0a14039920a0f3c48b8191102602341958086803f000c0258067007205040248957119a24044b080bd1226058400f8163022e0cb404682d70136193201cc0030096019c034807f00ca26841e480d9000e268c03e803911f101fe013810300ca01f64ce89930ef2249a034c7a1001601a203dc3cd00f901a6483898913060f340c9807d09ce034448c406792a223444bf8193120a0f344bb8917065a01fa02cc26f02aa01a410c848905d900c61d681d7015a07e4090402380f6019c018802280730a6c01c405584ee0b9c10c404b8016000c025894f119e240c4b2896905b6027c4b38139029d012e04e80030016012c02a89010826257c0b3895708220aa44ae405580b20152048c027132e266c138891c80b302ac208805901220b6404c83c9000e0462048c00711e9015602a88cb11aa0f3c20988db02ce0c1420888d880ab01540c1890880ab024416d8099079e08cc29084110826263c02a89908123235c0c1898a8097241c4a980f713060b6c02583c9130a001c04888ea81ef234c4838981079e098c0fb8982813b000c005809d12e2253c467890312ca0f344b482db0252259c2be80070642180c473409d800602744ab8961120223340918912813b002c001816b013a03dc032890c81ef009c07b82db00ca26841e4857d000e0c8430188f881ef267407b89968233009c05588f2813b000c081809d00ca237204ec11900ca243404e89928253098c094416b931201944a9412985b608f40944165879a0f3c557415981a607d45ea415783a601ba073c00101cd053e00388e6828725e44be8271122d02b607a80ad024104be24b846f01ea0f6a079c259025620f205dc279022200741f380bb07b9010e0798042825b2f8c5f0812b15d103ce13c8238817702ec079411b823620f2066c00b0339018e0fe81cd00c60332078c00701e104a619486f680a71f6c029819f099904260038108824b151c39d86f70eee0faa084c00311f100e6084803880270304009411b8182023a08ac29d0816008c023831b031608b4115816a820705944c983cd12a901a63b5823500d1039e0738a0b079a28ca073c3c9078a284206fc3cd1341032e1e6819301bd0326058800f1529030e0ac81c9043d014e0658052816f05442c840b592d2003c4b1401b8642006a04dc09b043100660618019018d01a603481d10ed502ce02d8b5680c3)) (q (ReplayFast.packedGroup 6 0x12413e8521008a151425b822f05ae0864209827700a2018c000801e801f002400780158346000a007c01d001200e406e801d002a003c0194015805a011c004400f802a05a2001c009001e005c10d8021003a003c3cb800f003a0104012808b0005008600780170012009c01081a9003a02cc01d8521028e05345388c5f1531000e012800f02f2013428f8003120a04ec4bf4017801e2dc400780171662006c0188ad2802f006c0078a5f15a605345b88191002d002600780090086002405c801900be012a004c00b0011012e004800b196500260078009031e0024032800f00b2017c0f2400980ca012c004800f00b206445cd8b8f14c20cac02e8057029a2cca032c00f00ca02e45c74065801e02e40c74059960202e402c404b80962ba202cc02d15a9012e0078059180a03245c7801d012a012c5a840598172016402f8b590032303454d8025029a00f461c4059803a2dca01ec03d0461012e01e813a8073011c020402d803a0102015c08f1711008e02f801880372e240078b82800b1044002400980122e1200bc03d028d00164a48017178a001400c8027003500165dc8949000a2e8c0238ade802f33545d180170032252400080ab0045005e66a8ba3002e2ee40068038802f2b7c5dc832b002e26cc01682d7026601d200bc01702622df40d78b3c802f005c5cb800f1771005e1f1802b19aa2e8c5c68bb916fa2b7c02e8019002e0162015cbb9005600e60078b9680572df4015801900722f22015c04b00462524055801a8013002401540618012028202fc00902550176004877880af0024030404f80120312026c00902f50126004806a808f00244104045801215ca018c0090ed100b6004857c803700145d14019975200b45d5801b172200640248b34803701a400d8a62805b2ea4023800f172100660048ba9008a26bc531806516ea2e1c56b808d0322204c141802d09ae139c018808505a2017c05182f500e200640374049808a26bc5ba8943049a002408380e301c206445c34047801a01a2022c009170e298c01b8b35128601a40068057175500f60048c8c807700242c0403189ce0b745d782d708222ecc03b8133135e205c0ca8b86805b002465d4023803e008c4f8401f805a280400f89f513ee00c413c8079043100c60168a01138e269401880e513de053406589ec806327bc4fb802d1402007c4fa807b13d900b620880a9003e27d40168048803f007c05c89f0805f00242bb40178476005a016c417005a27c4006802f13ee0b744e3402f801227e44f789f7005e27fc05089c6805f00244fb80930826280200dc2db02fe006a016c0a90012049c4fb4023801e27da00fc00913ee0bcc4e3401b80120e9200ac0d50013006c00a802300760f3400f802f013e00b40048bb301060952004c01b002a008c004801f005e027c0168031014e000407f80b480632ea400e802516c500be01d801502ca00bc18e402d97360074016401f8046007c00a8b91003a00c201dc023002a029c5ba4023803e00241e7802300062dc2011c009002a033c1e7800900062b3c004803b003e0f3c0d68001000a000c117855518ee0834114801b002a008c38780b480770f3c00a8255015e00740128b468063007c00a8159172200945a9402d8122008a00fc0a7003e00540168008805f009400e8a53079e027200fc01f04ee00540298073003e09dc029802f003a009402d809a805f005400f827700a60342016c00500472e6c1e78b72803f086400f80a7002a020200fc01f0036104420980a705ae08541148009079e0f8c00a8acf16fa2dfc057822f0aae00140008b73016a07a4006855d01ae2de200fc4110826029c00a8009049a2ea45d88baf170e00145cd800d1756298c5ba81b90e9a02da00dc0a701a2005600a801b004e008c20c801e8047008c00d801504ea00ea011c01b004e005400fc009000a00040b7401b802a00240738015003e09cc04f81730c06006c19b401f802a002420e80d280370a5c0a44019826e00f200ac021002a008c00c818504b6097c00f826106423294208801a8033008400a800900620a6c0234015804e008400480150c7a017200ac02f017e005400482610822009c0108321003200145ce8ca51745005600a825b005a0972017c4110172025a016c15f049d008e5bb83c9176d007e5b883c91729006e5be83c9178900560108015021a04fc00f8b2d16ee008c010826f027a296c00d8b7c803f04fc00f852908e21daa00fc3c900420024022802d172a019c00f804d053600ba016c021004e00b40664045804200245db802700fd00560108009002a011405680210012011e02383c9005d011e15d8008808b008437e80d9053600c600f83c90175008e010800916ee2dc4052809f009a00045b9829b13d9007e04f8ba0803301f40044015803202e401080450792026401380d9009e00542098411001200140434015804202e402283c90132036401384130816008c00f8031002a03b407a80c303aa055a022cb77001e2dc200cc1050042044c0f581f1037e06dc05c841100ea03bc02383210662037c27c80e90032031c022818901b60f245b740e98042039406c802881bf139c39d82d315b22e245328b771362064440b40d988320a841ea8180808f0084004825f08ee0dd42fd802705420172022c40b008e0efc08a831b0089) (q (ReplayFast.packedGroup 3 0x740028c1f011e001c62380bd145100160008003003a002400780050111003e0008003004e02f414240098006007402d81a3000b00bc6488001031a046c60b814d1549000e0008003003202f401a801e8007000456c802b171200c45bb40018006003c0008ad10026008a000c003000a00dc000800f0012000c0068a4d01ca00a459c824900a62cfc02a8061167900160078003002e0004009801500322b3c03d8ae3001e0024001800d002e2b6c51c841315c2018400240178006004c0078022802b003c001800901ca00a42ae82a700da00fa009c0150011000600480030346030400780030012006402080130336) (ReplayFast.packedGroup 2 0x10006001400e8009180e001c5824009800a000c00080091512002c0584009800a00740008009169e00443d740098012000441e8004801305340278004800f2a5c5aa8025029a00f461740058002000c00d8b9300221e8a001c00300021e8c001800103f5000e000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19689 : (runProg 6 (evenMask 217) (s19689,get4 s19689 0) p19689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h83 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s19689 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z6158,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1656 96),(R Z7106 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7684 u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5014⟩,⟨⟨Z628,Z6540,Z628,Z628⟩,⟨Z1990,(R (R Z7237 u74 74) u85 85),Z1990,Z1990⟩,Z3181,Z5258⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z6752 u68 68) u74 74) u85 85),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u75 Z2235 75),(R Z7444 u77 77),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3503,Z5562⟩,⟨⟨(R u96 Z1456 96),(R Z6848 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2466 48),(R (R Z7577 u83 83) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3774,Z5816⟩⟩,⟨⟨⟨Z262,(R (R Z6308 u77 77) u89 89),Z262,Z262⟩,⟨Z1796,Z7143,Z1796,Z1796⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7720 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5071⟩,⟨⟨(R Z723 u74 74),Z6608,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z2019,(R Z7263 u74 74),Z2019,Z2019⟩,(R u48 (R u32 Z3274 32) 48),Z5304⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6789 u68 68) u77 77),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2295,(R (R Z7470 u77 77) u105 105),Z2295,Z2295⟩,Z3561,Z5597⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6880 u68 68),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2485 112),(R Z7601 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860,Z5870⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6416 u83 83),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1866 u68 68),(R (R Z7194 u74 74) u77 77),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z3026 121),Z7792,(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z5133⟩,⟨⟨Z883,Z6700,Z883,Z883⟩,⟨(R u112 Z2061 112),(R Z7402 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3337,Z5393⟩,⟨⟨(R u96 Z1244 96),(R (R Z6809 u68 68) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2350 48),(R Z7500 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3661,Z5692⟩,⟨⟨(R u32 Z1573 32),Z7008,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7621 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3884,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z6482 u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1924,(R (R Z7218 u74 74) u83 83),Z1924,Z1924⟩,Z3107,Z5184⟩,⟨⟨Z999,(R Z6734 u68 68),Z999,Z999⟩,⟨Z2159,(R (R Z7421 u77 77) u83 83),Z2159,Z2159⟩,Z3437,Z5528⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R (R Z6828 u68 68) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2404 48),Z7538,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3708,Z5737⟩,⟨⟨(R u32 Z1633 32),(R Z7082 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7652 u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z4900,Z6088⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z6182 u74 74) u83 83),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7111 u85 85) u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2866 u54 54),(R Z7694 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z5058⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6558,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1997,(R (R (R Z7241 u74 74) u89 89) u105 105),Z1997,Z1997⟩,(R u118 Z3192 118),Z5262⟩,⟨⟨(R Z1119 u54 54),(R (R Z6756 u68 68) u74 74),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2254 48),(R Z7450 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3521,Z5568⟩,⟨⟨Z1476,(R Z6855 u68 68),Z1476,Z1476⟩,⟨(R u112 Z2473 112),(R (R (R Z7581 u83 83) u89 89) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3829,Z5832⟩⟩,⟨⟨⟨Z293,(R Z6328 u77 77),Z293,Z293⟩,⟨Z1818,(R Z7152 u105 105),Z1818,Z1818⟩,⟨Z2984,Z7740,Z2984,Z2984⟩,Z5089⟩,⟨⟨Z740,Z6628,Z740,Z740⟩,⟨Z2024,(R Z7268 u74 74),Z2024,Z2024⟩,(R u112 (R u96 Z3300 96) 112),Z5330⟩,⟨⟨(R u32 Z1203 32),(R (R Z6793 u68 68) u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2312,(R Z7478 u77 77),Z2312,Z2312⟩,Z3615,Z5633⟩,⟨⟨(R u32 Z1523 32),Z6898,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2645,(R (R Z7605 u83 83) u105 105),Z2645,Z2645⟩,Z3866,Z5879⟩⟩,⟨⟨⟨Z377,(R Z6436 u83 83),Z377,Z377⟩,⟨(R Z1870 u68 68),(R (R Z7200 u74 74) u77 77),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z3032,(R Z7800 u105 105),Z3032,Z3032⟩,Z5140⟩,⟨⟨Z920,(R Z6713 u68 68),Z920,Z920⟩,⟨(R u112 Z2071 112),(R Z7408 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3393,Z5414⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6815 u68 68) u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2361 48),(R Z7509 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3670,Z5702⟩,⟨⟨(R u32 Z1578 32),(R (R Z7041 u74 74) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2694 49),(R Z7631 u83 83),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4755,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),(R Z6492 u85 85),(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R Z1950 u54 54),(R (R Z7224 u74 74) u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3121,Z5192⟩,⟨⟨Z1015,(R Z6738 u68 68),Z1015,Z1015⟩,⟨(R Z2183 u105 105),(R (R Z7425 u77 77) u85 85),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3452,Z5534⟩,⟨⟨(R Z1385 u11 11),(R (R (R Z6832 u68 68) u89 89) u105 105),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2411 48),Z7545,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3758,Z5746⟩,⟨⟨(R u32 Z1642 32),Z7093,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2795,(R Z7658 u85 85),Z2795,Z2795⟩,Z4910,(R Z6110 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),(R (R Z6208 u74 74) u105 105),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1749,(R Z7117 u85 85),Z1749,Z1749⟩,⟨(R u121 (R u113 Z2924 113) 121),(R Z7701 u89 89),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z5063⟩,⟨⟨Z678,Z6572,Z678,Z678⟩,⟨Z2007,(R (R Z7246 u74 74) u89 89),Z2007,Z2007⟩,Z3228,Z5266⟩,⟨⟨(R u118 Z1140 118),(R (R (R Z6780 u68 68) u77 77) u83 83),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2261 48),(R Z7457 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3528,Z5576⟩,⟨⟨Z1483,(R Z6861 u68 68),Z1483,Z1483⟩,⟨(R u112 Z2477 112),(R Z7589 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3842,Z5849⟩⟩,⟨⟨⟨Z300,(R Z6348 u77 77),Z300,Z300⟩,⟨Z1834,Z7168,Z1834,Z1834⟩,⟨(R Z2998 u114 114),Z7756,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5104⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6648 u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2038 48),(R (R Z7276 u74 74) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3318,Z5338⟩,⟨⟨(R u32 Z1218 32),(R Z6797 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2335,(R Z7491 u83 83),Z2335,Z2335⟩,Z3619,Z5649⟩,⟨⟨(R u32 Z1533 32),(R (R Z6964 u83 83) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7610 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3874,(R (R Z5962 u68 68) u74 74)⟩⟩,⟨⟨⟨Z403,(R (R Z6452 u85 85) u89 89),Z403,Z403⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7206 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z3050 u115 115),Z7814,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5145⟩,⟨⟨Z941,(R Z6721 u68 68),Z941,Z941⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3399,Z5505⟩,⟨⟨Z1317,(R (R Z6819 u68 68) u85 85),Z1317,Z1317⟩,⟨(R u112 Z2375 112),Z7522,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3680,Z5707⟩,⟨⟨(R u32 Z1582 32),(R Z7052 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u118 Z2774 118),(R (R Z7639 u85 85) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4773,(R Z6022 u68 68)⟩⟩,⟨⟨⟨Z565,(R (R Z6508 u89 89) u105 105),Z565,Z565⟩,⟨Z1957,(R (R Z7228 u74 74) u85 85),Z1957,Z1957⟩,(R u121 Z3137 121),Z5217⟩,⟨⟨(R Z1037 u83 83),(R Z6742 u68 68),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7430 u77 77) u85 85),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3488,Z5539⟩,⟨⟨(R u32 Z1425 32),(R (R Z6838 u68 68) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2432 112),(R (R Z7568 u83 83) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3762,Z5750⟩,⟨⟨(R u96 Z1648 96),(R Z7097 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2807,(R Z7664 u85 85),Z2807,Z2807⟩,Z4930,(R Z6126 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6230 u74 74),Z160,Z160⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7127 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2958,(R Z7708 u89 89),Z2958,Z2958⟩,Z5067⟩,⟨⟨Z697,Z6592,Z697,Z697⟩,⟨Z2015,(R Z7253 u74 74),Z2015,Z2015⟩,Z3260,Z5287⟩,⟨⟨Z1161,(R (R Z6784 u68 68) u77 77),Z1161,Z1161⟩,⟨(R u112 Z2279 112),(R (R Z7461 u77 77) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3553,Z5580⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z6866 u68 68) u105 105),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2481 112),(R Z7596 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3852,Z5865⟩⟩,⟨⟨⟨Z310,(R (R Z6402 u83 83) u85 85),Z310,Z310⟩,⟨Z1846,(R (R (R Z7189 u74 74) u77 77) u83 83),Z1846,Z1846⟩,⟨Z3009,Z7775,Z3009,Z3009⟩,Z5120⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6668,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2045 48),(R (R Z7398 u77 77) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3328,Z5371⟩,⟨⟨(R u96 Z1235 96),(R Z6804 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2345 u77 77),(R Z7495 u83 83),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3639,Z5680⟩,⟨⟨(R u96 Z1556 96),(R Z6983 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2673,(R (R Z7615 u83 83) u105 105),Z2673,Z2673⟩,Z3878,(R (R Z5980 u68 68) u83 83)⟩⟩,⟨⟨⟨Z475,(R (R Z6466 u85 85) u105 105),Z475,Z475⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7213 u74 74),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z3101,(R Z7831 u105 105),Z3101,Z3101⟩,Z5160⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6728 u68 68),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2144,(R (R (R Z7416 u77 77) u83 83) u105 105),Z2144,Z2144⟩,Z3420,Z5522⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z6823 u68 68) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2385 112),Z7531,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3701,Z5730⟩,⟨⟨(R u32 Z1627 32),(R Z7073 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7646 u85 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z4854,(R Z6034 u74 74)⟩⟩,⟨⟨⟨Z591,(R Z6528 u89 89),Z591,Z591⟩,⟨(R u118 Z1969 118),(R (R Z7232 u74 74) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3158,Z5240⟩,⟨⟨Z1051,(R Z6747 u68 68),Z1051,Z1051⟩,⟨Z2223,(R (R Z7435 u77 77) u89 89),Z2223,Z2223⟩,Z3495,Z5547⟩,⟨⟨(R u96 Z1444 96),(R Z6844 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2457 48),(R (R Z7572 u83 83) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3767,Z5765⟩,⟨⟨(R u96 Z1652 96),(R Z7101 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2833,(R (R Z7670 u85 85) u105 105),Z2833,Z2833⟩,Z4986,Z6136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z6164,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1657 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2840,(R Z7686 u85 85),Z2840,Z2840⟩,Z5053⟩,⟨⟨Z634,(R Z6544 u105 105),Z634,Z634⟩,⟨Z1992,(R (R Z7238 u74 74) u89 89),Z1992,Z1992⟩,(R Z3182 u54 54),Z5259⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z2236 u105 105),(R Z7445 u77 77),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3514,Z5563⟩,⟨⟨(R u96 Z1457 96),(R (R Z6849 u68 68) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2468 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3794,Z5824⟩⟩,⟨⟨⟨Z263,(R Z6314 u77 77),Z263,Z263⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7144,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7729 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5072⟩,⟨⟨Z724,Z6616,Z724,Z724⟩,⟨Z2020,(R Z7264 u74 74),Z2020,Z2020⟩,(R u48 (R u32 Z3280 32) 48),Z5305⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6790 u68 68) u77 77),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2308,(R (R Z7471 u77 77) u105 105),Z2308,Z2308⟩,Z3564,Z5601⟩,⟨⟨(R u32 Z1520 32),(R Z6883 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2487 112),(R Z7602 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861,Z5871⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6420 u83 83),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1867 u68 68),(R (R (R Z7195 u74 74) u77 77) u105 105),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u121 Z3028 121),Z7793,(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z5137⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6704,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2064 112),(R Z7403 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3339,Z5394⟩,⟨⟨(R u96 Z1245 96),(R (R Z6810 u68 68) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2351 48),(R Z7502 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3665,Z5694⟩,⟨⟨(R u32 Z1574 32),Z7013,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2679 u115 115),(R Z7622 u83 83),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3886,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z6484 u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1931,(R (R Z7219 u74 74) u83 83),Z1931,Z1931⟩,Z3108,Z5185⟩,⟨⟨Z1005,(R (R Z6735 u68 68) u83 83),Z1005,Z1005⟩,⟨Z2162,(R (R Z7422 u77 77) u83 83),Z2162,Z2162⟩,Z3439,Z5529⟩,⟨⟨(R Z1359 u74 74),(R (R Z6829 u68 68) u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2405 48),(R Z7539 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3710,Z5743⟩,⟨⟨(R u32 Z1636 32),(R Z7084 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2787,(R (R Z7653 u85 85) u105 105),Z2787,Z2787⟩,Z4903,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6198 u74 74),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7114 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u118 Z2867 118),(R Z7696 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z5059⟩,⟨⟨Z671,Z6560,Z671,Z671⟩,⟨Z1999,(R (R Z7242 u74 74) u89 89),Z1999,Z1999⟩,Z3207,Z5263⟩,⟨⟨(R Z1121 u54 54),(R (R Z6761 u68 68) u74 74),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2255 48),(R Z7452 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3522,Z5569⟩,⟨⟨Z1478,(R (R Z6856 u68 68) u105 105),Z1478,Z1478⟩,⟨(R u112 Z2474 112),(R (R Z7584 u83 83) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3830,Z5833⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6338 u77 77),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1821,(R Z7154 u105 105),Z1821,Z1821⟩,⟨Z2985,(R Z7741 u105 105),Z2985,Z2985⟩,Z5091⟩,⟨⟨(R Z749 u11 11),(R Z6632 u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z2025,(R Z7269 u74 74),Z2025,Z2025⟩,(R u112 (R u96 Z3306 96) 112),Z5335⟩,⟨⟨(R u32 Z1209 32),(R (R Z6794 u68 68) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2313,(R Z7487 u77 77),Z2313,Z2313⟩,Z3616,Z5644⟩,⟨⟨(R u32 Z1530 32),(R (R Z6959 u83 83) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2646,(R Z7606 u83 83),Z2646,Z2646⟩,Z3868,Z5943⟩⟩,⟨⟨⟨Z378,(R Z6444 u83 83),Z378,Z378⟩,⟨Z1871,(R (R Z7201 u74 74) u77 77),Z1871,Z1871⟩,⟨Z3035,(R Z7801 u105 105),Z3035,Z3035⟩,Z5141⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6714 u68 68) u74 74),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2073 112),(R Z7409 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3394,Z5417⟩,⟨⟨Z1307,(R (R Z6816 u68 68) u83 83),Z1307,Z1307⟩,⟨(R u48 Z2362 48),(R Z7510 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3672,Z5703⟩,⟨⟨(R u32 Z1579 32),(R (R Z7046 u74 74) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2698 49),(R (R Z7633 u85 85) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z4757,(R Z6014 u68 68)⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),(R Z6496 u89 89),(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u118 Z1953 118),(R (R Z7225 u74 74) u83 83),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z3130 u57 57),Z5197⟩,⟨⟨Z1028,(R Z6739 u68 68),Z1028,Z1028⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7426 u77 77) u85 85),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3455,Z5535⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z6833 u68 68) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2428 112),(R Z7550 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3759,Z5747⟩,⟨⟨(R u96 Z1643 96),Z7094,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2796,(R Z7659 u85 85),Z2796,Z2796⟩,Z4916,(R Z6112 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),(R Z6212 u74 74),(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7119 u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7702 u89 89),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z5064⟩,⟨⟨Z679,Z6580,Z679,Z679⟩,⟨Z2009,(R (R Z7247 u74 74) u89 89),Z2009,Z2009⟩,Z3234,Z5267⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z6781 u68 68) u77 77) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2269 112),(R Z7458 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3531,Z5577⟩,⟨⟨Z1484,(R Z6862 u68 68),Z1484,Z1484⟩,⟨(R u112 Z2478 112),(R (R Z7590 u83 83) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3847,Z5852⟩⟩,⟨⟨⟨(R u3 Z305 3),Z6372,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1843,Z7169,Z1843,Z1843⟩,⟨Z2999,(R Z7769 u105 105),Z2999,Z2999⟩,Z5110⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6650 u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2039 48),(R (R Z7277 u74 74) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3322,Z5339⟩,⟨⟨(R u32 Z1221 32),(R Z6798 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2342 u105 105),(R Z7492 u83 83),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3620,Z5652⟩,⟨⟨(R u32 Z1534 32),(R Z6968 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7611 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3875,(R (R Z5964 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6456 u85 85),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7207 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3054,Z7816,Z3054,Z3054⟩,Z5146⟩,⟨⟨(R u3 Z942 3),(R Z6722 u68 68),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7413 u77 77) u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3412,Z5510⟩,⟨⟨Z1324,(R (R Z6820 u68 68) u85 85),Z1324,Z1324⟩,⟨(R u112 Z2376 112),Z7523,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3684,Z5712⟩,⟨⟨(R u96 Z1603 96),(R Z7068 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u118 Z2775 118),(R Z7643 u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4779,(R Z6024 u68 68)⟩⟩,⟨⟨⟨(R Z586 u11 11),(R Z6512 u89 89),(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u118 Z1958 118),(R (R Z7229 u74 74) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u121 Z3143 121),Z5224⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z6744 u68 68),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R Z2188 u74 74),(R (R Z7431 u77 77) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3489,Z5540⟩,⟨⟨(R u32 Z1426 32),(R Z6839 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2433 112),(R (R Z7569 u83 83) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3763,Z5751⟩,⟨⟨(R u96 Z1649 96),(R Z7098 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2821,(R Z7665 u85 85),Z2821,Z2821⟩,Z4932,(R Z6128 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6232 u74 74),Z161,Z161⟩,⟨Z1765,Z7128,Z1765,Z1765⟩,⟨Z2959,(R Z7710 u89 89),Z2959,Z2959⟩,Z5068⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6600,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z2016,(R Z7257 u74 74),Z2016,Z2016⟩,Z3261,Z5293⟩,⟨⟨Z1164,(R (R Z6785 u68 68) u77 77),Z1164,Z1164⟩,⟨(R u112 Z2285 112),(R Z7465 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3557,Z5581⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z6867 u68 68) u105 105),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2482 112),(R Z7597 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3854,Z5866⟩⟩,⟨⟨⟨Z346,(R (R Z6403 u83 83) u85 85),Z346,Z346⟩,⟨Z1847,(R (R (R Z7190 u74 74) u77 77) u85 85),Z1847,Z1847⟩,⟨Z3018,(R Z7779 u105 105),Z3018,Z3018⟩,Z5122⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6672,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2048 48),(R (R Z7399 u77 77) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3331,Z5372⟩,⟨⟨(R u96 Z1236 96),(R Z6805 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7497 u83 83),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3641,Z5681⟩,⟨⟨(R u96 Z1557 96),Z7001,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2674,(R (R Z7616 u83 83) u105 105),Z2674,Z2674⟩,Z3879,(R (R Z5984 u68 68) u85 85)⟩⟩,⟨⟨⟨Z478,(R (R Z6468 u85 85) u105 105),Z478,Z478⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z7215 u74 74) u83 83) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z3103,Z7849,Z3103,Z3103⟩,Z5167⟩,⟨⟨Z989,(R Z6729 u68 68),Z989,Z989⟩,⟨Z2145,(R (R Z7417 u77 77) u83 83),Z2145,Z2145⟩,Z3433,Z5524⟩,⟨⟨(R Z1355 u89 89),(R (R Z6825 u68 68) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2389 112),(R Z7532 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3703,Z5731⟩,⟨⟨(R u32 Z1628 32),(R Z7078 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7648 u85 85),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z4858,(R Z6044 u77 77)⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),(R Z6530 u89 89),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1972,(R (R Z7234 u74 74) u85 85),Z1972,Z1972⟩,Z3164,Z5242⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R (R Z6749 u68 68) u74 74) u77 77),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u75 Z2224 75),(R (R Z7436 u77 77) u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3496,Z5548⟩,⟨⟨(R u96 Z1446 96),(R Z6845 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2458 48),(R (R Z7574 u83 83) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3769,Z5767⟩,⟨⟨(R u96 Z1653 96),(R Z7103 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7671 u85 85) u105 105),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5001,Z6140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z6168,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1658 96),(R Z7109 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2864 u54 54),(R Z7688 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z5056⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6548,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1993,(R (R Z7239 u74 74) u89 89),Z1993,Z1993⟩,(R Z3184 u54 54),Z5260⟩,⟨⟨Z1095,(R (R Z6754 u68 68) u74 74),Z1095,Z1095⟩,⟨(R u48 Z2248 48),(R (R Z7446 u77 77) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3515,Z5564⟩,⟨⟨(R u96 Z1458 96),(R Z6852 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2471 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3823,Z5830⟩⟩,⟨⟨⟨Z267,(R Z6320 u77 77),Z267,Z267⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7150,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u121 Z2978 121),Z7737,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z5077⟩,⟨⟨Z738,Z6620,Z738,Z738⟩,⟨Z2021,(R (R Z7265 u74 74) u105 105),Z2021,Z2021⟩,(R u48 (R u32 Z3283 32) 48),Z5306⟩,⟨⟨(R Z1198 u85 85),(R (R Z6791 u68 68) u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2310,(R (R Z7472 u77 77) u105 105),Z2310,Z2310⟩,Z3579,Z5603⟩,⟨⟨(R u32 Z1521 32),(R Z6888 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7603 u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3863,Z5872⟩⟩,⟨⟨⟨Z354,(R (R Z6422 u83 83) u105 105),Z354,Z354⟩,⟨(R Z1868 u68 68),(R (R Z7196 u74 74) u77 77),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u121 Z3029 121),Z7794,(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z5138⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6710,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2065 112),(R (R Z7404 u77 77) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3341,Z5410⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z6811 u68 68) u83 83) u105 105),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2352 48),(R Z7503 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3666,Z5697⟩,⟨⟨(R u32 Z1575 32),(R (R Z7038 u74 74) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2692 49),(R Z7627 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z4744,(R (R Z6002 u68 68) u105 105)⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),(R Z6488 u85 85),(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨Z1946,(R (R (R Z7220 u74 74) u83 83) u105 105),Z1946,Z1946⟩,Z3109,Z5186⟩,⟨⟨Z1008,(R (R Z6736 u68 68) u85 85),Z1008,Z1008⟩,⟨Z2176,(R (R (R Z7423 u77 77) u85 85) u89 89),Z2176,Z2176⟩,Z3445,Z5530⟩,⟨⟨Z1360,(R (R Z6830 u68 68) u89 89),Z1360,Z1360⟩,⟨(R u48 Z2407 48),Z7543,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3715,Z5744⟩,⟨⟨(R u32 Z1638 32),(R Z7088 u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2789,(R Z7656 u85 85),Z2789,Z2789⟩,Z4904,Z6098⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),(R Z6202 u74 74),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7115 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2891,(R Z7697 u89 89),Z2891,Z2891⟩,Z5060⟩,⟨⟨Z676,Z6564,Z676,Z676⟩,⟨Z2002,(R (R Z7244 u74 74) u89 89),Z2002,Z2002⟩,Z3211,Z5264⟩,⟨⟨(R u118 Z1134 118),(R (R Z6763 u68 68) u74 74),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2259 48),(R Z7453 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3524,Z5571⟩,⟨⟨Z1480,(R Z6857 u68 68),Z1480,Z1480⟩,⟨(R u112 Z2475 112),(R (R Z7585 u83 83) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3831,Z5836⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6340 u77 77),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1822,(R Z7155 u105 105),Z1822,Z1822⟩,⟨Z2988,Z7747,Z2988,Z2988⟩,Z5097⟩,⟨⟨(R Z774 u77 77),(R Z6640 u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2027,(R Z7270 u74 74),Z2027,Z2027⟩,(R u112 (R u96 Z3309 96) 112),Z5336⟩,⟨⟨(R u32 Z1212 32),(R (R Z6795 u68 68) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2314,(R (R Z7489 u83 83) u85 85),Z2314,Z2314⟩,Z3617,Z5645⟩,⟨⟨(R u32 Z1531 32),(R Z6962 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2647,(R Z7608 u83 83),Z2647,Z2647⟩,Z3869,Z5951⟩⟩,⟨⟨⟨Z379,(R Z6448 u83 83),Z379,Z379⟩,⟨Z1879,(R (R Z7202 u74 74) u83 83),Z1879,Z1879⟩,⟨(R u121 Z3037 121),(R Z7802 u105 105),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z5143⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6719 u68 68) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2074 112),(R Z7410 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3395,Z5436⟩,⟨⟨Z1315,(R (R Z6817 u68 68) u83 83),Z1315,Z1315⟩,⟨(R u48 Z2363 48),(R Z7511 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3675,Z5704⟩,⟨⟨(R u32 Z1580 32),(R Z7049 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 Z2699 49),(R (R Z7634 u85 85) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z4761,(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),(R Z6498 u89 89),(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨Z1955,(R (R Z7226 u74 74) u83 83),Z1955,Z1955⟩,(R Z3131 u57 57),Z5203⟩,⟨⟨Z1030,(R Z6740 u68 68),Z1030,Z1030⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R (R Z7427 u77 77) u85 85) u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3456,Z5537⟩,⟨⟨(R u32 Z1419 32),(R (R Z6835 u68 68) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2429 112),(R Z7551 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3760,Z5748⟩,⟨⟨(R u96 Z1646 96),(R (R Z7095 u83 83) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2797,(R (R Z7660 u85 85) u105 105),Z2797,Z2797⟩,Z4924,(R Z6120 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6224 u74 74),Z158,Z158⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7120 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u121 (R (R Z2942 u89 89) u105 105) 121),(R Z7704 u89 89),(R u121 (R (R Z2942 u89 89) u105 105) 121),(R u121 (R (R Z2942 u89 89) u105 105) 121)⟩,Z5065⟩,⟨⟨Z680,Z6588,Z680,Z680⟩,⟨Z2010,(R Z7248 u74 74),Z2010,Z2010⟩,Z3235,Z5272⟩,⟨⟨Z1148,(R (R (R Z6782 u68 68) u77 77) u89 89),Z1148,Z1148⟩,⟨(R u112 Z2273 112),(R Z7459 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3533,Z5578⟩,⟨⟨Z1485,(R (R Z6863 u68 68) u105 105),Z1485,Z1485⟩,⟨(R u112 Z2479 112),(R Z7593 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3848,Z5859⟩⟩,⟨⟨⟨Z308,Z6388,Z308,Z308⟩,⟨Z1844,Z7171,Z1844,Z1844⟩,⟨Z3005,Z7773,Z3005,Z3005⟩,Z5114⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6652 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2041 48),(R Z7280 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3324,Z5362⟩,⟨⟨(R u96 Z1229 96),(R (R Z6799 u68 68) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7493 u83 83),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3632,Z5658⟩,⟨⟨(R u32 Z1535 32),(R Z6970 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2671,(R (R Z7612 u83 83) u105 105),Z2671,Z2671⟩,Z3876,(R (R Z5970 u68 68) u77 77)⟩⟩,⟨⟨⟨Z471,(R Z6460 u85 85),Z471,Z471⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7211 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z3075,(R Z7827 u105 105),Z3075,Z3075⟩,Z5147⟩,⟨⟨(R u3 Z944 3),(R Z6723 u68 68),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7414 u77 77) u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3417,Z5513⟩,⟨⟨Z1327,(R (R Z6821 u68 68) u85 85),Z1327,Z1327⟩,⟨(R u112 Z2377 112),(R Z7524 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3697,Z5720⟩,⟨⟨(R u96 Z1606 96),(R (R Z7069 u77 77) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u118 Z2776 118),(R Z7644 u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4792,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R Z588 u11 11),(R Z6520 u89 89),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u118 Z1960 118),(R (R Z7230 u74 74) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u121 Z3150 121),Z5230⟩,⟨⟨(R Z1041 u68 68),(R Z6745 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2189,(R (R Z7433 u77 77) u85 85),Z2189,Z2189⟩,Z3491,Z5541⟩,⟨⟨(R u32 Z1430 32),(R Z6840 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2435 112),(R (R Z7570 u83 83) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3764,Z5752⟩,⟨⟨(R u96 Z1650 96),(R Z7099 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2822,(R Z7666 u85 85),Z2822,Z2822⟩,Z4945,Z6130⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z6298 u77 77) u83 83),Z247,Z247⟩,⟨(R u3 Z1774 3),Z7141,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2962,(R Z7711 u89 89),Z2962,Z2962⟩,Z5069⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6604 u105 105),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z2017,(R (R Z7258 u74 74) u105 105),Z2017,Z2017⟩,Z3262,Z5298⟩,⟨⟨Z1167,(R (R (R Z6786 u68 68) u77 77) u105 105),Z1167,Z1167⟩,⟨(R u112 Z2286 112),(R Z7466 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3559,Z5585⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R Z6868 u68 68) u105 105),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2483 112),(R (R Z7598 u83 83) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3855,Z5867⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6404 u83 83) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1856,(R (R (R Z7191 u74 74) u77 77) u89 89),Z1856,Z1856⟩,⟨(R (R Z3020 u51 51) u57 57),Z7784,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5126⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6692,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2050 48),(R (R Z7400 u77 77) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3333,Z5374⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z6806 u68 68) u83 83) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7498 u83 83),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3654,Z5683⟩,⟨⟨(R u96 Z1558 96),Z7003,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7617 u83 83) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3880,(R (R Z5986 u68 68) u89 89)⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R Z6472 u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z7216 u74 74) u83 83) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3104,Z5173⟩,⟨⟨Z992,(R Z6730 u68 68),Z992,Z992⟩,⟨Z2146,(R (R Z7419 u77 77) u83 83),Z2146,Z2146⟩,Z3434,Z5525⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6826 u68 68) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2402 48),Z7533,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3704,Z5733⟩,⟨⟨(R u32 Z1629 32),(R Z7079 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7649 u85 85),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z4861,(R Z6054 u85 85)⟩⟩,⟨⟨⟨Z621,(R Z6532 u89 89),Z621,Z621⟩,⟨Z1977,(R (R Z7235 u74 74) u85 85),Z1977,Z1977⟩,(R Z3179 u54 54),Z5247⟩,⟨⟨(R Z1064 u17 17),(R (R Z6750 u68 68) u74 74),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2232,(R (R (R Z7437 u77 77) u89 89) u105 105),Z2232,Z2232⟩,Z3500,Z5550⟩,⟨⟨(R u96 Z1450 96),(R Z6846 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2461 48),(R (R Z7575 u83 83) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3771,Z5785⟩,⟨⟨(R u96 Z1654 96),(R Z7104 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7672 u85 85) u105 105),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5005,(R Z6142 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6178 u74 74),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1712,(R Z7110 u85 85),Z1712,Z1712⟩,⟨Z2865,(R (R Z7690 u89 89) u105 105),Z2865,Z2865⟩,Z5057⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6556,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1996,(R (R Z7240 u74 74) u89 89),Z1996,Z1996⟩,(R u118 Z3189 118),Z5261⟩,⟨⟨Z1101,(R (R Z6755 u68 68) u74 74),Z1101,Z1101⟩,⟨(R u48 Z2249 48),(R Z7447 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3519,Z5565⟩,⟨⟨Z1466,(R Z6853 u68 68),Z1466,Z1466⟩,⟨(R u112 Z2472 112),(R (R Z7580 u83 83) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3827,Z5831⟩⟩,⟨⟨⟨Z289,(R (R Z6324 u77 77) u105 105),Z289,Z289⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7151,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u121 Z2982 121),Z7739,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z5083⟩,⟨⟨Z739,Z6624,Z739,Z739⟩,⟨Z2022,(R Z7266 u74 74),Z2022,Z2022⟩,(R u48 (R u32 Z3284 32) 48),Z5309⟩,⟨⟨(R Z1199 u83 83),(R (R Z6792 u68 68) u77 77),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2311,(R (R Z7473 u77 77) u105 105),Z2311,Z2311⟩,Z3613,Z5628⟩,⟨⟨(R u32 Z1522 32),(R Z6889 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2628,(R Z7604 u83 83),Z2628,Z2628⟩,Z3864,(R Z5875 u68 68)⟩⟩,⟨⟨⟨Z366,(R Z6428 u83 83),Z366,Z366⟩,⟨(R Z1869 u68 68),(R (R Z7199 u74 74) u77 77),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z3031,(R Z7797 u105 105),Z3031,Z3031⟩,Z5139⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6712,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2067 112),(R Z7407 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3392,Z5411⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6814 u68 68) u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2360 48),(R (R Z7505 u85 85) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3668,Z5698⟩,⟨⟨(R u32 Z1576 32),(R (R Z7040 u74 74) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u49 Z2693 49),(R Z7629 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4751,(R (R Z6004 u68 68) u105 105)⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),(R Z6490 u85 85),(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨(R Z1948 u54 54),(R (R Z7223 u74 74) u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3115,Z5189⟩,⟨⟨Z1014,(R (R Z6737 u68 68) u89 89),Z1014,Z1014⟩,⟨Z2179,(R (R Z7424 u77 77) u85 85),Z2179,Z2179⟩,Z3447,Z5531⟩,⟨⟨Z1375,(R (R Z6831 u68 68) u89 89),Z1375,Z1375⟩,⟨(R u48 Z2410 48),Z7544,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3756,Z5745⟩,⟨⟨(R u32 Z1640 32),Z7092,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2791,(R Z7657 u85 85),Z2791,Z2791⟩,Z4908,(R Z6102 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),(R Z6204 u74 74),(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7116 u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7699 u89 89),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z5062⟩,⟨⟨Z677,Z6568,Z677,Z677⟩,⟨Z2004,(R (R Z7245 u74 74) u89 89),Z2004,Z2004⟩,Z3222,Z5265⟩,⟨⟨(R u118 Z1139 118),(R (R Z6779 u68 68) u77 77),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2260 48),(R Z7455 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3525,Z5574⟩,⟨⟨Z1482,(R Z6860 u68 68),Z1482,Z1482⟩,⟨(R u112 Z2476 112),(R Z7588 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3832,Z5837⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6344 u77 77),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1828,Z7167,Z1828,Z1828⟩,⟨Z2991,(R Z7753 u105 105),Z2991,Z2991⟩,Z5100⟩,⟨⟨Z777,(R Z6644 u105 105),Z777,Z777⟩,⟨Z2028,(R Z7271 u74 74),Z2028,Z2028⟩,(R u112 (R u96 Z3310 96) 112),Z5337⟩,⟨⟨(R u32 Z1215 32),(R Z6796 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2315,(R (R Z7490 u83 83) u89 89),Z2315,Z2315⟩,Z3618,Z5646⟩,⟨⟨(R u32 Z1532 32),(R Z6963 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2648,(R Z7609 u83 83),Z2648,Z2648⟩,Z3873,(R Z5956 u68 68)⟩⟩,⟨⟨⟨(R Z400 u68 68),(R (R Z6450 u85 85) u89 89),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7203 u74 74) u85 85),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u121 Z3041 121),Z7813,(R u121 Z3041 121),(R u121 Z3041 121)⟩,Z5144⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6720 u68 68) u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7411 u77 77) u83 83) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3397,Z5459⟩,⟨⟨Z1316,(R (R (R Z6818 u68 68) u85 85) u89 89),Z1316,Z1316⟩,⟨(R u48 Z2364 48),(R (R Z7515 u89 89) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3677,Z5706⟩,⟨⟨(R u32 Z1581 32),(R Z7050 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2700 49),(R (R Z7635 u85 85) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4763,(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),(R Z6504 u89 89),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u118 Z1956 118),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u121 Z3132 121),Z5211⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R Z6741 u68 68) u105 105),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7428 u77 77) u85 85),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3465,Z5538⟩,⟨⟨(R u32 Z1420 32),(R (R Z6836 u68 68) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3761,Z5749⟩,⟨⟨(R u96 Z1647 96),(R (R Z7096 u83 83) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2802,(R Z7663 u85 85),Z2802,Z2802⟩,Z4926,(R Z6124 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6228 u74 74),Z159,Z159⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7124 u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2946,(R (R Z7705 u89 89) u105 105),Z2946,Z2946⟩,Z5066⟩,⟨⟨Z695,Z6590,Z695,Z695⟩,⟨Z2014,(R (R Z7250 u74 74) u105 105),Z2014,Z2014⟩,Z3252,Z5280⟩,⟨⟨Z1160,(R (R Z6783 u68 68) u77 77),Z1160,Z1160⟩,⟨(R u112 Z2274 112),(R Z7460 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3534,Z5579⟩,⟨⟨Z1486,(R (R Z6865 u68 68) u105 105),Z1486,Z1486⟩,⟨(R u112 Z2480 112),(R Z7594 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3849,Z5864⟩⟩,⟨⟨⟨Z309,Z6390,Z309,Z309⟩,⟨Z1845,(R (R Z7188 u74 74) u77 77),Z1845,Z1845⟩,⟨Z3006,Z7774,Z3006,Z3006⟩,Z5116⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6660,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2044 48),(R Z7291 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3326,Z5368⟩,⟨⟨(R u96 Z1232 96),(R Z6802 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7494 u83 83) u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3637,Z5671⟩,⟨⟨(R u96 Z1547 96),(R Z6973 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2672,(R (R Z7614 u83 83) u105 105),Z2672,Z2672⟩,Z3877,(R (R Z5972 u68 68) u77 77)⟩⟩,⟨⟨⟨Z472,(R Z6464 u85 85),Z472,Z472⟩,⟨Z1899,(R Z7212 u74 74),Z1899,Z1899⟩,⟨Z3078,(R Z7829 u105 105),Z3078,Z3078⟩,Z5152⟩,⟨⟨(R u3 Z953 3),(R (R Z6724 u68 68) u105 105),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2136,(R (R Z7415 u77 77) u83 83),Z2136,Z2136⟩,Z3418,Z5521⟩,⟨⟨Z1330,(R (R (R Z6822 u68 68) u85 85) u105 105),Z1330,Z1330⟩,⟨(R u112 Z2378 112),Z7527,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3699,Z5727⟩,⟨⟨(R u96 Z1607 96),(R (R Z7070 u77 77) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u118 Z2780 118),(R (R Z7645 u85 85) u105 105),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4831,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R Z6524 u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u118 Z1967 118),(R (R (R Z7231 u74 74) u85 85) u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z3155 u117 117),Z5236⟩,⟨⟨Z1044,(R Z6746 u68 68),Z1044,Z1044⟩,⟨Z2203,(R (R Z7434 u77 77) u89 89),Z2203,Z2203⟩,Z3493,Z5543⟩,⟨⟨(R u32 Z1432 32),(R (R Z6841 u68 68) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7571 u83 83) u85 85) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3765,Z5764⟩,⟨⟨(R u96 Z1651 96),(R (R Z7100 u83 83) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2823,(R (R Z7669 u85 85) u105 105),Z2823,Z2823⟩,Z4953,Z6132⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z6304 u77 77) u85 85),Z261,Z261⟩,⟨(R u3 Z1783 3),Z7142,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2965,(R (R Z7712 u89 89) u105 105),Z2965,Z2965⟩,Z5070⟩,⟨⟨(R Z721 u77 77),Z6606,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z2018,(R Z7262 u74 74),Z2018,Z2018⟩,Z3264,Z5303⟩,⟨⟨Z1184,(R (R Z6787 u68 68) u77 77),Z1184,Z1184⟩,⟨(R u112 Z2287 112),(R Z7467 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3560,Z5586⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6873 u68 68),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2484 112),(R Z7599 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859,Z5868⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6412 u83 83),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1865,(R (R Z7193 u74 74) u77 77),Z1865,Z1865⟩,⟨(R (R Z3023 u51 51) u57 57),Z7791,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5127⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6696,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2058 112),(R Z7401 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3335,Z5375⟩,⟨⟨(R u96 Z1242 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2349 48),(R Z7499 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3658,Z5689⟩,⟨⟨(R u96 Z1560 96),Z7005,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7620 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3881,(R Z5992 u68 68)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z6480 u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7217 u74 74) u83 83),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3105,Z5183⟩,⟨⟨Z993,(R (R Z6733 u68 68) u77 77),Z993,Z993⟩,⟨Z2156,(R (R Z7420 u77 77) u83 83),Z2156,Z2156⟩,Z3436,Z5526⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z6827 u68 68) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2403 48),Z7536,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3706,Z5736⟩,⟨⟨(R u32 Z1632 32),(R Z7081 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7651 u85 85),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4863,(R Z6074 u105 105)⟩⟩,⟨⟨⟨Z622,Z6536,Z622,Z622⟩,⟨Z1989,(R (R Z7236 u74 74) u85 85),Z1989,Z1989⟩,(R Z3180 u54 54),Z5253⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z6751 u68 68) u74 74) u83 83),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u75 Z2233 75),(R (R Z7443 u77 77) u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3501,Z5559⟩,⟨⟨(R u96 Z1452 96),(R Z6847 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2462 48),(R (R Z7576 u83 83) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3773,Z5788⟩,⟨⟨(R u96 Z1655 96),(R Z7105 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7682 u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5007,Z6156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19689 ok19689)
