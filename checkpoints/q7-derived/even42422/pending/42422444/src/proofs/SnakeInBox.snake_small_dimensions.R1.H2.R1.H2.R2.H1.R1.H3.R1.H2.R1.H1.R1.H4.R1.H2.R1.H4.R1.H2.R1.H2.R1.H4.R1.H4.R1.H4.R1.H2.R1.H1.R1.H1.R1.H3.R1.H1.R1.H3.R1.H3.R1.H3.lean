import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s15697 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 1044950569250865166) (lf 122889) (lf 122889)) (lf 5167996997) (lf 114852675792889672658288700) (lf 141298384551948)) (node (node (lf 1351717) (lf 137447141359638) (lf 1351717) (lf 1351717)) (lf 65426781003799) (lf 3244363) (lf 1157559256599134258)) (node (lf 133602945179827) (lf 9445732885817342951584) (lf 7527046288075924013086) (lf 1107966880112607240)) (node (lf 12685107357) (lf 16443662547) (lf 9371864826031473524794) (lf 891794094777597966))) (node (node (node (lf 42334217707533) (lf 882786895388655636) (lf 42334217707533) (lf 42334217707533)) (lf 131405666967751) (lf 1056889) (lf 141300398063630)) (node (node (lf 1384489) (lf 945846087204503578) (lf 1384489) (lf 1384489)) (lf 14564384969) (lf 3260771) (lf 1157562556476244038)) (node (lf 134702322573477) (lf 1621361844068098120) (lf 9150666016837537234984) (lf 4966268936)) (node (lf 2105535) (lf 1675407238955171892) (lf 9371900864724097204300) (lf 127550328324110))) (node (node (node (lf 116558702772373) (lf 108856348983318) (lf 116558702772373) (lf 116558702772373)) (lf 185823505580115) (lf 3293453) (lf 141301337702422)) (node (node (lf 12550791341) (lf 1126008766681628698) (lf 12550791341) (lf 12550791341)) (lf 122060556427474) (lf 3252619) (lf 1157560360137310318)) (node (lf 105015642841255) (lf 876619) (lf 9372026947921477763116) (lf 1098986069003108360)) (node (lf 125907840344261) (lf 1684415537923153974) (lf 9150666037728258162766) (lf 945846087204503566))) (node (node (node (lf 1286173) (lf 945863679390810134) (lf 1286173) (lf 1286173)) (lf 121510330785941) (lf 3277107) (lf 1157562554194542628)) (node (node (lf 131404458746023) (lf 9224317882944665042980) (lf 131404458746023) (lf 131404458746023)) (lf 14967070927) (lf 9298113855443775946768) (lf 97859890429960)) (node (lf 16711622825) (lf 69826572574767) (lf 9298140896832749518900) (lf 1476509708)) (node (lf 57729259986953) (lf 9445854496202495295672) (lf 141303619682337) (lf 1098986069003108366)))) (node (node (node (node (lf 188431) (lf 1126015363751493646) (lf 188431) (lf 188431)) (lf 120960239378628) (lf 1153060609204125884) (lf 115459526115340)) (node (node (lf 99517413531813) (lf 1108000964973576214) (lf 99517413531813) (lf 99517413531813)) (lf 122609976631495) (lf 3227987) (lf 1157540566109143108)) (node (lf 133053390684339) (lf 16443580645) (lf 8043699237328807100446) (lf 97859890495496)) (node (lf 16980091061) (lf 16577880243) (lf 9371864833728054919240) (lf 1071938082556772366))) (node (node (node (lf 5301739535) (lf 1071938082556821524) (lf 5301739535) (lf 5301739535)) (lf 130856783577295) (lf 2105585) (lf 141303216979982)) (node (node (lf 89464347826477860678565896) (lf 1107975676205760538) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14564368537) (lf 3211625) (lf 141303619682378)) (node (lf 134702859460773) (lf 132506789388489) (lf 7822230229749414133804) (lf 135247849275400)) (node (lf 1515697) (lf 9298276040563618513108) (lf 9298140910026889052236) (lf 137447140933646))) (node (node (node (lf 13745439023113) (lf 130849265893398) (lf 13745439023113) (lf 13745439023113)) (lf 133055269994707) (lf 3326229) (lf 17247584282)) (node (node (lf 12483674284) (lf 1126027458379579418) (lf 12483674284) (lf 12483674284)) (lf 137453853434066) (lf 3473785) (lf 939622408)) (node (lf 1107989974287311026) (lf 8389533803) (lf 8043699246124900122670) (lf 1071965570347876360)) (node (lf 125358554284229) (lf 1144050661371822294) (lf 9298239993616737894484) (lf 1044926379994693646))) (node (node (node (lf 120957017759892) (lf 1107993268392067094) (lf 120957017759892) (lf 120957017759892)) (lf 119311307415701) (lf 3350935) (lf 141298384846886)) (node (node (lf 7583703057) (lf 945863679390859332) (lf 7583703057) (lf 7583703057)) (lf 17114587343) (lf 9298113859841822457880) (lf 115454223958024)) (node (lf 138001394393267) (lf 132507191861423) (lf 9150503894947532996662) (lf 115454223958028)) (node (lf 114912455614661) (lf 68727731871803) (lf 141297176444936) (lf 945864778902454286)))) (node (node (node (node (lf 581655) (lf 1126027458379579406) (lf 581655) (lf 581655)) (lf 120960239378628) (lf 69826975227967) (lf 141303619682316)) (node (node (lf 125355869667493) (lf 1126027458379579414) (lf 125355869667493) (lf 125355869667493)) (lf 999917878962176198) (lf 3391829) (lf 1157560357318737988)) (node (lf 64324987412517) (lf 16443547813) (lf 9372080983420424912926) (lf 115454224023560)) (node (lf 12819325111) (lf 2007157) (lf 9298239987019668127816) (lf 1745010702))) (node (node (node (lf 114361021759633) (lf 9002902902068126203924) (lf 114361021759633) (lf 114361021759633)) (lf 14027448521) (lf 3318163) (lf 1157552657516003348)) (node (node (lf 128104984289447) (lf 107757106135066) (lf 128104984289447) (lf 128104984289447)) (lf 67626206978123) (lf 3211631) (lf 1157555960211685458)) (node (lf 9002857885867424645268) (lf 132506789159081) (lf 8043618180232095678508) (lf 945847186716147720)) (node (lf 9445588753034933305504) (lf 9298262528114529304756) (lf 9298276018015710412876) (lf 4966268942))) (node (node (node (lf 972878685320454292) (lf 90164919828502) (lf 972878685320454292) (lf 972878685320454292)) (lf 64327135158341) (lf 3326235) (lf 882795697723179044)) (node (node (lf 12684992677) (lf 1108019656671526938) (lf 12684992677) (lf 12684992677)) (lf 14832853197) (lf 3244411) (lf 108856348868616)) (node (lf 8120639513) (lf 8389238829) (lf 9372080992216517935150) (lf 130849266286600)) (node (lf 1468220762757857351) (lf 66528440393833) (lf 9150666044325327929434) (lf 1044932977064558606))) (node (node (node (lf 122058542678175) (lf 1044943972181000214) (lf 122058542678175) (lf 122058542678175)) (lf 8117540287063797563540) (lf 3227973) (lf 1157560355305472038)) (node (node (lf 11879686313) (lf 1126008766681661510) (lf 11879686313) (lf 11879686313)) (lf 1827025) (lf 6862963500321660567580) (lf 135247849177096)) (node (lf 16845889723) (lf 139654017433774) (lf 9371900852629469298742) (lf 4966236172)) (node (lf 128107132035269) (lf 1144052860663513306) (lf 17247584264) (lf 1107994367903711246)))) (node (node (node (node (lf 40133852274697) (lf 1108019656671526926) (lf 40133852274697) (lf 40133852274697)) (lf 43435743043599) (lf 9445881521099197104318) (lf 17247158286)) (node (node (lf 100617059377319) (lf 1126034055449444374) (lf 100617059377319) (lf 100617059377319)) (lf 8120901717) (lf 3490145) (lf 1157552660871446598)) (node (lf 134702591025331) (lf 66528037642313) (lf 9298077839840896450600) (lf 137447140933640)) (node (lf 17114325167) (lf 68727329169461) (lf 8855365009061525962828) (lf 107756703105038))) (node (node (node (lf 1243039680132481045) (lf 90162369609750) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1728595) (lf 3482023) (lf 141299189956630)) (node (node (lf 1044931881915957412) (lf 945864778902454298) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 67626072629275) (lf 3178869) (lf 1157559260223012968)) (node (lf 65424633258007) (lf 1117020815994978472) (lf 9371864818334892130348) (lf 107757106135048)) (node (lf 178125984563269) (lf 69827109511223) (lf 8043744299713359953998) (lf 134148203429902))) (node (node (node (lf 50029859676187) (lf 1044932977064558614) (lf 50029859676187) (lf 50029859676187)) (lf 102762974726248130400518164) (lf 3309861) (lf 1157540563961659428)) (node (node (lf 11879702695) (lf 7748524313849688014884) (lf 11879702695) (lf 11879702695)) (lf 14832803997) (lf 7822122127965194256400) (lf 1476509704)) (node (lf 16711622839) (lf 1639378441197944876) (lf 9371864822732938641460) (lf 1071984262045827080)) (node (lf 14362984647) (lf 136905775554793) (lf 9298276037806919712880) (lf 107757106135054))) (node (node (node (lf 1319071) (lf 1126008766681628694) (lf 1319071) (lf 1319071)) (lf 9003002018649834291348) (lf 3457353) (lf 141299190153266)) (node (node (lf 168228903354419) (lf 1071972167417741386) (lf 168228903354419) (lf 168228903354419)) (lf 2105565) (lf 9371864809538799108124) (lf 891794094777597960)) (node (lf 8389107757) (lf 1153054011731607728) (lf 9372062982216054931510) (lf 134148203429900)) (node (lf 1486246156383649867) (lf 1144052310303523002) (lf 141297176444940) (lf 130849266286606))))) (node (node (node (node (node (lf 188425) (lf 1071972167417741326) (lf 188425) (lf 188425)) (lf 42336231399437) (lf 1153060609606975708) (lf 107762944606220)) (node (node (lf 160531650773029) (lf 1044950569250865174) (lf 160531650773029) (lf 160531650773029)) (lf 65426780905495) (lf 3293515) (lf 1157560356110778418)) (node (lf 102266796671155) (lf 2900074) (lf 8043555122140730982430) (lf 1745010696)) (node (lf 16980091067) (lf 16443662515) (lf 8855419042361449857082) (lf 81368826675214))) (node (node (node (lf 42334217805837) (lf 945837291111366676) (lf 42334217805837) (lf 42334217805837)) (lf 131406606491847) (lf 2105599) (lf 141300532297742)) (node (node (lf 22542605918217) (lf 1044925280483049498) (lf 22542605918217) (lf 22542605918217)) (lf 16711885015) (lf 3309923) (lf 141301337702474)) (node (lf 134702322573461) (lf 1621361844068098088) (lf 9298239969427482083368) (lf 115454224056328)) (node (lf 1548473) (lf 134706483601589) (lf 8855401037858544992332) (lf 130849265860622))) (node (node (node (lf 116560313385109) (lf 4966268950) (lf 116560313385109) (lf 116560313385109)) (lf 185823505596499) (lf 3326221) (lf 141303753916438)) (node (node (lf 1433773) (lf 137447141359642) (lf 1433773) (lf 1433773)) (lf 1126021967399051474) (lf 3277175) (lf 1157562559160598638)) (node (lf 135801968418983) (lf 8255299691) (lf 9298276000423524368428) (lf 1126007667169984520)) (node (lf 125908377215173) (lf 1684412239320891446) (lf 9298239990318203011150) (lf 1044925280483049486))) (node (node (node (lf 15944730714125) (lf 1044942872669356054) (lf 15944730714125) (lf 15944730714125)) (lf 134704470319301) (lf 3309875) (lf 1157522971909570598)) (node (node (lf 1071961176731410598) (lf 8781541989675883348018) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 17114587355) (lf 9372026932528314974224) (lf 107756703039496)) (node (lf 1531963) (lf 13503584177088541573198) (lf 9371927873127721943092) (lf 1744945164)) (node (lf 57729259970569) (lf 2056315) (lf 17247076360) (lf 1107993268392067086)))) (node (node (node (node (lf 319503) (lf 1071984262045827086) (lf 319503) (lf 319503)) (lf 13960323268) (lf 2089087) (lf 141301337702412)) (node (node (lf 125905692598437) (lf 1126015363751493654) (lf 125905692598437) (lf 125905692598437)) (lf 135804116164807) (lf 3277139) (lf 1157552660737228868)) (node (lf 133053390700723) (lf 15638241477) (lf 8855355976573503766558) (lf 107756703105032)) (node (lf 12684992669) (lf 16846315731) (lf 9298086864632337252424) (lf 1098959680723648526))) (node (node (node (lf 9346855575561) (lf 7305649324896429572116) (lf 9346855575561) (lf 9346855575561)) (lf 1071978771065200838) (lf 3187075) (lf 141303619682318)) (node (node (lf 97318121824421) (lf 1125990074983677978) (lf 97318121824421) (lf 97318121824421)) (lf 16711885001) (lf 3178861) (lf 141303753916490)) (node (lf 134702322458773) (lf 132506789388457) (lf 9150395803058917769260) (lf 137447140966408)) (node (lf 2105529) (lf 9298276040563618513076) (lf 9150666036628746534988) (lf 90162369609742))) (node (node (node (lf 84628054252200188107210772) (lf 135247849275414) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133055538430163) (lf 3408153) (lf 141301337702426)) (node (node (lf 1417261) (lf 1099009158747635738) (lf 1417261) (lf 1417261)) (lf 8389369941) (lf 3506553) (lf 1476493320)) (node (lf 8120639543) (lf 8389533773) (lf 9298077843139431333934) (lf 1126008766681628680)) (node (lf 125358554316997) (lf 1144050661371822262) (lf 9372026969911710318676) (lf 882803388063301646))) (node (node (node (lf 120958896832669) (lf 1126007667169984534) (lf 120958896832669) (lf 120958896832669)) (lf 121510330671253) (lf 3408193) (lf 1157552658723962918)) (node (node (lf 11879702701) (lf 1126007667170033732) (lf 11879702701) (lf 11879702701)) (lf 106390194915959185433296928) (lf 9372026936926361485336) (lf 127550328258568)) (node (lf 16845873339) (lf 139654084813006) (lf 9371864823832450269238) (lf 134148203331596)) (node (lf 128106595147973) (lf 69827243499579) (lf 10804707336) (lf 1044943972181000206)))) (node (node (node (node (lf 581671) (lf 1099009158747635726) (lf 581671) (lf 581671)) (lf 1695823) (lf 140204578889967) (lf 141303753916428)) (node (node (lf 125356406538405) (lf 1099009158747635734) (lf 125356406538405) (lf 125356406538405)) (lf 1108007568621101266) (lf 3318163) (lf 1157562556342026308)) (node (lf 64324987412501) (lf 15369543845) (lf 9371765736944066543656) (lf 127550328324104)) (node (lf 12819325103) (lf 68727597867093) (lf 9372026963314640552008) (lf 90162369576974))) (node (node (node (lf 1220629) (lf 1044916484390338580) (lf 1220629) (lf 1220629)) (lf 16174948559) (lf 3350935) (lf 1157555956050935828)) (node (node (lf 128105521160359) (lf 945863679390810138) (lf 128105521160359) (lf 128105521160359)) (lf 67626072694859) (lf 3244399) (lf 1157559258746617938)) (node (lf 1499191) (lf 1117024664621449416) (lf 7600977387255553949740) (lf 1044926379994693640)) (node (lf 1613893) (lf 9298276040562678857908) (lf 9372062994310682837068) (lf 115454224056334))) (node (node (node (lf 118759605141657) (lf 945846087204503574) (lf 118759605141657) (lf 118759605141657)) (lf 46734814781461) (lf 3391773) (lf 1157532867380150308)) (node (node (lf 103365905588388) (lf 1126035154961088538) (lf 103365905588388) (lf 103365905588388)) (lf 16980353243) (lf 3277179) (lf 4966154248)) (node (lf 12416639157) (lf 1639378441600843852) (lf 9371765743541136310324) (lf 134148203823112)) (node (lf 118211393167559) (lf 113643749955258445950812216) (lf 9298239996915272777818) (lf 1071954575231434766))) (node (node (node (lf 122058542678175) (lf 1071965570347876374) (lf 122058542678175) (lf 122058542678175)) (lf 9003002018649834406036) (lf 3293509) (lf 1157562554328760358)) (node (node (lf 16174686377) (lf 8560235114981610897478) (lf 16174686377) (lf 16174686377)) (lf 2105567) (lf 8043555121041219354652) (lf 137447140868104)) (node (lf 16845856947) (lf 7584211049) (lf 9150666024534118629430) (lf 115454224023564)) (node (lf 8560262142083443769540) (lf 1144052860663513274) (lf 141302814277640) (lf 1126008766681628686)))) (node (node (node (node (lf 40134926082057) (lf 1126034055449444366) (lf 40134926082057) (lf 40134926082057)) (lf 61029271330891) (lf 9445881518900173848766) (lf 141298250317838)) (node (node (lf 11678318759) (lf 1126035154961088534) (lf 11678318759) (lf 11678318759)) (lf 8120901705) (lf 3162467) (lf 1157555959406379078)) (node (lf 103915996995749) (lf 66528037642281) (lf 9371864816135868874792) (lf 91262015455240)) (node (lf 96718788214909369626001440) (lf 1675407239156768852) (lf 9150512914241415659596) (lf 108856348950542))) (node (node (node (lf 1243039680132513813) (lf 91262015455254) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 50033618231379) (lf 3514795) (lf 141300398063638)) (node (node (lf 1044936279962468516) (lf 1071965570347876378) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 138003542139091) (lf 3277173) (lf 1157560359734657128)) (node (lf 65424633159703) (lf 1117024664621220008) (lf 9150539918246993887276) (lf 945863679390810120)) (node (lf 178126521434181) (lf 66528440148023) (lf 9150548944137946316878) (lf 135247849275406))) (node (node (node (lf 50031738724379) (lf 1071954575231434774) (lf 50031738724379) (lf 50031738724379)) (lf 119311307530437) (lf 3326245) (lf 1157552658589745188)) (node (node (lf 131403519221927) (lf 9002902910864219226148) (lf 131403519221927) (lf 131403519221927)) (lf 16980353229) (lf 9371765723749927010320) (lf 1744945160)) (node (lf 12416622761) (lf 1957999) (lf 8855364995867386429492) (lf 1126030756914511880)) (node (lf 1646665) (lf 9445854497302812360888) (lf 9372063014101892137072) (lf 945863679390810126))) (node (node (node (lf 1319069) (lf 115454224449558) (lf 1319069) (lf 1319069)) (lf 1761367) (lf 3539273) (lf 1157540564901183538)) (node (node (lf 168229171789875) (lf 1126015363751493706) (lf 168229171789875) (lf 168229171789875)) (lf 1777873) (lf 9372026939125384740892) (lf 81368826675208)) (node (lf 8389107741) (lf 1153054011328954544) (lf 9372080996614564446262) (lf 1071965570347876364)) (node (lf 1486246157188956235) (lf 2072701) (lf 17247158284) (lf 134148203823118))))) (node (node (node (node (node (lf 319497) (lf 1098993765584617486) (lf 319497) (lf 319497)) (lf 5167996941) (lf 1153060609606975676) (lf 141300398063628)) (node (node (lf 160532187643941) (lf 1071972167417741334) (lf 160532187643941) (lf 160532187643941)) (lf 119311441748167) (lf 3342667) (lf 1157533969039278148)) (node (lf 1089973376620331187) (lf 1990885) (lf 7600869293167915466782) (lf 90162369576968)) (node (lf 12685058221) (lf 16846348531) (lf 9372080998813587701818) (lf 945837291111350286))) (node (node (node (lf 1207006484530069517) (lf 1098959680723664916) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1071978771065200838) (lf 2105597) (lf 17247584270)) (node (node (lf 57727112241189) (lf 1071946878649925658) (lf 57727112241189) (lf 57727112241189)) (lf 14564384921) (lf 3342691) (lf 141302814277706)) (node (lf 134702591025317) (lf 1621357445551554600) (lf 9372026945722454507560) (lf 130849265893384)) (node (lf 1548465) (lf 136905641205941) (lf 9371909871923351961676) (lf 134148203397134))) (node (node (node (lf 116560313417877) (lf 115454224056342) (lf 116560313417877) (lf 116560313417877)) (lf 120410953392339) (lf 3277077) (lf 141304022384662)) (node (node (lf 1532077) (lf 1108000964973576218) (lf 1532077) (lf 1532077)) (lf 137453853442267) (lf 3408249) (lf 1157560360539963508)) (node (lf 135802505322663) (lf 7449960523) (lf 9372080991117006307372) (lf 108856617779208)) (node (lf 1026937276964864197) (lf 1684415537855774774) (lf 9298276019115222040654) (lf 91264431472654))) (node (node (node (lf 85837127663781805736280084) (lf 1071964470836232214) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 117112149942421) (lf 3326259) (lf 1157532867514368038)) (node (node (lf 3288703017) (lf 9002902918560800620594) (lf 3288703017) (lf 3288703017)) (lf 14967038159) (lf 9371765728147973521432) (lf 108856348885000)) (node (lf 67623924949019) (lf 13503521126143666798638) (lf 9372026952319524274228) (lf 107756703039500)) (node (lf 99135754527527676485877828) (lf 69827377979483) (lf 10804641800) (lf 1126007667169984526)))) (node (node (node (node (lf 581647) (lf 1099005860212703246) (lf 581647) (lf 581647)) (lf 14765654221) (lf 69827243729007) (lf 141302814277644)) (node (node (lf 125906229502117) (lf 1071984262045827094) (lf 125906229502117) (lf 125906229502117)) (lf 135804653068487) (lf 3293523) (lf 1157555959272161348)) (node (lf 1482805) (lf 15638241445) (lf 9298077834343338311710) (lf 108856348950536)) (node (lf 16980091053) (lf 16846315699) (lf 9298113886230101524552) (lf 1107966880112607246))) (node (node (node (lf 11812470929) (lf 7305712375291212873748) (lf 11812470929) (lf 11812470929)) (lf 7583965257) (lf 3252619) (lf 141303753916430)) (node (node (lf 101716168335525) (lf 891810587452260378) (lf 101716168335525) (lf 101716168335525)) (lf 14564270233) (lf 3244397) (lf 141304022384714)) (node (lf 9002857885867424759972) (lf 136904835899561) (lf 9297969755648862617644) (lf 891802890870751240)) (node (lf 2105521) (lf 9298276040563618382004) (lf 9298239989218691383372) (lf 97859890528270))) (node (node (node (lf 84628054252200188107210760) (lf 137447140966422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133055538446547) (lf 3244315) (lf 141303753916442)) (node (node (lf 3020201997) (lf 1108016358136594458) (lf 3020201997) (lf 3020201997)) (lf 8389369885) (lf 3187075) (lf 1744928776)) (node (lf 8120639541) (lf 8389533741) (lf 9371864819434403758126) (lf 115454224449544)) (node (lf 1630279) (lf 1117028513516011702) (lf 8855419057754612645974) (lf 97861501337614))) (node (node (node (lf 990895282853224596) (lf 108856617779222) (lf 990895282853224596) (lf 990895282853224596)) (lf 134704470204565) (lf 3440961) (lf 1157555957258895398)) (node (node (lf 11879702697) (lf 9224317900536851087428) (lf 11879702697) (lf 11879702697)) (lf 1827037) (lf 6346391615862070296604) (lf 130849265795080)) (node (lf 12819325107) (lf 139654084812974) (lf 7896134305132256542774) (lf 135247849177100)) (node (lf 128107132035271) (lf 13946297033705294348346) (lf 141300398063624) (lf 1071965570347876366)))) (node (node (node (node (lf 4899282953) (lf 1108016358136594446) (lf 4899282953) (lf 4899282953)) (lf 61028331806795) (lf 9445881521099734106302) (lf 141304022384652)) (node (node (lf 125356406571173) (lf 1108016358136594454) (lf 125356406571173) (lf 125356406571173)) (lf 1108007568621101254) (lf 3440993) (lf 141300532330566)) (node (lf 64324987297813) (lf 1099005867796758692) (lf 8855355982071061905448) (lf 130849265860616)) (node (lf 12819292335) (lf 68727597867061) (lf 9298276015816687157320) (lf 91262015422478))) (node (node (node (lf 29139004497941) (lf 1071938082557214740) (lf 29139004497941) (lf 29139004497941)) (lf 14027432137) (lf 3416479) (lf 141298250317846)) (node (node (lf 828759099802173604) (lf 1126007667169984538) (lf 828759099802173604) (lf 828759099802173604)) (lf 50033349713947) (lf 3285391) (lf 1157560358258262098)) (node (lf 30239992635415) (lf 1117024664621449384) (lf 8043699245025388494892) (lf 882803388063301640)) (node (lf 46734412161093) (lf 2023543) (lf 9372081008709192351820) (lf 127550328356878))) (node (node (node (lf 972878685320454292) (lf 91264431472662) (lf 972878685320454292) (lf 972878685320454292)) (lf 64327135158293) (lf 3178789) (lf 1157533966891794468)) (node (node (lf 1433647) (lf 7305712384087305895972) (lf 1433647) (lf 1433647)) (lf 14832804045) (lf 3391869) (lf 115454223941640)) (node (lf 12416639145) (lf 1639378441600843820) (lf 9150503893848021368884) (lf 1071972167417741320)) (node (lf 13826064583) (lf 113643749955258445145505848) (lf 9372026973210245202010) (lf 1125997771565187086))) (node (node (node (lf 270365) (lf 1098987168514752534) (lf 270365) (lf 270365)) (lf 9002984002601856041108) (lf 3342661) (lf 1157532868319674418)) (node (node (lf 1466419) (lf 9224317901636362715206) (lf 1466419) (lf 1466419)) (lf 1810649) (lf 9371765730346996776988) (lf 81365337014280)) (node (lf 1126004373065261234) (lf 7584211025) (lf 9372026953419035902006) (lf 135247849242636)) (node (lf 1044953874766045380) (lf 1144052860663316666) (lf 141303619682312) (lf 115454224449550)))) (node (node (node (node (lf 24740957921293) (lf 1126035154961088526) (lf 24740957921293) (lf 24740957921293)) (lf 61028197556239) (lf 2105473) (lf 141298384551950)) (node (node (lf 12215189671) (lf 891802890870751258) (lf 12215189671) (lf 12215189671)) (lf 8120901657) (lf 3195235) (lf 1157559257941311558)) (node (lf 134702859460787) (lf 62129453998121) (lf 8855392010868080934952) (lf 107756703137800)) (node (lf 1564861) (lf 1675407239156768820) (lf 9298086866831360507980) (lf 4966236174))) (node (node (node (lf 117110136316053) (lf 97859890528278) (lf 117110136316053) (lf 117110136316053)) (lf 1522266157846528083) (lf 3547567) (lf 141300532297750)) (node (node (lf 1044936280432255142) (lf 1098987168514752538) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 138003676356819) (lf 3309941) (lf 1157562558757945448)) (node (lf 101717107957927) (lf 909419) (lf 9298113870836938735660) (lf 1044942872669356040)) (node (lf 178126521466949) (lf 69826975031351) (lf 9371909873022863589454) (lf 137447140966414))) (node (node (node (lf 50031738740763) (lf 891820483057057814) (lf 50031738740763) (lf 50031738740763)) (lf 121510330785989) (lf 3522857) (lf 1157555957124677668)) (node (node (lf 12819226791) (lf 945846087204814884) (lf 12819226791) (lf 12819226791)) (lf 8523604047) (lf 7822338300747308433424) (lf 90162369511432)) (node (lf 16711622837) (lf 69826572574827) (lf 8855419039062914973748) (lf 1126035154961088520)) (node (lf 57729259987013) (lf 9445854497302812229816) (lf 9372081028500401651824) (lf 1044942872669356046))) (node (node (node (lf 1319065) (lf 130849266286614) (lf 1319065) (lf 1319065)) (lf 65426781003847) (lf 3162443) (lf 1157552659529269298)) (node (node (lf 168229171806259) (lf 1126030756914511946) (lf 168229171806259) (lf 168229171806259)) (lf 2105561) (lf 9372080982320913285148) (lf 1044916484389896200)) (node (lf 12685107381) (lf 16577896691) (lf 8043699252721969889338) (lf 81365337014286)) (node (lf 1486246157188972619) (lf 8389615733) (lf 17247191052) (lf 135247849668622))))) (node (node (node (node (node (lf 581641) (lf 1108000964973576206) (lf 581641) (lf 581641)) (lf 5167947789) (lf 1153060609606779068) (lf 17247584268)) (node (node (lf 160532187676709) (lf 1098993765584617494) (lf 160532187676709) (lf 160532187676709)) (lf 135804250415303) (lf 3162451) (lf 141300398112836)) (node (lf 133053122248883) (lf 1982692) (lf 7527109338470707314718) (lf 91262015422472)) (node (lf 12685058205) (lf 16577880275) (lf 8855355999663247949896) (lf 1044916484389896206))) (node (node (node (lf 1207006484530167821) (lf 891794094777647124) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 122059751022790) (lf 2105593) (lf 141302814277646)) (node (node (lf 57727112224777) (lf 1098968476816801818) (lf 57727112224777) (lf 57727112224777)) (lf 14564368585) (lf 3178857) (lf 141303216980042)) (node (lf 103915996881045) (lf 1621361843598065704) (lf 9298275998224501112872) (lf 134148203429896)) (node (lf 2105533) (lf 139104664461493) (lf 8855419052257054507084) (lf 135247849242638))) (node (node (node (lf 5838921751) (lf 127550328356886) (lf 5838921751) (lf 5838921751)) (lf 133605361361107) (lf 3293461) (lf 141300532297754)) (node (node (lf 1532079) (lf 1071984262045827098) (lf 1532079) (lf 1532079)) (lf 137453719216338) (lf 3424633) (lf 1157562559563251828)) (node (lf 9076653869361651925158) (lf 8255266891) (lf 7600977388355065577518) (lf 945864778902454280)) (node (lf 125358017413317) (lf 140204310192311) (lf 9372062995410194464846) (lf 945847186716147726))) (node (node (node (lf 85837127663781805736230924) (lf 1098986069003108374) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 134704738771141) (lf 3391797) (lf 1157533967026012198)) (node (node (lf 7583703081) (lf 7748524331441874059332) (lf 7583703081) (lf 7583703081)) (lf 17114587351) (lf 9371864807339775852568) (lf 4966170632)) (node (lf 12685107379) (lf 13503584176538449985582) (lf 9371846809433940754486) (lf 108856348885004)) (node (lf 99135754527527676485861384) (lf 69827377979451) (lf 17247092744) (lf 108856617779214)))) (node (node (node (node (lf 319511) (lf 1108013059601661966) (lf 319511) (lf 319511)) (lf 14765629636) (lf 69827243663455) (lf 141303216979980)) (node (node (lf 1026919682631073957) (lf 1108013059601661974) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9076798002144061571270) (lf 3342675) (lf 1157559257807093828)) (node (lf 29140480991253) (lf 16443547845) (lf 9372026940224896368670) (lf 4966236168)) (node (lf 4228309039) (lf 16309182643) (lf 8855419050058031251528) (lf 1125981278890524686))) (node (node (node (lf 114361021759633) (lf 8781541973183208931348) (lf 114361021759633) (lf 114361021759633)) (lf 14027448525) (lf 3285391) (lf 141304022384654)) (node (node (lf 128104447402149) (lf 1071954575231434778) (lf 128104447402149) (lf 128104447402149)) (lf 1794139) (lf 3309933) (lf 1157552661676752978)) (node (lf 9002857885867424759956) (lf 128108474212521) (lf 9371765739143089799212) (lf 91264431472648)) (node (lf 2105505) (lf 9150688575524852891828) (lf 9372026965513663807564) (lf 108856348983310))) (node (node (node (lf 101165808427156) (lf 891802890870751254) (lf 101165808427156) (lf 101165808427156)) (lf 1744981) (lf 3293467) (lf 141304022384666)) (node (node (lf 11879686309) (lf 1126030756914511898) (lf 11879686309) (lf 11879686309)) (lf 14832853205) (lf 3219847) (lf 107756703023112)) (node (lf 8120639529) (lf 7583932461) (lf 9372026949020989390894) (lf 127550328750088)) (node (lf 5839069255) (lf 1144050111280234678) (lf 9298276023513268551766) (lf 945853783786012686))) (node (node (node (lf 17044242358287) (lf 945864778902454294) (lf 17044242358287) (lf 17044242358287)) (lf 9003002018649834406084) (lf 3178821) (lf 1157559255793827878)) (node (node (lf 16174686383) (lf 945864778902487110) (lf 16174686383) (lf 16174686383)) (lf 1827033) (lf 7526983236581629083676) (lf 134148203331592)) (node (lf 138001528610995) (lf 131957436039342) (lf 9150512902146787754038) (lf 108856348950540)) (node (lf 128107668906183) (lf 13946306040904549089338) (lf 141300532297736) (lf 1098987168514752526)))) (node (node (node (node (lf 22541666230281) (lf 1126030756914511886) (lf 22541666230281) (lf 22541666230281)) (lf 61028197556295) (lf 9445881521099733975230) (lf 10804707342)) (node (node (lf 1368103) (lf 1126030756914511894) (lf 1368103) (lf 1368103)) (lf 8120901719) (lf 3473761) (lf 1157540566243360838)) (node (lf 93091568025198314593222676) (lf 1908841) (lf 9150503887250951602216) (lf 135247849242632)) (node (lf 17114325175) (lf 66528305913909) (lf 7822347340931912024140) (lf 97859890495502))) (node (node (node (lf 46731190542357) (lf 9003056024455457079316) (lf 46731190542357) (lf 46731190542357)) (lf 16174948553) (lf 3449251) (lf 141298384551958)) (node (node (lf 8560118009301034123428) (lf 108856617779226) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 67626072694811) (lf 3482023) (lf 1157555961688080488)) (node (lf 65424633258023) (lf 1080992018976014504) (lf 9150503889449974857772) (lf 97861501337608)) (node (lf 1459212463857270853) (lf 69827109511255) (lf 8855392031758801862734) (lf 130849265893390))) (node (node (node (lf 32437673631771) (lf 945847186716147734) (lf 32437673631771) (lf 32437673631771)) (lf 64327135043605) (lf 3260709) (lf 141298250629156)) (node (node (lf 61026049777679) (lf 7748434241857140441124) (lf 61026049777679) (lf 61026049777679)) (lf 16980353237) (lf 3416479) (lf 81365202747400)) (node (lf 12416639129) (lf 1639371844128178220) (lf 9298077846437966217268) (lf 1126015363751493640)) (node (lf 14362935495) (lf 113643749955257345633878072) (lf 9298276025712291807322) (lf 891820483057057806))) (node (node (node (lf 270353) (lf 1107994367903711254) (lf 270353) (lf 270353)) (lf 9003002017000365523092) (lf 3293511) (lf 1157533967831318578)) (node (node (lf 32439284441139) (lf 9224444002425929318470) (lf 32439284441139) (lf 32439284441139)) (lf 1810641) (lf 7822338307344378200092) (lf 882786895388639240)) (node (lf 8389107765) (lf 1153054011731804336) (lf 9298276005921082507318) (lf 137447140933644)) (node (lf 12175328519692063703115) (lf 1135045111048782010) (lf 141303753916424) (lf 127550328750094)))) (node (node (node (node (lf 42333143965709) (lf 81365605466132) (lf 42333143965709) (lf 42333143965709)) (lf 61028197523471) (lf 1056893) (lf 107762944606222)) (node (node (lf 12215238823) (lf 90164919828506) (lf 12215238823) (lf 12215238823)) (lf 14564384981) (lf 3228003) (lf 1157560357452955718)) (node (lf 99517816152213) (lf 66527500509225) (lf 8855419032465845207080) (lf 108856348983304)) (node (lf 1564849) (lf 1675405039931916340) (lf 8855392030659290234956) (lf 115454224023566))) (node (node (node (lf 98966516727957) (lf 107756703137814) (lf 98966516727957) (lf 98966516727957)) (lf 185823237144659) (lf 3178765) (lf 17247584278)) (node (node (lf 1044936280432255140) (lf 1107994367903711258) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1126021967399051474) (lf 3211639) (lf 1157559260625666158)) (node (lf 135802102669479) (lf 1007723) (lf 8855419034664868462636) (lf 1071964470836232200)) (node (lf 117111747322053) (lf 1684415537923154006) (lf 8855419053356566134862) (lf 90164919828494))) (node (node (node (lf 1270064576834273307) (lf 107757106135062) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 134705007206611) (lf 3162419) (lf 1157560355171254308)) (node (node (lf 16040452263) (lf 1125990074983989284) (lf 16040452263) (lf 16040452263)) (lf 14967070935) (lf 9371864802941729341456) (lf 91262015356936)) (node (lf 12416524441) (lf 69826572574799) (lf 9150566944242804670516) (lf 81365202747404)) (node (lf 40136939708425) (lf 9445854497302006923448) (lf 141302814277665) (lf 1071964470836232206))) (node (node (node (lf 1319057) (lf 135247849668630) (lf 1319057) (lf 1319057)) (lf 47834326425623) (lf 3195211) (lf 1157555958064201778)) (node (node (lf 102816619602099) (lf 9224444009022999085138) (lf 102816619602099) (lf 102816619602099)) (lf 2105553) (lf 6862963501421172195358) (lf 1071938082556772360)) (node (lf 12685107373) (lf 16846332147) (lf 9298077849736501100602) (lf 81365605449742)) (node (lf 1679437) (lf 8389615677) (lf 141298250317836) (lf 137447141359630))))))
set_option maxRecDepth 524288 in
private def p15697 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16d41ca814b0ab101de08b830d084e10a419a842300ee156421285b5085216bc0a5c08901ef0d3429c40e9861a10a421380af066901de2138423084a16d40868117061a10a42d782ff035e06b40d581a106920ffc0cd83ab06fa0e0419a8333015e00c40a384df00a201dc074830303b6043421284270152093c21184290b5e16d41a6853902ee16cc17e82f309361284215842f08de122c0db83e901ee1604060854d0296169411f828f03d61a221f4c24f0d060fa433d43ff884e108c2d984250b6a0e5408b830d08520cd4057812b8bea00143374117884e108c2d984250b6a10a42d7834d0a72045c188808d0d720e542ac4117884610a42d784250b6a0d2421385b3022e1ae41ca83fd07261af4095838b071a0e14357867d0d7624c4230848b01f20fa61dd823e8257109421183f302c605cc18189210cf9045e21184290b5e10942da8349084e066c33e811707560ea4086824f02561abc131868b076711b40de429789360c0a095c42508460c0c250842f08c2122c07d824102c60fa41f986bc822f0e4421184250b6a020421385b305fa0be40d781ab034e0dfc1c086bd02560ffc2ac80a9022e09b4036863109f200d402a84e6822f093c0a686af083a0bf417c82710d1600cc0de811708de119c2158435090e131411f829707ad04ae1c086af084604ac31883a30a5e1684129868a875b0c0c49181f8845b06e44be808283cf17bc2f681dd0be5039e25b847881530ecc18283ac80a310a421284230af615d422d8423085215d4212857b130a136c21184270af210942bd8439072a154c02884e502a210a42ba84f50ace0c6414d822d05fe0be40d681a70422034c0d980810112079c289847b01ce02a421e845c8873108c213857900a213940a884290aea13d42b38319053608b4212857b083a0bfc17c83d7069613242b5843908f2136c0f381b30421136e211805109ca13d42b380191302136a028c571084610a42ba84270af213d42b38319053610942bd841d035a069c4bc898700a200cc01e855302ee05341eb84c501a610d40408602930f15c421184270af210942bd83950aa600f40284979884610a42ba842508b615ea028c2fd035e06ac0284571884610a42ba84270af213d42b38319084a15ec2b88393130e07244bc830f0d71261e17c82ff084610942bd84290aea0d2c108856a89eb108c2148575084a15ec27a89848a5f0c3c0e544f5884613d4289898705fa06ac4c084db002e262a27ac2ff05f2082421184250af626342138579083a0bf417c81af0356069c0d981bf0ae20e4c14c82cb0a5e0c5c1eb84c5086a124412c803300aa139401b84f48a5f1094211857b037e15c42138579072607042148575069a14bc0d681ab017e02f4044809f07661ae41b980df0d7d261e21184270af210a42ba84250af60bfc17e81ad0356261c18b831b0a2607d405f834d06960c4c297856b011206fc2a983b3072a17d24c4c08901a5261e21184290aea10942bd82ff05f20d2c2b58989130e08424c6c423084e15e417e81ab02a2262e4b684e49313108c21385790ae210942bd8393085215d41a6852f035a069c2f985f506120ecc06980890669261e21184290aea10942bd81bf130b0d2c2b5498385721a8a27ac06d09e9135e26b84d493030bfc0d781ad0061254e1818953093525fe219808692fb1164239c49308e525ee1c08306923306e4236c30308de0f56266849a83370c441c18918831f080c48a414b852e10840a5818f0776066c1ea843708d923860d082f300e5180e2338116830301ec0c0819103610dee1bf8306846f10a411b837a898f180c30281b0893310a41bd446b88d6066a1b2c37306c910de21b84c6887710ec24c82ea91bf238415a88de89130aac1ef444d8912130422646518ca619440d84979861607220b7c16f02820e34085407d80fa25b417e81b092ef0e141834975830a03c40d8497386260822027c07d009d25c60df81f492df0aa44b642ad871a0c1a029c07d055a014a4b6c07d00a525ae240848892d3104c1e7496784ca092a4b2c489098213424b1c311060d10c624683a1086212f2255c4cd0955154621584ab06a5153e0958094893b1274181454d8852109421185510a9e0d2c2a64477892611da4b0c213122d255e212842312ad257e10c863892bb0dfc1d4495b87160c1a4acc42908460daa31cc341122d12062608480827704ec31c445b869a14ba219c43308b5255e1c6895582e60fca4a9c42b08aa021a4a8c241129f06f44a6c90b090d018e031805e92970e541c980fb127609024a4c493091925164a28302928f0c0c12089458942250e25a848a928307ac199493f85f20bcc160493d848603f449dc48d0926118a48fc303123e03f249cc21303b124de1028910926b0814492403b80c600ea499c00b001e186209ac1350c8524c6217892f89420c0a496c4cd08a924a6494892b923e0c0a494c11101f510fe266843e924f0994022492586822442491c9050901248607d891f8942247625a8460923707fc48845c78776171a48cc427084a04841d54917921e07f248ac1fb121a06e2489c493090524460fd890f885a1202486c47d121713342374909884e108c14583c8885b10b424fc49f0605241e14883c8920b130424f4013801e004c31e49038852108c06f836c92030bfc17e81d303e5) (q (ReplayFast.packedGroup 6 0x1a841a183030946124c241869b06861a5410f82b303f9126e262848b09351326262848b0026199c4ab846709351316008800d0c31130e0b2833f123d12fe10f891f121e0a740fe44b7870a241a258c345122d04de17982f905820bf414781ab0342052409b80510b721ad435582b50c99112e1f882af122d014602884270846112a00dc40d0035128624584a0894b087c10b862489430034314449b8d361a7c34c86a10936103400b445588aa18b2245c90307d70fac005848a80a3109c21184a10b8e0142250c3b7077a15ba24dc3730d3512561e883c2892312d4261448d896a134a22ac00b0ce1112e22585bc843f087c22a869a89170034333421f843a087c34a447b87fa1a7222ac2190d4d0f5618183d508a911e623c89830c9511e615b82b30c9111be339800f0c8911862148425002e174c1f3858288b70e4c28e4453898212ca1f7c343081a0fba21cc34b00d910b61a382b903f90fbe1f7842d09a110d621484270b1e174418f851e826f04dc21c869e826f04dc21a444b8ada0ee42dd44398d2e0a0431e413784fa0a0c3204135826e18dc09a81390cc50b0e2148427084a0b0a21ac6b504fe190a217c133123d10ae4a282428277124c2468242826f04d409b813a87d7004c30e4367881a0d9a1ebc4cf09610b4636286b5007a1a42166c4a506050b0e2ec8523063e164214ec3eb003d0966212806d0afe0f942be405980b214c211ac1ff07590846102860e83c3081430a41bf868e24420bdc5a90b4e0d3429a415180da10a4212859906be14cc1a6859c829b0b8c20d4131846a0b44180411785420b94118830081ef044408a882c80fb10a421381eb08b501d61c3890880cf06bc17c81a700d501961be83c880ab0df4026c309060d012e188854e807b0c3c230403786fa10bc12783a880670df41834031861e0c1a00fc01f05fe0be4019401f835e238406282ff05f2083403682f9034e06bc0358017084a108c1a58037087213f402b858480370dcc00bc423085206bc17c81a7002e01ac27d4017884a108c21485dd084e176c17f81af035a06ac0d381a1003600c403e84e309d600f4036801f0bc6012400b85f90a4a03dc30883950aca045c0d681a7131100f617c82ff041900de32482050bf9006e2fd84230852069c0d6801b01a615040668634806b0c4c0e44033841a045c036401b809610d42298425084610a42ee82cd00ea109c2ed82ff035e06b401884e3006e172c01a8391072a159401981e1003a150404480550b26006c01e804c80ab108c21482ff035a06bc01884e3084a17741668075009610d422980350722109c2ed83950aca00cc0f0801f00da00dc2e582fd026225c2019c429084600dc2e582ff035a06bc01884e308a60bf417c81ab0066019c02a8279029a13aa01ac4290846012c21a80370b960bfc0d681af0062138c26a8453084a17740bd82cd083a0bf40d5840100ca00cc02a84eb006a1594033813103ea05360df806d003e045c2f18089002e1492033c423085206bc0d582fd0066015427580350aca0bfc0d6803109c6164c00d8067011200742a0406587c6108c21482ff035a06bc01884e3084a17740bd82cd00ea0be417981e100ca007c0368211037e164c026826d04ca0b0c35982b70ba90136211842905fe06b40d7803109c60bf40d580550bd200642754037884610a417f81ad035e00c4271849108a610942ee82cd00ea109c2ed82f907260a6401b81e104b2007c0d9804c806f10a421182fd035e06ac01980370299019e211842905fe06b40d7803109c610942ee817b059a01d417e81ab00ce178c0198019029b0154275413181d2108c21482ff035a06bc01884e3026206fc036801f12661802098c42308520bfc0d681af0062138c17c85fb003e0136108806c8097109421184290bba01d421385db083a0bfc17e82f9035e06b422584c5029a159421584eb053a0544026804b006600dc01885cb09c6005c00c85250b2604c4044854108de07d41eb827888df06fc2374131883a06b40d581a7026202fc1ebc391062e0f5a0a6c423084e10a42ed844b029a10ac275414d829a01d414e8035009511be1a8806c88cf109c211814307120f2a230c427084a098c22ec3810751116e1858332887b10a4211836c83cf1a6435282170d6d07860bd80668297052c0f3868503c21a2a21cc429084a108c288834b0a1d10de26784be885f109c212842306fa0f241e583ab04f604cc0868177847e24ec07c40f781ee05da0e7c1cf0375052e0f381e3029505de21785ed000618ea08bc429084a108c08b81770bb910be03682070402181a215c1ad0342069c0d5807c87ff0c4404943e98d220804355434985d60f5c21b849482ef0d3c2a241178852108c08b414b83be1a6200dc429084e0cec21185db09d614942c9831f003617ca09ac683026a19c208bc34b06a2150207bc26d0a5d02f64be808480db06b40368423084a16d421485af034e034c07b4077835a06ac05f406d884e108c2d984290b5e0bf417c81af035a06ac0d38077062e0c6c28d811702960224045855902ee01b427c80bd00aa139c481803506e618ca0bbc427084616cc21485af0636146c18c8589062e0bfc17e81ad035607d405e81cb04da0dcc48186be8297108c21485af084a03dc2da41178846109c2d984290b5e01dc18d851b084a) (ReplayFast.packedGroup 6 0x16c41048347007a0a5c202839b0d7e240c095452f868e14bc2acc55906b114be0ff8201040a071c3024527880a0a5a14ec29d0d0e078c2f8429d83b60bfc17c829d0696149c106806c853b0dcc353833f06320f8c0ed8317084e109417c82f305860b3449782970892105c25585fb049e0e6c354803d057e175c14e81c703fe0d64065852f012a066c08680fb0cf114be0d681ab120602da293c33f07ca0ff4354803d0d4624bc4a1852f03910b0e0ed8427084a0b0c18e83190a4d17ce08a80848ac7250c1204561802601d449f455f884e1094211855f0ac217cc2b1463585f20bcc12282be8c6711b40db463185820fc2316c3d10d510d9e02883668c530d0c175462583b62462309c1490139183e307840d0c251226244835c8c47094426d462185fa0be4122826e8c3f094411e4619849e185623681ba8c2315d4193460b8c7e003c33446098566090a301c2b308550f061e08601892224ba2fec92b01f117ee0d681ab006a02fa2fcc6af04a21ae22fac6bd081a1aea1aec35d05d517ce1f3894a8bdf127420383268bd31a9434a81dd0d0d029605280a1013619b22eec1dd123105660ac83dc830f01a403581870085176e059809c86f303bc1bc45d586e615641ab45cb8c3e1884180432387a20c8a25bc0d5096d171e24081f889af076c0eb446b90ae000c39844018802135c23545bd850208fa2b3c2010acd16ee12782af049516e6099809c8b6b02bc04e44938626032c04a810d03fe0d44249824f0741061609c80fc81d7061407581b08b67003c38845af84f60efa2b6c3f907e60b4c2b645a58c1618240d845a187a20e722c9c76700021b422c8c76500021b3a269c38d0236134a2c7c54d0125162610c81f88b0b078c3864583846607522c0c0af013515fe00186ec8afb048408344b5856a127c1758481129212d22bdc27b03b115e611f857583b609ec0eb45658716092c12482850ac915c611085248adf0fdc1f9819700fd026604c833a8adb0624201456b82b20f6a2b3c1fb055e092c12781bc8aa70e2c0f681ef0aca154c125828904be0c02252c20109490986130824a8acb0aec15e83008ab312ac14b455784c609222a9c38b04991296175847309fa084c252454f921606e22a6c10d01f1151642780030e59150611983788a730dcc192453580021e62299c255047d14c61bf804c89530ad425444eb827213aa297c24f048114960f481d48a3f07ac0ea451b8146020a0e8c21703a1144e1c684f48a2307ac0eb450f83fe141612781ca89fb08041d644fb88da113a27cc2a307b513d6185830689d7044407c44e7855e07ea272c1f505e20a4a271c8bd001a1ee226fc133014202721cfc3d1073d136e24482ea89ab00043ac44d382d20422268c201056a2442092c125015a0ffa267c213075913361898094899302b40a444c581b61306055809a805708140158024897f08cc07984988977080412981bc8973029c04144b78266027a25ac42103fa12ce13d8938895b0ad40ea81d7042609ec254c1fd12d61082253c0a1013512960ea81db037105de12a811302ed128e0ed821303a91286000871280630dfc018449b87a20f0e24e84370785125e0ed81d489270c4c0e5448b840206f2244c949047d120e4a7823e88d30dfc4b14465840a07e2228c0fd08921212227c2010371108615a8242883f056c4ba43d388420f4a200c41f080111262348464888f11a4228444588d21122221c46908851106249844e8837124c22344198926110220bc4b50975105625a8444881313042564407899e12a2202c4cd09710c0e26684a685d7128c181414d892e0baa03fc423029901ee2138488805b01fc016402f80fe00ba034c07b00d101ae03d806a86f310a41bc437788520dda201c42508110f8621383e087bf108c20d43dd884e0f7a1edc42707b901e621383da80e701e403943eb88461062147c423082d08ae2118414843f109420341af884a101209bc425080501c615981fd00ab25ac1214051860624142594013835e0bfc17981ab034e06842458013026e01441c3822b12ae0154183830d00e2089409684c50c7a19dc34e86470caa188c0378111043e1412115c4c500a20fac2338677002603a432a86950d4204dc1c3842505fe0be40d581a700aa0c1c34e812d06160a3c08882090d0a08042ab4051826e004c212842309360e2c1f88307055e0c2c02886950d0a08044924051826e126c211842507160fc44ab82ff09160bcc11282af05fa06ac0d08295029208ac25280510c5a257c355447b868a07e21b3c34306cd08ae17982ff04561b04314821f00a10a3e184847a826f109c21182fd05e6134425b84d1026e122c34f89570cee0bf4179828f05fe08942418622826f122c26889570942129417f82f3044a04da24dc4c50d42122c34d869f081a007a217c27b0855004e2458427084a108c262869b0992004c4ab838b0cee0fcc0b18695068a126c21783ca8937122c262801312ae19dc17f82f3044a0bf434f8623052a120a009c48b098a1a8426480130cce109c21186230936119c1c38677079604cc34d8343097e1a52264c42708460bf417984d1096e1344262862305e60bfc245822b099219dc17e869f051e120e34d842508461a5410f834500a20c0c09984a3123e124c0b1848307ea0abc0fe44d1898a188c24586970d36))) (q (q (ReplayFast.packedGroup 6 0x1094211868f07fa1a4c0ec862107e1053e21482ff05fa0be4179814f0822167a0a7c429084e1074165842f040216ac108814f053217841a4442f8d1e08441cc835112a510ae10e8429084a0bfc17e82f905e6007c1af85ad082308042e542dd811a0294214842505fe0be432b82dd003e0d7c29183d304121a1c0bc85ac88031a1c046833d0c310f4e18586a5014e17c216ec0a50cae084c009808d0852109c16e830b061e1a94354837303aa070c2f883b9814e116c29042dd811a0bfc17c820905ba0e8e1af843885bb029432b8687011a0cf4214842705ba0c7e35483150676076c48c8351063b0b3414b84331216021c1cc81ba85bb023434382ff05f20824109833d0852109c18486a505ba0d4418dc5150b560c7c48c42dd8d0e029432b8013011a0cf42138425052e254c485810d0152093c24b81ba844b09440dd41b78c020e8a072c91d01f1029604680e506261a1c19e82ff05f225cc18886a9061a1a941b980a502f3081c30340a58852109c05285ab0a2a0e4c18f863281cb0bfc17c8973061a0c44189808d060a10a421384250846039435c868b040201b40db81790d76103435e83f103e616b42d58211076e18842d141f38846109418283f1055e0cf41af81e7921e07da0dbc2ff05f225cc036830d067a10a4179822503ce07e42cc891306b905e61828423084e0f2413d82ff05f225cc0368313061a1a2c188842905fa01d413786af0bf212242cf40e581ca06ac0d681a104020c4c0d38205098d03961b9801705fe0be44b9830d06220c4c19e83050852109c211841d05fa02942d58515029e0c7c2c381f3036e178418d859f05320b2c07286c507a60f2426589010b320b7410a843a81cb053c20684110baa05e4072840086371a3c161c24f0c6506de21484270b560bf417c83d104220e4c137829700ea242c0db8690842310a421385ab0726167a052c429084e10942d68519063616c2046c08d0d820294361842708460c141e4827b0d4e0d040098603026902962118305084a15841f8408d8d4e084421586b70d4e0d04046849f09020c3c35f83d1084e109405281c1063a1b0c1fe82c30b290c763538341060a109421184e707e1029621586b7011a0c3c35f83d1062619741828429084e109421185b10a2e16ac1fe83b90149023621586b70d4e0d042148427084a0bfc17c868d0412080421783110d7e0f442d885170b560a5c1a6831d121614dc0db808d07321552217c6a70d1a080417f82f9041210ac35b83410852109c212865d062a0a5c496890b091606e412782c3015204344a98085069a0c7c2d5442b86161a3421484270676076c35383c3840206e4239834105d50ee61a686c30a6e03041f9437f863a020a18cc6af06121aca14ec3050846109c21783c8827704ec1ae4247850210aa09ac6c100ea1ac2032c065002502de1c6842508460be4179863080cb076c03280b7026a1ab41a084ce826b078435640b7848e0c1c1c2838d016e06ac0d08903028e04d42148427084a0bfc17c85770ae60d2c1068568848f076c17f82f3048b08a40ea41fd86820cf4353412f82720f0a05bc24703fa02dc1578319002e04bc03281fd08dd04be2128423060e0fd44ab837f070a058c097845483fb004c0ed81d502970bfc1798903045104be1e883b9123e1a0205bc31900ca076c18b8247025e24bc14b82eb128612ac489835303fe071c1df80b703fa084c0ea814a816f0c5c0ed81ff038e10a421285d30bd21a1c0da85c903ae09ec12280b70d4504be12381db025e07fc0e38065053a0efe35682010d250a761df8201060e0dfc1c2829d0d1d0efe183837f070a1aa414ec3d107d1091e1a0833d0d4e08f6481860a825f244403286ad0632076c17f82f9048e08240e4824f025e1aa401e892f0ac61a8a097c24f084e108c1c883d1072a1aac1c283cb079209ec09786a3128a08f2097c429084a108c0d581a7048a09941fa855d01fe04ba123c0650d5a0c640ed83170852109c21285a7125e071c4a185e90d0e075c13d80b70d460e2c03a8245075218b435540b7884e109411e861f049e2574354406583b610a4213842505fe0be417983e3016e005c19f829d07ca0ff41df846100ca08242d382bf048e244422e86a8848f10a417f82f904120a5c48582f30b4e0afc00b84270846093c12386350792168c1db81bd0d2101960e4852f08f224bc4a1824f036600f4032827b047a24443514065802e10a421384230b9a0edc032824105a114be1f182f905e60afc01e847992221aa2230c429084e0be417982c50ba10efe14e835103fe0ff405b801707ca0f8c0ed842905f20bcc0d381a1038e0b14230853f02ea030421e830707120e0c1f4840d0d7d0a7605b83e30852109417c82f3053a0afc23c85d2853b10942138429016e17640ed833f053a0c1c1c0829709560d4c0ff81c707d20f4435482010d1d0a7603a8012816f0a740ed8319016e0dcc1fe834b00260d1c1df852f0d8212741758437122607541a3821303ee0f942d781d6899f133c0ea452f899e25621dfc3bf12060c1c1be812a877f00cc35f43a3881a0efa05bc29d068e0c641f181db062e109c21282ff05f20bcc0d681ab058614bc0658373069e16c410485fb049e181415f85d7056624bc358841707361acc4818307016e0e8c04a4605849e0bfc17c8425084e) (ReplayFast.packedGroup 6 0xf4032c01b01ce005c21484270666076c1a384fa807b006c009807d0bda0014332401b8026053c03a80b7002e019411c80e7068e109c21280d700360b44362820107020b0c1d4401b81ae053c05b801b007a005c4818307070204aa01ec0d7029e02dc00b806501ce0d1c21384250d7e00f41c083a90d1a093c100863281af0ff400f8013029e01d405b80e7068e051c06b8373093e10241a982050c1d035e009814f016e005c032823901ce0d1c1f182f905e604d41e8849d125e101c20b83270b420e6c050824f02a219fc1c780d682a3043400b8111012619720a3c01700ca004c03a8429084606ac0d08903060e0dac1c7814708aa007c213842507a215dc2ca83bd03a6173a05bc013029e01d435d801f081a1adc48180b70cd500de00b8427084a00da0a7c0e7029e054417f82f9041a039c1a381bf00ee251c00b850482a30d1c0d681ab034e068449b85a4829f0bfc17c820d01ce0d1c2148425035a06ac0d381a105661abc2d2820500da0f942d68373075a1ac41098958829b0804344414b84f625840ec413b84022452073c013047a1a9c09d86a5002e01940fe860b0be2039c33c892f052e247418185390142029c04e86570266163a073c5f1029a1aa40a58687007a08f409d86a5002e01940fe860b08ce0e0c0cd86ab0cae029c07385ee829b08f4353813b0d4a0dcc00b806503fa182c4978297123a0c0c29c83210142029c1e8809d0cae1aac09984670126153433c414b847a04ec352801700ca07f4175847302f206e209dc07d0d0e182c0748657002e10a4213833303b60cd4050823d03fa109416682eb086611cc0418085037206ec086834f06a2093c05485d9072e1aa2073c6a3002e109c21283d10d520ea412784db050218fa028c05106c9035e162824a816f002c31340a5884a01b42d483e704b1005e4998017120618740048636814710a4212817a80ef06b40d581a70342081410084c6802f0bfc17e801701460cbc03b831303e901de0518017065e01da051c2ff05e60914009408d856a090200bc429084e02340518373016e005c19d86a5040a183200bc0a3016e0d3c046801f06e6053c0528017040a1834100830b0612194c34785ed04020cf4166821b08661a4c043851b081a0444332869108ce19d200bc1db014602dc1a7808d002e0dcc0a78013014a0cf41828427084a195c352830b06121a1c354840105d60b3423984330376021c12883970d4617140e98248816f02340518373067a10a421380b70d4a0c2c19d86250d0d02de00b814f084a0bfc17980d7016e0bfc17c81c10411035e00b814f084e109417f82f301ae08a42e240d78852109c19d8017029e109417f82f301ae08a42c540d7811a028c1b985df002e007c1ba814f0026073419e841d0536035c073849f03e6120435e81f7081e0ac40a640d7884a0bfc17c82f303ca06cc10480b784521672051c017029e10a421282ff05e608a42e14017829e004c052808d060a10a421382ff05f202dc10480d702760c5419d8151002e070c0f385ab0a2a16640e985a3076e197c2fb80a3029619c20f3c33d07d2103410d83be838710a4213842305fa0be41e4807503a609bc2e085990b6e08041c9868e82a3076c17f82f904120c14213842508460bf41a5806d06c2070c1e4807503a609bc2a381510b36165c060839307e6085436341c3869a0d2c17f82f9041201b419e81e703861b1c349831d0cc1070e18284250846070a09dc0d705fe0be405b8209011a0c241088373069601b409d81f30be904ee046821106e60c241a582ff05f202dc104806d0722004c1828427084a108c1e480750ac209ec18c83f10d7a0f9409d42118422035c0a782990119084600b830901ae0bfc17c80b70412053c009808d067a10a421382110bea0a740f3c33d081a0f941f481e68423005c18482ff05f2082421482f300ea0afc108868b0d7a08041f285a684230be41798075057e0c1421184270792005c17f8209067a10a410883e5053b1a4c1df831a842310a42df81d30869035e06b8309011a1a940a7833d093e114c1b280d50136182a06bc08d014a195c05b8687067a10a4213831e816f004c0528429084e0c2c187821101ae195c35286a907fa1ab405b86ab07a20f4c29040b78846109418283f302c60fc4157842707920f2c03a827b02661a8c05b893d0cf1035e1088017061e053c009808d01ae085414c86c6842b0cf420683e50d8a01d414e86b281af0234052814f06160c3c1088215067a0ff414c849f08a60d9406a809b0ce6035c31742998846109418283f1055e12c210dc423084a0c142254215885206ac0d3865b0d720ff435e89570cfa04b449981110cd6052c2ad4211861e0c2c0a7808d067a0c14212842306e60d2c35286b907fa1af40e1c3f1055e079a0a7c013011a084c0a7821103860e8c0e081d4838708440a7830f0616023416e821d0426004c0528429084e186c313862b03aa070c1dc85e68423053c185808d05ba08741098013014a10a4212801f06be148c0ea81c10b5a081431385ff014e178a0a7c14f05fe084c00982fd03ea07520a7c2ff05f2082416e8013014a02342148427062e0c2419d81db08560e8c10e82150436084c19e81ad0356069c0d0814f09f619420a7c2ff05f2082419e84290422053c28a851d040210ba108c4fb060a)) (q (ReplayFast.packedGroup 6 0x80405b444780121eb221ec0030dc106ae001871e816f122c05b81aa88770d44256847d03b6153a21cc0030e8910d61e88281025d0f3e00483ce8863000c375442f80121ed2215c48f08ea06ea214c25307710d960048364884f00241ee4425879a05e60cb8178884704e4168441f84aa090220ec2cd0bfa10cc20e408d84a202320f2c1e50075107626f83f0882b03344bf4411840e0eca207c25304a220da204c7c306261f72200c41301be045a1ffc00d0f210fe6006877e87eb002443043f1821e02121f4c00d06bd0f9e08782da87cb027c0aa809a87c7026c04f8155017d08fe128823e87bb0d7c1e9435785d6127c14b8473081224b41ab81b887a71e6c1e7c0030dc90dfe00386d88533012408a8255014e00e414c85f2864b12e419281b883cb07940de435786fe0d5a1e5c14307990f1e128825310610d3e12a82b50682251a192c34f06490f16008877c85db1f5c008879885230bb417a829081d7128c07543bf8f3a0ef600186e6877311cc4a481bb8af206ea1afc00706bd0e960f183a4876f11b416443a5814e005a02fc06100bd077e0ee81de84f30a7c13c43a38566006a02dc05b0f4906a60cf81a90162184a1d0c19907950c9e0c88074863b0c74193439d8322064a1b8c30506e10e6e1e8812e872310cc06a84a701090dd617b81f503cd0dc6142820b04910d9e3c9836580061b720c9c193013d0d863d887b7042e1eba1afc0110db107be14281ef03ad039604280e508ad077e0ef86ea81f310cc22480f886bb1fa4008879e86a30ad40fd42db88b2118c07cc0f9010908fe088823f05b6121c496890b010e0d440de40f9814216e407c4359867a0cfc40b435382e60bca1a6c2cf00ed09de23a827686970d04268427789ae06ea13ac27705ea09d21a4c3fd06b10cee19f83410ffd0cbe1598347128d0cb60b282b712790c9e3c2825710090c7e01f896f00890c7612882530f15014619e8050836f0d0c0db4037867a00da18dc34109f90536188814c806b0c4c01a43198702155a12cc30f04b103ae1a080ea8603036426040bb871e093205cc0bb035202e2074c38301d10bfe06f837085fb0e3c08542f98626071a179c38f02110b260f181ba837f027404f80ad015606fa0c6c18d05ae087a163c2c905da0b1a16ec383075d0b6e0888431047d0b561a1836685a310341e242cb86120f6419942c381be026a15fc30907b20cd202ac05503f50ac61598910846f0cfc11b42a382860e2408383890286104c1e5815d013a0a8c1d283068547050c1c48413079625a415183e1065a0c1a153c27d0a6506ae0ea81d903b609ec0d5429d82ce04220e0c1c10463075c11881d8829b064404a814d07fd0a6e19e82968533105422b4271848225941f6425985ae0b6c0e5424583d60c2c19b423d819a020a00dc3fd003508de1fe8558843717940018616842b0e0c083421182b6054c04e420f856e090a106c2b70481082e153829f03ad07f616382c505c20a240ec41f7879e0f2c14383e083eb0bb417b8228835708fc4a681ba806b074c0d581c705aa00d20f9c2370b0612620f3c1d503b20a840fa41e5888a11d20f0c3130125070e0d7840305da0b4c1ef83f8838307d40eb415782ae02720dfc0dd00e906c6057830d0122030c2c041ad85d2065c14741ab814a0b9401a829f00ed02d616f80b4834f0ff41d041a1888e12120cdc2d500ed0606117822882f7083c17b820a82f30ba41f5415185c20b94126414f81b203cc04d40b5854202d20a6c155028f03c40bf8074826b0904222848e826309bc0258270825b0e3c124412b81be027a08bc36d06e212fc04d4105871a0422075c20103f103a6090810481cf0e3408340e385460f7206bc2e7032e0f1c147408f861a023a059c0b3027e0272009c01301d503160098552817b004c2b240b5802604c2052c013022d028e009841e80fb004c0c0407780260c0203ac013036101be293839c80db11cc25e401b874209044a484bc802f02f40dd40138036005c009864480cf09544a34065822617f202dc0030ddd00de24e84070a71005e033803700b6004e0098017084a108c17f82fd05f20bcc183838b070a0b0414983f503b2031c21e822880b70bfc17c820d0036039c214842505e6193c16281e10c5e01bc27785090a16143402d834d0a0e0314280403d89da140c02d84fe806f0bcc0d08072803f0a0426d401b8026006c03e80e700ee00dc01e82ff05f2004c00d807d0412007c20683e305e6019403682bf00ea1152032c037007a0bfc17c8013003601f4104801f06b610a421281ad03420f942d6836101c6152a01bc03d05fe0be4009801b00fa082400f840d002e10a4213833303b60f8c07382f301d200dc32f865300ea080422782bf0cb211cc159835d0b4d00de05a801b01d200f417f82f9002601f410480e70356069c032806d04020fa403a8467029a19d401b868f025a04442af406d885201b405180a50b4e03041b08548816b00f417f82f90026006c03e8209002e10a4213833303b6039c21282b301ae01d40a68689089e02d403640d7807a0bfc17c8013003601f410480170852109c19981db084a0fa4348806d037202d61f2847306ba16b2032c2f907c60bcc162403d884e10a400b801b066a06b400981ab007a02d403e806512061a3205bc4710426171a01ec01b01d2) (ReplayFast.packedGroup 6 0xc2c0e343a981b2151a0c5c167031505561ec837d06120ea40c483ae817302fc05c8155013d0a1e143807681ef0fcc47280f711a91226290884a87e70fcc087811110610fce252882a85c70fdc17183f285bf002444442c585be0a5417a82c4827f051409f80748233046408e8074889b076c01b41bb88e625240dd443b867a0a6c1b98550841b0adc226820c88070e340b98108833707ac0cd43eb861e157a015c0cd00550f861f0882510ce094c44343e1873a208c12b8860873b0954128882080331634274801909c107c63e8800910b103be13180ee82fb05f41ce80ed03e102d618580b484bb0a2412e8076873f149c1cf41f1842201d20cdc30b03ae07540f8830b03350b660eb840303a909be1c580b483930c3c13181c884470d1c2ae42218446088210ac2d904dd048e0918214879708d408f8109020e0c7c180807c832f0b7c162411781c2045c0cb809e84571ba436c834b0db5066606f8199087608d424483eb09de08ac1778143079616d42aa83e0891305cc0cc823501be10ec084811b060201d2225c83f00061c7221cc21d00a10ffe00883fe869b217419cc0090fad08d609e854e8433086411a81ca85c30a2c167c24d0492076411882e1059e082c03b413582fa04d2155c2ab07b5066e172819a859707ac244426987b20c241be833903a60b2a122c3d906fa0ebc16b83aa838f144428f81eb05ca071a0fcc3d10bdd077610e8345040607e207fc0ff020215ba0e3c1c7039208bc134403583aa075c1178034830f07740f187468083061c02041e181be10e40954195860a0d341264193860a03fc22540f381e6055403a417188260db20b0c30b128209140b084f90a2105360a68554828f05c403a4103812a024c0818193028d024604d809d03c20244009c1950025158642e858510e108861108076816b099405a41f1845e07c40e3455f8702098c05a415b8346056c035455d8566245a038c21900e102d605a82488437042c083839d02fa01d20a6c21b029902d610d80b48027086c009419b8436066a134c21b04d1012610d8048826b086c09a41bf843606fa01ac21b0069051e10d8146818b086c06240bd843602f2052c21b0149028e10d80a280ef086c03b4075843601d21a6c21b03b20b84118824906e20d3202ac347056601522adc30f0065156615a89348aaf0acc0fd4071868e01c2232c34108c90bf61c6817302150b260b982fc84d7031c06f856e8437086c00080090bd509a6134826b00ed01b6164806d073d15561c1857c8aa710341b1454f815a0272201c2e505250b76090831105b90f7e0d7840305760b5c29f40ed813a03b404f42e781b6026c079836e81770db4111828e80ff0f7c03f82e701750aa615282a9049105a60b481048a3b153c45b851d11dd153e19388f5057222e2193c2b505662302048c313012105361c181210299054e12f80ee826b054c193403b84aa04d401d406b807e010c16c806a8a9b0e0c084454b8f661fd415c88088a9315242a582b5056e23aa2a5c8ed057223a22a4c8b511660acc4584547829e0db22a0c54111562284159889e8a83237c15c82b711b914fe1c7824a8a6f22a420688a488770e241c6822a8317062c064416d82da05cc147414d829a0422077c381049501260ca80ef00e900e60248038816b02d40e44421840607ea1a8c42112d60d4205ac1cb016a092a199c0a101c90a7e1728228833707240e3829f033507b60f6858306650d261038348877b0d042b3434b80220d2c21d83bc891b037c095809b02aa05240cb811688ef03cc0f943bd80120ef221cc0d7022d0d2e1a58438875b25b417a806a83a309f40dac345042e0bac26d847703a206d41d643fb801a001c37843ed8272124207dc91d091a03ec1fd83ec8a67080c488452f801221d2291c0010df106ae0d58840839f0a5c26d890b039d148600888be8a3b0adc47845038a060d1c467417986fa0f640bc451b80021d5a28cc0010ea9145e1a382cc8a2b0d1c0a5450d80061bca285c0010f5112461a18490847f094411f444d889a018a284c0030e51141e07c845a8a0b000c1d84503868a0d0c461450184a210aa0ddc251037513fe08884e682970acc0a5860289fb000438c401f84a6007a27dc009110113be17383ea89db0cf447e44e781f20b32212c0010e2d0f26004889484ef000c378423f822208fc07c827b04ed0ce621283c885970f64165833901e61502261c13909851246497849105a1137e00180090dbd135e36b80090de913460008706875f0df41ec83ae899f0cfc44044cb84a2007a263c0010f8d06361d7818d0755069e08981a6879b0f3441d80050e050f3600780030e35004e108801282f30f341e4817903b10ec600486e882bb0ec41d4815d01c51306233879e897f214c00487c0897b225c004881689730e1c18343fb87f604341d844b18f3612b6000870c84e30ff419f8270894f236418688f2894b044c46d449988de1e4a24bc0010e1d123e000871088770d04100843a89130a2c0eb44798ea600043fd446f80021c121abc207019a0d5a236c0010e29119e00186e888c3081c3b4445d894614e20f2c20303c9116e1a282cc87e3029c1f844578682129220ec10f083903ae1008473122603ac0dc44298f72000439343e788520f9a22ac345043a245a227c34505d5112e1d383f2816f)))) (q (q (ReplayFast.packedGroup 6 0x1c8c111872481df15043d584551149021605a80db0086073c1e68085065e122407a848d06f2140c077892f123a0ffc1304085816a036c02181cf079a0de4085812d00b2140c10b810b06f2140c2148297125e24b448e8084825b22ac45488a3114e0d1c24e8407086e20e409c83af043602841618536816b036c07a8043079a0de409680b50912034c0a4c503035502d6096848903c204b40e783cd01b603d402180b501a7037c0d4812b07ca05240ce819101a6032205ac30b06f2140c05a83790a0624bc48e8261042a107410c83f884c3210427588bc816b107405a42158f7a1ee43db8361057502d61c080b508950786197812d8336073a06dc0db09a6036c0218379025a0784038c8bf11a6212c46280710f7507860d58347078506ae1ff8841064e22e2096c0db09120a6c0e7804301de0de406d812d079a10a41a0832f05d204cc0a081ab01be0f8c0a78214835706ac18c82830591036e14d8261079a010c06d816d80b20de40f083790a0605b20f0c8d3119a231411187ba82db07840b682eb1292000413f41e18f7a1e4422387b281b70f340e7804306f203bc13982e904f604cc1a081e10852036c164c32b0922126c464429b839e066c1b64043839e0f34021837904d60bdc1c284f506a6134c0188401068213fc276404384d60bdc0e783cd06f20d041bc804300620b22021c4d30a260d04021426b85ee073c1e6837909c612cc1c284f508020d04018842f04c213b408884f7053609aa27bc29b0f6d13b63dc88cb089e087448984650ef1138e1e681cf05ee0de41a080310336138c27f842889c70984021c031085210bc02180da835f06240d74327864e091a225c3f9104d0c66420881f1092213408a831884ff1cac38182810c11042e08581c8842f234408884e71151021627581110e06021442341f78ae2097405e407184fe01c20dac345036905561278154839f0ffc0fb41b5842e06d40e7823b122d07de0fb81aa8447087411144478566091a1c8c40b06db0ffc0d5435382860bf202cc1e1058604ac06f81d700b2035c1b642c989fe138a15dc11107210986223883c8327050409e80df058606b405d40f38576098206cc0df033d01fe4ad838b02e60d4c164816f03260e841d3807f01b203ca173c22105cd0cce1618333025510be21788468147028c064432b918e126c4654319842e0e420fbc1f708950b8e161836d06560c1a026c381009909ae004884881e70b8c079416d8e46000c42240db8a12212a062c95b0716036c164816f018a0c6413580f382da0b0a062c0db06a603fc164407783de0c240b78273018a054c14481d500ee08cc19b80b101e5098e226826289bf085c11143d587aa0fca26ec43308b50f0e460801110990cbe1e1889c83270d4c0c982fc8633036c4aa42c59236072a158c1db0589098e4a482c4832f0ac4287832e825b0e3c132812d12cd0576099821a81df098c18c80ef02ba065a021c38d008507260e4831889b3088c109857b0c1109f61a3827c858b075c13d860884fb09f4301412d858a04b2269c8ad002220f2268c1630713032c06442f9840624442dd83b283ef115c1bc4199813e0e240cc81f6806b00d417c43a182de03ca09fc13f00ea0e8404f44b38712050c08344858136027406a813305aa12cc2484119823215320e4c28b05120a14187826302ba072403b447789a601d21c8c34305aa0e44166440b870e0b821bcc84300061c8215fc09b06f20afa1e1c00d0f55054e15d815285ef0bdc3d5431b843a0c6a1d8c1e307850bde004883885a70b9403b428d87621c42143c19512b502961878263063202940e24273871e0b3a12cc3731001087e12c821e82bb0c3c1c0815d05a603ba117c3730aa507a617b82fb04e607260f481c5045e149202fc28d050d011602f8044821707ac0e4404382e6042c084856d0266010a1efc31312b505f6242817c8733002427e436f8a1a1ea2198c76900121dca02cc33108ed015e01e805700b102ae05580ad00e9008e0fc8575093500860008752803b007426c802109ed007600e802309b90ba61c78106851f0d0419f84ec82a30c140a8421586da0dbc174828e835b0c140b3839882d303640b380748087102c10d403f808600fc105821481e7046407340db87be06240b440d781ae06b205dc07505ce036c04d80f30175129e0a1812a835b06b40ec421984ca086223ac253056a25420bec4750779041e0be81068947236418988e7094e061c1e188ee887b1d1c00087e887830c444bd416d860a050c0b683998192028c084421b87a20f02108c0ed060a086c108810681cf05a4073813d00e9014604e809f014203540284395801221ba1c9c001087a1e5a00dc01b072614ec1cc854287270e5c1ca853c803714b429583930a51003e15982550035002e005800f09bd002e0058795000a1b62005c00b0012134222ec4310f41055e0af815680a301442518036833f027c1f283e3033e052214dc29b0bfa0c0c099809f013a0354050845d00a1157600086fe866704cc19945558012224a2a8c73300021f222a7c0010e15151e004885c8a430ad422a44f990ca000c39f44ef856a107a274c0030dc513861a084b4894b00244314495827e06fa1f9c11101090ebe1e88611092905f60be810a810b029c042413b868204ea158c347056109161848244838f) (q (ReplayFast.packedGroup 6 0x42e089839e820f0cf43fc410384a6059410640ff801221ea073c49f090204b42a5891081b30d1c1a288fe81a7028403b401587a20d1414b830306e60c8c00a8320818b000c3ae405181421132011c051004502f6004887c80ff0024387402380460efa03bc45908c6020c26880fc80a300240118496809b0aac19a403780122142011c09700160134011840b00fe002c03b804d0392008c2058037071e041c099827304f602f4116805110d20c6c44a405180a213f205ec00b0046102c01b838f020e04cc139827b001209dc2bf84910a19029609e814101ce01d40c480fe809b0134011800b04e60a2420580c4809b002c011838f020e04f40a0804d060201d408d816705e50146248845709f1013601b828f0016008c1c78107026609cc13d840b00ee01340218051022a029444d889505721152052c49b1126124444c4051809a00dc0058023071e041c099827304f6102c00482770936204c248881a806f008c0058273050a01dc01b80510742054c173405188160e3c0838273050a056409e814101ae01440d2811d03e60bcc0c180a904be0662028c40b017500de0058023071e041c09e814100ee00dc15680bd062a131423b403780460e3c00581070816064a011c02307160b84005802300ee029406980510fa2115c3e58091006a02f405081db006e1f4a028c0d301b2072422b81ef00a10366069834101b2115c1ef828704f61f8c3cc839b0fc1036606983410716020411c880f0f42203409c85fd00ca0a5c48580d90fba10240b640d986820b3c13d812f072e122a069c0d301b2040c04880350142076c004803708d9036608b812b09920b0a052c00b004601dc052810b01b207241a0815d0f261e641ab876082bb115c274410b81b20724081c009035903660b080d90682074c00181fc817b256c2b88195020602f206cc0d9033e0354004843908d903ae1a284fe81b3256c1b8819503ee0c52052c00b00ee03ac0e480a508ae1f72052c1c901b2129400480a481d701dc0f8834100ee002c06987c309fe2032011c40b001601dc075810b02c206141e0802280a3115c371402380a2206c40e87a9067604e41cd80230bfa09ec050810d032a024a028c05110320d1c02c83fd102a0a5c1b9843b095610141aa820109261f8a028c34700b2014409c80030dde086c20686ec80a31e943d18051081a05720c2c1d90de61bc428b84490db206140b2804283fb1b7427f86ee83b30ec40ec81c903df000c3cc41d980061ea43c987a5068e13fa0e9c79309fe1e92085c0eb00ee1172075c0010012002c03b80eb0002002410b871900b20d1c38a849f043a0dcc206845306c503ae03b8712814b0c6c446407780ee06c4005406f877601ba03bc317014a002c075838b08160b3c144816100ee0312075c0eb021606b622b81e081d70d94075810b0293002427440eb881603ac231800900061bc42758148833308841b5415f8286066204cc2350131015e030805682b7057c0ad419d833a06b20b4c0dd02d1040e12d825c81cf05bc07340998422040a026c04d014a02640f881d303920d1c021816501a61f0c494880c81a70024250409983de029402680d303e2076414581d304f607f43d0888d111e026410e84b705a907f6004880f07da202a0ecc1d9046208a417781c083df029402680d303fa0a2c0f88215042607bc0e942158256035c17f41fd832a12e402c41ef8256010c099816508a210b2069c551014b013400581ef0596034c05241ef8086034c0f741f5801211ba0f7c1ef03ea0e1c1b782b902c205940fe87a707de1e8a0fac2e108ae07d20fec57f07de09da0fac7cb0fc61e6426187e481a7102c06941ef83de0e1c1cc82b903ea05820f7c2e1027607bc004831b112d07be15c81ef03eb0594004846d07de10920f7c0090636216a09dc0090a9d01360268551071e102c174813b0327064c183413b85d204cc139840b04f6074c04c8009101e12444054099911a1244447404d8016102c17480d7009a029409d404d85d207bc2058273071e013410a809882770ba4099827304f6102c021813b045a1434174813304e609ec205857f092209da09dc2e9026609cc13d840b001204ec0ea821303ea07f429f824f046612f44358201091624340964233885a11fc23e84371216122c43282d110d104ee139827b05d204cc004840b03b613f415c813b10ca1244434422d8f521e8c24887a683a722440048810813308b40e982e306d20262116c1d506d60ca4183422789d21e6210cc3650931085e38b80010f4d08561ed856b0bb5078629a870a82c30e4c37080090e110296288851f051207d40c08229046602940b04085868202144a341cf821e094c1d241ab896a010a0d4c34505f105d619e875082db20041378786829314c4377412d843a11ea08ac7a10f4e126c3d2410b871613d2079c2af08a903be1c580f281b708cc11340b9819a081c116403b822a00ea022c24f0476011204bc0970015021612782c480e30e24041404386da0a6c0388043079a12cc04280df058604ac0a280b9034a03c405ac17501910216021808505360de405a842f0216140c3de87b70f661b6c2278297014e252418182b10a7102d6021808501de0de2042c39100e3010c1e6837901b602d4042812d00e203d406c8148825b010c04280b502da0f32085c0010e56) (ReplayFast.packedGroup 6 0x1641ac8041003d01660188016808303f4123401f8056000c00b87e709661ff414080310ffe007c06f82c302560f9402180a10282035c10783a9090e01d4496816700e1007e3ff82810ff20d6400f84910c461e0c09981230ff500c6259838d05fa05cc02f82ad020a15bc1d380408057003401880590006005c015805f001212cc43b889b068e00a43ba403180b2005c004803080b3003400180170056017c004804510da21e428e83470a661dba022c05f01be0ed40d9809b013e035c1f280a102820ea403a8167033a062c0648119060e032c0418433008a0f842154031896621fa015c0090006125c18d846c804f12cc3d3400387d200ac1e9802b0006009c3ed801700be1f9428a87d8804f01dc00b84b30215000e0158227002e12cc013802b0062130400b84b300061e8c3d487a10db218a405382630f39000e1ac8277050224bc4a1800304861bcc15986e6806300c41134045827a040418f402b80c200ac0228017094e01640cd813a8057018400b84b30056009c1fa8045005601fc013c51f03d6144401382e503020574149402b802e12cc015407f80122194435822310bd00ae022802b05be0364004887b093a220c442888b043a0f5c117402b808a00ac004889510fe088c44d402b808a0a3c0158009112e052c43e402b80120b34219844300561214050823d04461dc2015c7770e3200ac4404045802e017c0224077802e017e0b780df02e60b0c0518402808b04ec018c031002e12cc020c38d02e60bf42b7814103860624082403b8682041a012c803102602343ef4017804a0d7c00b4025801a005e10c8017004a0f4a01bc12d11ed0096030801782c200940208017006e00ec1b780e7016a0f9c3fc8783025601fc1998043026611041dc810d02ca0114196403b81ce066c3ec4037816a00dc073804306961e7201bc0e70fb21fe402c83330ab604443fd4017806e02141b7834306b602d403b8309007602cc1be83d902f209a40f6805f03aa0afc12281db014202c4086801702aa04fa01dc0b50686039c3fe849d086e00ec3ce4077847e06cc03b80290ed502160428036816b008c05a87f4810b02141a180e70fb2071c20e8782810b039c3ff40378046039c3fa87ff0dce1fdc1a184ff083a24bc3fd8783010a00dc3ec408586860c3c136804302ca0adc07d83ef06fa1ff201bc33f006d01fe06f812b058604cc06940418002039c03f403b8502108a01cc0010eb500de05381e305d60b3414b847308660c0c19240278046071c18585110a3e07a414f402582c200942a2802302a6009c07887be804f008c0a9804309c200da012c0270046009401c819b006200ec07387830ff61fd437387f705321e7201dc0e70076000437d403b821e00c40008753066605b427f4039804a009c01d803901ce1e0a01cc10f008214c403b80b507ce0b6c3f087990836095401c86e280ef008c3fd87d9047e1fd2020c02301ce1b9c3ec87f5039e1fda01dc027004a00ec0878040807700ec020c00101ce1bea01dc001004600ec05a874c80770f9c19980f90e72116c39f40278b26009403b8041004e1fa43c087e700621fbc01d8042804f148c018852f004e010c01d839480ef0094020838b09ea0fac07b80770f021b943f387eb022a0ccc3f64077804e148c000810f0666141c3a4403b856a00ea020c34d004a01042c94061801212b2020c07700c20104021810f03ca094c21e406180820e2c03040778a461e02030c10f082a05f2012c061004a071c01880e7010a04cc23c81c7022201dc0728001014e1fda042c09d01da056c05f407782220ccc0b684e6804b0184012843d0082010c15a8077017202143f740b982220ccc07587ec80ef010c15a8077001221d4042c30f010901de021811106660024290887280c3009403b80610662164405c876100021b2a043c0010fcd01de01280770082021c066814881b7000c11540cd80121fd405cc34b04d5021e0f084970fea1b9c11f87fb0a621fdc0f180a7017101de0738061879e12c2012c025004601063f38027801221b2012c17501de0e2c0118027004a09944b3824900820af41548294804b05d403080df0716008c09582c30266028403b8473122600941de87d6804b244c20c8205019a0092013c0270046256c030841301be0bfc0b8815101b501861c5802300c21e6c439885d03ba080c23e890b037a093c079824a80c30e2c0118339001206a43f640278716259c1578341040a03340fd847d087e24b4013808700c20434493417582ea008c3b74175804600243b3416d868205d206cc0d911f60d0c47c415382a6235a026c04d066d057618782670389056615a808480c70ae421081a100c5054e05a88dc829f0944208414584aa069a097c94909b1047622280388217066c02c40fd856a010a078c3410355039e1a081ab016b008c25f80b50336042a05ac0b5000a008c2d940b5804611ac07e80f501ce037c161812b07c605140d2814f01e205c405a40fd80460474263810b023a008c07380df05860164018812b07c604cc07880c902c603f422f8001125a20041f9880481cf042c08e8001004620044018345022a0f543c28805061e09b41bd81cb03fe039a08ec0230519042e22b810a822b13741f8410b80461cec00087da80ab095408540298566080c0c7857500a90096012802908c9))) (q (q (ReplayFast.packedGroup 6 0x3600389770112009c1fd81cd008600344a1805b00360d72008c0070016000c18080df0256004404a81350191004600580df07ca000c18080d1002d002602682fb00460042003c03b003a0f7401f80030626002c06f80dd003e031c02a820100060c341898007055e00c423e890b037200240068560800f08040018313004e0c3418883050102001c01682910496093c16b81bd07ee11c42408079025a00dc47188bb0ef6021c417400784020c14126802f000e012a017c201009100b6182827b04f2092c00684a3078e120a00ec00b000600ec06180dd018e037c06a830d0626009c180801d005a00bc000873f08721cf2017c0230402002400084d70e2211d4381402d804600bc005401f860a002c0018301046a016403a401d86f20c4c188802304ea05ec186802d06ea013403482f100e60b0401e801f0da61bec3a9873904ae007200fc0230002007a01dc027060a000c005830107ca027c04d808b0192064403a80590076008c18880b1003e058c189800100ba1bdc3a187410a92017c39d403b860a000c005830107ca027c04d808b0192064403a80590162058c0998313004e0c34188803b00a60004046801e80a7014c37b873500ca1d02029c20100961c7c368874b00c61be2025c06d010900ee0018313061a00ec36987450e9e1ce4103806c807f00ec0418744804f002c04780270346055c03540278006023c044802701a2012c266805700a600fa047c003024e047c001800b021a06fc027c133009e058200bc01700e902260118056802f000c00b800a8007000c005408782ca018a029c05312d9018606780608033023400c405380a60a940eb401381120274009809a80ff0004391407d8602125203bc885000621bc4418051810e0144048406181a2125202bc05707b9017e12a827080bb0004004816109ae1c64365870302061c4202bc00d00c1015600685468093017c05a83c7030e23ca023c0010ea61cdc3a6870f00921c0412a8046809301dc140813902ee1bf2023c065008e012201ec057007a13c402e84f2800b001402a4041800a0102031c00500c501be002806e80f300142c44065800a019203bc005086901b600285dc80cf0014033405f800a0eca027c0050bf9012600284da808700144974035800a127a018c00503f5007e00f802f805e1304001831100b6094406d8005016e1e72017c0030626089a00fc35d000a000c188805b061a0c4c175847305da094411281df012d006e15383c480330f7401a8305008604241088141000608d4018801f06220c3403c805b062602e41e58011009e09d417a82fb026e012426280bb005e01f40bf820900360064113404980220bec0264043806a000c188805b061a0c4c00f80b901ea043408f8042806b000c018801f017208d407a807700b6017c086811f023600d4024804380861e7c36c87990f4e0e7403687a08087016c02188070de202cc3c6831d00fd012605785b500921602021c05b008620043ee840f0dd61e1c03fc11d0a01010e002805b073e24bc18e841707fa010a01ac005000600d4048819b03b6028403f827703f210c202fc0050006017c04880a1006a076c0cd803100ee016c00f807f011e07e413b408f80be066c22e407f800a1e9c0fc87a080bf001403f80cb000600c403b805b003e02e411380bf00be001404781bb0eda12bc1a440bf80b6118411b408f800a132a03fc09500050066008801903ae076c002831d0c29006613a805b0542089c18e83fd003a00643644011838213940084077803e08d41c18121011e01ec03b82dd031a0eac10582d7026101ee071807b03ad007e11a807f003d02e6018836e811f04840578581011e03042a6401f8172007a026c37503ce08a417782d303810126024804c8173050c2da40b5800a2462059c0030fc6007c3e540ad800a0a5a053c00505d5028e0028944812f001437287d7076e1faa046c02307b9021e01a80028077001c043401781c2160408b4005811a000400280a3002e025c053808d000200ea053c0df060206c41f28117016201d406880c8812f023400180050002028a002c005011b023400bc33b0012005a046c0a7012e028c004808c814f029c05980ad058605b2059c0a703620c0405880b3019203440b6811700e902ce06f816c816305ac0a340a7812e000c1a0872e81470d043e2408d86822152042c00d0dd5020e00686e680ff050c0748169013d01de189818d09990116159804480e30d1c2ab4037806e1fca02fc14f0ec1016608d829c804b00943db4045856e0de2021c7dd0fc216843f14041903a0e7c408402b867e149c0a240298566107a013c06b075a0c7a00fc23502bd004601182d88007000c1b381f50007007c008800300460dfc3cd401f8006008c2134011801a004200bc341099d004600180090002008c3864003800600443cf80110006119a008c009091e000e00f8017000600ac0088029004e09f43d44003802200a400f802b0006005c020804305461e9a021c1b50f45010600b805f03a21e8a014c02b0f3a0046008801f8056007c3cd8017096600ac00f87a7002e007c0148045000500a6015805906b2007c3ce814b0f51007e00b84b3003e00ac0018059067601043f8881d00521db2020c0030056007c02c804105020cec02184a906a2084c10182150ecd010601582770056) (ReplayFast.packedGroup 4 0x3c0108045001e001400884550aa9003e00280890006002c0d88007004e011400780950126034403080ab002a011c0338016802b050404c400f800a003400781af0029003e086800f002f009c00882230ab900560228089058e002c0018301036200441bb802700ce20d441983fd06e6174a002c00d0016000c18081b100220ddc0448007004e006402d800500fa018404a810d03120b1c00a80170f9a1e0c01587fe802f005c3de834f0f1d005e1d1801704aa1e2200bc2b307fa0e8c2e9825506e61e1a00ac2c71006202412c854b07fa174a002c05b003200740028015100e1e143e7880110120f44089806507fa01bc0db40158086250c00c801504aa00a402081130fa9005601a8481014e1e3c0cb84df025e01c410087d6801b02240088003001606c4003802712ee005c006801b003e016c00a80058ffa1fdc3e68783000a1fd200ac05b0086250c012802d100e1ba400a8800805b016c2ac877f0f761ed400287ac804b1da43af84ef0ec5007e0d88047043a000401a848108ca1b4436a84e10d99006e00e80bd003a006c28c8025003e20bc2708828803f155400f83c8804b0564457401f800a135200ec05b100620543e9880b000a1e2200dc0ad0086242c4a1801b0002009200dc7550e7e12ec37f40178016000c18080a505f9)) (q (ReplayFast.packedGroup 2 0x1dc007804312860904022850a801f1c540288712801b003c051800c801f008c282400d848216f402280c4800b000c0058001024a05340038301012a0434094807501ba013c04f40018112003400280010a3601fc07f808900220ae431c821d0a310006002800d0022003c27d803900021484395400f800a) (ReplayFast.packedGroup 1 0xc000800708d20012003c001000e00ca002c00300160004092800501a206c40088057039a008c03d80090026087c054824f001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15697 : (runProg 6 (evenMask 217) (s15697,get4 s15697 0) p15697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15697 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z7152 u71 71),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,(R u54 Z1930 54),Z3181,(R Z6052 u70 70)⟩,⟨⟨Z883,(R (R Z7376 u75 75) u101 101),Z883,Z883⟩,Z2205,Z3665,Z6524⟩,⟨Z1284,(R u112 Z2487 112),Z5213,(R Z6762 u68 68)⟩,⟨(R u96 Z1548 96),(R u113 Z2927 113),Z5724,(R Z7044 u71 71)⟩⟩,⟨⟨⟨Z263,(R Z7178 u75 75),Z263,Z263⟩,Z2009,(R u48 (R u32 Z3283 32) 48),(R Z6132 u71 71)⟩,⟨⟨Z989,(R Z7404 u77 77),Z989,Z989⟩,(R u112 Z2273 112),Z3771,Z6600⟩,⟨Z1342,(R (R Z2649 u50 50) u51 51),Z5412,(R (R (R Z6785 u68 68) u77 77) u101 101)⟩,⟨(R u96 Z1647 96),(R (R Z2971 u50 50) u57 57),Z5801,(R (R Z7062 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z7298 u75 75) u77 77),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3378,(R Z6268 u75 75)⟩,⟨⟨(R u85 Z1070 85),(R Z7460 u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R Z2343 u77 77) u101 101),Z3854,Z6696⟩,⟨Z1397,(R u54 (R u49 Z2687 49) 54),Z5505,(R Z6845 u68 68)⟩,⟨Z1750,(R (R Z3021 u51 51) u57 57),Z5832,(R Z7088 u71 71)⟩⟩,⟨⟨⟨Z671,(R Z7355 u75 75),Z671,Z671⟩,Z2169,Z3559,Z6400⟩,⟨⟨Z1192,Z7551,Z1192,Z1192⟩,(R u112 Z2429 112),Z4887,(R (R Z6737 u68 68) u71 71)⟩,⟨(R u96 Z1457 96),Z2796,Z5645,(R (R (R Z6885 u70 70) u71 71) u75 75)⟩,⟨Z1828,Z3104,Z5942,(R Z7134 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7157 u71 71),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,(R (R Z1971 u101 101) u118 118),(R Z3210 u118 118),(R Z6074 u70 70)⟩,⟨⟨Z920,(R Z7381 u75 75),Z920,Z920⟩,Z2226,Z3701,Z6544⟩,⟨(R (R Z1305 u73 73) u81 81),(R u113 Z2550 113),Z5280,(R (R Z6768 u68 68) u75 75)⟩,⟨(R u96 Z1558 96),(R u113 Z2934 113),Z5760,(R Z7049 u71 71)⟩⟩,⟨⟨⟨(R u3 Z307 3),(R Z7198 u77 77),(R u3 Z307 3),(R u3 Z307 3)⟩,(R (R Z2027 u71 71) u101 101),(R u112 (R u96 Z3310 96) 112),(R Z6156 u71 71)⟩,⟨⟨Z1015,(R Z7409 u77 77),Z1015,Z1015⟩,(R u112 Z2281 112),Z3794,(R Z6620 u101 101)⟩,⟨Z1351,Z2666,Z5436,(R (R Z6791 u68 68) u77 77)⟩,⟨(R u96 Z1652 96),Z2993,Z5809,(R (R Z7067 u71 71) u75 75)⟩⟩,⟨⟨⟨Z567,(R (R Z7303 u75 75) u77 77),Z567,Z567⟩,(R (R Z2133 u73 73) u97 97),Z3420,(R (R Z6320 u77 77) u101 101)⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z7478 u77 77),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R (R Z2347 u77 77) u101 101),Z3862,(R (R (R Z6713 u68 68) u70 70) u71 71)⟩,⟨(R Z1409 u75 75),(R u54 Z2736 54),Z5554,(R Z6852 u68 68)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z3046 u115 115),Z5848,(R Z7101 u71 71)⟩⟩,⟨⟨⟨(R (R Z719 u70 70) u77 77),(R Z7360 u75 75),(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,Z2177,Z3613,(R Z6420 u101 101)⟩,⟨⟨(R u32 Z1221 32),(R Z7741 u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2435 112),Z5040,(R (R Z6741 u68 68) u71 71)⟩,⟨Z1499,Z2823,Z5677,(R (R Z6894 u70 70) u71 71)⟩,⟨Z1845,Z3115,(R Z5964 u68 68),(R Z7138 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z7162 u71 71),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,(R (R Z1976 u70 70) u118 118),Z3229,(R Z6092 u70 70)⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7387 u75 75),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R Z2237 u75 75),Z3708,Z6564⟩,⟨Z1316,(R u113 Z2557 113),Z5312,(R (R Z6772 u68 68) u75 75)⟩,⟨(R u96 Z1599 96),Z2946,Z5784,(R (R (R Z7053 u71 71) u75 75) u77 77)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z7262,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,(R u112 Z2061 112),Z3326,Z6212⟩,⟨⟨Z1022,(R (R Z7445 u77 77) u101 101),Z1022,Z1022⟩,Z2303,Z3820,Z6640⟩,⟨Z1359,Z2673,Z5459,(R Z6811 u68 68)⟩,⟨(R u96 Z1658 96),Z2997,Z5814,(R (R (R Z7074 u71 71) u77 77) u101 101)⟩⟩,⟨⟨⟨(R Z614 u75 75),(R (R Z7312 u75 75) u101 101),(R Z614 u75 75),(R Z614 u75 75)⟩,Z2144,Z3449,Z6362⟩,⟨⟨(R u85 Z1126 85),(R Z7486 u77 77),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2376 112),Z3869,(R (R Z6722 u68 68) u70 70)⟩,⟨(R u32 Z1432 32),(R u54 Z2754 54),Z5586,(R (R Z6859 u68 68) u101 101)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3054,Z5863,(R Z7122 u71 71)⟩⟩,⟨⟨⟨(R (R Z773 u75 75) u77 77),(R Z7364 u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z2184,Z3635,Z6444⟩,⟨⟨(R u96 Z1238 96),(R Z7775 u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2474 112),Z5091,(R (R Z6746 u68 68) u71 71)⟩,⟨(R u85 Z1507 85),(R (R Z2839 u115 115) u117 117),Z5692,(R (R (R Z6924 u70 70) u75 75) u101 101)⟩,⟨Z1856,(R Z3152 u117 117),(R (R Z6000 u68 68) u101 101),(R Z7143 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7170 u71 71),Z159,Z159⟩,Z1990,Z3261,(R (R Z6108 u71 71) u75 75)⟩,⟨⟨Z967,(R Z7396 u75 75),Z967,Z967⟩,(R u48 Z2254 48),Z3762,Z6580⟩,⟨Z1337,Z2645,Z5388,(R (R Z6778 u68 68) u75 75)⟩,⟨(R u96 Z1607 96),Z2965,Z5792,(R (R Z7058 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7293 u75 75) u77 77),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z2083,Z3335,(R Z6252 u75 75)⟩,⟨⟨(R Z1038 u68 68),(R Z7454 u77 77),(R Z1038 u68 68),(R Z1038 u68 68)⟩,Z2315,Z3842,Z6664⟩,⟨Z1376,(R Z2678 u115 115),Z5480,(R (R Z6840 u68 68) u101 101)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3006,Z5823,(R (R Z7079 u71 71) u77 77)⟩⟩,⟨⟨⟨Z622,(R Z7347 u75 75),Z622,Z622⟩,Z2162,Z3495,Z6376⟩,⟨⟨(R u85 Z1175 85),Z7532,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2387 112),Z4761,(R (R (R Z6732 u68 68) u71 71) u75 75)⟩,⟨(R u96 Z1446 96),(R u54 (R Z2759 u50 50) 54),Z5624,(R Z6870 u68 68)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3080,Z5869,(R (R Z7129 u71 71) u101 101)⟩⟩,⟨⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7369 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2188,Z3656,(R Z6504 u101 101)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7799 u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2479 112),Z5164,(R Z6755 u68 68)⟩,⟨(R u32 Z1534 32),(R Z2890 u118 118),Z5706,(R (R Z6943 u70 70) u77 77)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z3157 u117 117),(R Z6036 u70 70),(R (R Z7148 u71 71) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z7154 u71 71),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,Z1931,(R Z3205 u118 118),(R Z6062 u70 70)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7377 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2209,Z3668,Z6528⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5217,(R (R (R Z6764 u68 68) u75 75) u77 77)⟩,⟨(R u96 Z1549 96),(R u113 Z2928 113),Z5743,(R (R Z7045 u71 71) u101 101)⟩⟩,⟨⟨⟨Z267,(R Z7181 u75 75),Z267,Z267⟩,Z2020,(R u112 (R u96 Z3300 96) 112),(R Z6136 u71 71)⟩,⟨⟨Z992,(R Z7405 u77 77),Z992,Z992⟩,(R u112 Z2274 112),Z3773,(R Z6604 u101 101)⟩,⟨Z1343,(R (R Z2650 u50 50) u51 51),Z5413,(R (R Z6786 u68 68) u77 77)⟩,⟨(R u96 Z1648 96),Z2982,Z5803,(R (R Z7064 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R Z7299 u75 75) u77 77) u101 101),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3380,(R Z6288 u75 75)⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R (R Z7467 u77 77) u101 101),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,(R Z2344 u77 77),Z3855,Z6700⟩,⟨Z1401,(R u49 Z2692 49),Z5506,(R Z6847 u68 68)⟩,⟨Z1752,(R (R Z3023 u51 51) u57 57),Z5833,(R Z7089 u71 71)⟩⟩,⟨⟨⟨Z676,(R Z7356 u75 75),Z676,Z676⟩,Z2170,Z3560,Z6408⟩,⟨⟨(R Z1199 u71 71),Z7701,(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u112 Z2430 112),Z4900,(R (R Z6738 u68 68) u71 71)⟩,⟨Z1466,(R Z2808 u51 51),Z5646,(R (R (R Z6886 u70 70) u71 71) u77 77)⟩,⟨Z1834,Z3105,(R (R Z5956 u68 68) u70 70),(R Z7135 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z7159 u71 71),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R (R (R Z1973 u70 70) u101 101) u118 118),Z3211,(R Z6076 u70 70)⟩,⟨⟨Z922,(R Z7382 u75 75),Z922,Z922⟩,Z2229,Z3703,Z6548⟩,⟨(R (R Z1306 u73 73) u81 81),(R u113 Z2551 113),Z5281,(R (R Z6769 u68 68) u75 75)⟩,⟨(R u96 Z1559 96),(R u113 Z2936 113),Z5766,(R Z7050 u71 71)⟩⟩,⟨⟨⟨Z354,Z7206,Z354,Z354⟩,(R Z2028 u71 71),Z3318,(R Z6160 u71 71)⟩,⟨⟨Z1016,(R Z7410 u77 77),Z1016,Z1016⟩,(R u112 Z2285 112),Z3810,(R Z6624 u101 101)⟩,⟨Z1353,Z2667,Z5440,(R (R Z6792 u68 68) u77 77)⟩,⟨(R u96 Z1654 96),Z2994,Z5811,(R (R Z7068 u71 71) u77 77)⟩⟩,⟨⟨⟨Z588,(R (R Z7305 u75 75) u77 77),Z588,Z588⟩,(R (R Z2134 u73 73) u97 97),Z3433,(R Z6324 u77 77)⟩,⟨⟨Z1095,(R Z7483 u77 77),Z1095,Z1095⟩,(R u48 Z2360 48),Z3863,(R (R (R Z6715 u68 68) u70 70) u75 75)⟩,⟨(R u32 Z1420 32),(R u54 Z2748 54),Z5557,(R Z6855 u68 68)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z3047 u115 115),Z5849,(R Z7118 u71 71)⟩⟩,⟨⟨⟨(R (R Z721 u70 70) u77 77),(R Z7361 u75 75),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,Z2180,Z3615,Z6428⟩,⟨⟨(R u96 Z1229 96),(R Z7747 u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2471 48),Z5053,(R (R Z6742 u68 68) u71 71)⟩,⟨(R u85 Z1501 85),(R (R Z2834 u115 115) u117 117),Z5679,(R (R Z6898 u70 70) u71 71)⟩,⟨Z1847,Z3121,(R (R Z5966 u68 68) u75 75),(R Z7139 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7167 u71 71),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1977,Z3248,(R Z6096 u70 70)⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7392 u75 75),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R Z2238 u75 75),Z3756,Z6568⟩,⟨Z1317,(R u113 Z2558 113),Z5362,(R (R Z6773 u68 68) u75 75)⟩,⟨(R u96 Z1600 96),Z2958,Z5785,(R (R Z7054 u71 71) u75 75)⟩⟩,⟨⟨⟨Z459,(R Z7266 u101 101),Z459,Z459⟩,(R u112 Z2064 112),Z3328,Z6220⟩,⟨⟨Z1024,(R Z7446 u77 77),Z1024,Z1024⟩,Z2312,Z3821,Z6644⟩,⟨Z1360,(R Z2675 u115 115),Z5473,(R Z6812 u68 68)⟩,⟨Z1712,Z2998,Z5815,(R (R Z7075 u71 71) u77 77)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),(R Z7313 u75 75),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,Z2145,Z3452,Z6364⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R Z7488 u77 77),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R u112 Z2377 112),Z3870,(R (R (R Z6723 u68 68) u70 70) u101 101)⟩,⟨(R u96 Z1440 96),(R u54 (R Z2755 u50 50) 54),Z5597,(R (R Z6860 u68 68) u101 101)⟩,⟨Z1796,Z3075,Z5864,(R Z7124 u71 71)⟩⟩,⟨⟨⟨(R (R Z774 u71 71) u77 77),(R Z7366 u75 75),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,Z2185,Z3639,Z6448⟩,⟨⟨(R u96 Z1245 96),Z7776,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2475 112),Z5097,(R (R Z6747 u68 68) u71 71)⟩,⟨(R u85 Z1510 85),(R u54 Z2841 54),Z5702,(R (R Z6925 u70 70) u75 75)⟩,⟨Z1865,(R Z3153 u117 117),(R Z6008 u68 68),(R Z7144 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7171 u71 71),Z161,Z161⟩,Z1991,Z3262,(R Z6116 u71 71)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7397 u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u48 Z2259 48),Z3765,Z6588⟩,⟨Z1338,Z2646,Z5389,(R (R Z6780 u68 68) u77 77)⟩,⟨(R u32 Z1642 32),(R (R Z2967 u50 50) u57 57),Z5793,(R (R Z7059 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7294 u75 75) u77 77),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z2084,Z3337,(R Z6256 u75 75)⟩,⟨⟨(R Z1039 u68 68),(R Z7457 u77 77),(R Z1039 u68 68),(R Z1039 u68 68)⟩,Z2327,Z3847,Z6668⟩,⟨Z1380,(R Z2679 u115 115),Z5491,(R Z6841 u68 68)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3009,Z5825,(R (R Z7080 u71 71) u77 77)⟩⟩,⟨⟨⟨Z628,(R Z7349 u75 75),Z628,Z628⟩,Z2164,Z3496,Z6380⟩,⟨⟨Z1181,Z7536,Z1181,Z1181⟩,(R u112 Z2388 112),Z4848,(R (R (R Z6733 u68 68) u71 71) u77 77)⟩,⟨(R u96 Z1450 96),Z2787,Z5628,(R Z6880 u68 68)⟩,⟨Z1818,Z3100,Z5870,(R Z7130 u71 71)⟩⟩,⟨⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7370 u75 75) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2189,Z3660,Z6508⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7802 u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2481 112),Z5189,(R (R Z6756 u68 68) u101 101)⟩,⟨(R u32 Z1535 32),(R Z2892 u118 118),Z5707,(R Z7005 u70 70)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3158,(R (R Z6040 u70 70) u75 75),(R (R Z7149 u71 71) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z7155 u71 71),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,(R u54 Z1934 54),(R Z3206 u118 118),(R Z6064 u70 70)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7379 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2217,Z3670,Z6536⟩,⟨(R Z1302 u81 81),(R u113 Z2508 113),Z5239,(R (R Z6765 u68 68) u75 75)⟩,⟨(R u96 Z1556 96),(R u113 Z2930 113),Z5752,(R Z7046 u71 71)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7185 u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R Z2024 u101 101),(R u112 (R u96 Z3306 96) 112),(R (R Z6140 u71 71) u101 101)⟩,⟨⟨Z993,(R Z7407 u77 77),Z993,Z993⟩,(R u112 Z2275 112),Z3774,(R Z6608 u101 101)⟩,⟨Z1348,(R (R Z2651 u50 50) u51 51),Z5414,(R (R Z6789 u68 68) u77 77)⟩,⟨(R u96 Z1649 96),Z2987,Z5806,(R (R Z7065 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z7300 u75 75) u77 77),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z2110,Z3417,(R Z6292 u75 75)⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),(R Z7472 u77 77),(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,(R (R Z2345 u77 77) u101 101),Z3859,Z6704⟩,⟨Z1404,(R u49 Z2693 49),Z5508,(R (R Z6848 u68 68) u101 101)⟩,⟨(R Z1759 u97 97),(R (R Z3025 u51 51) u57 57),Z5835,(R (R Z7099 u71 71) u101 101)⟩⟩,⟨⟨⟨Z694,(R Z7358 u75 75),Z694,Z694⟩,Z2171,Z3561,Z6412⟩,⟨⟨(R u32 Z1212 32),Z7702,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2432 112),Z5001,(R (R Z6739 u68 68) u71 71)⟩,⟨Z1485,(R Z2810 u51 51),Z5649,(R (R Z6891 u70 70) u71 71)⟩,⟨Z1839,Z3108,(R (R Z5958 u68 68) u71 71),(R Z7136 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7160 u71 71),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z3222,(R Z6080 u70 70)⟩,⟨⟨Z927,(R Z7384 u75 75),Z927,Z927⟩,Z2232,Z3704,Z6556⟩,⟨Z1307,(R u113 Z2552 113),Z5283,(R (R Z6770 u68 68) u75 75)⟩,⟨(R u96 Z1560 96),(R u113 Z2937 113),Z5772,(R Z7051 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u71 71),Z7239,(R (R (R Z400 u68 68) u70 70) u71 71),(R (R (R Z400 u68 68) u70 70) u71 71)⟩,(R u48 Z2047 48),Z3322,(R Z6164 u71 71)⟩,⟨⟨Z1017,(R Z7435 u77 77),Z1017,Z1017⟩,(R u112 Z2286 112),Z3813,(R Z6628 u101 101)⟩,⟨Z1355,Z2669,Z5441,(R Z6797 u68 68)⟩,⟨(R u96 Z1656 96),Z2995,Z5812,(R (R Z7071 u71 71) u77 77)⟩⟩,⟨⟨⟨Z590,(R (R Z7306 u75 75) u77 77),Z590,Z590⟩,(R (R Z2135 u73 73) u97 97),Z3445,(R Z6344 u77 77)⟩,⟨⟨(R u54 Z1114 54),(R Z7484 u77 77),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u48 Z2364 48),Z3866,(R (R (R Z6716 u68 68) u70 70) u77 77)⟩,⟨(R u32 Z1426 32),(R u54 Z2749 54),Z5558,(R (R Z6856 u68 68) u101 101)⟩,⟨Z1765,(R Z3049 u115 115),Z5853,(R (R Z7120 u71 71) u101 101)⟩⟩,⟨⟨⟨(R Z723 u70 70),(R (R Z7362 u75 75) u101 101),(R Z723 u70 70),(R Z723 u70 70)⟩,Z2182,Z3616,Z6436⟩,⟨⟨(R u96 Z1232 96),Z7753,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2472 112),Z5058,(R (R Z6744 u68 68) u71 71)⟩,⟨(R u85 Z1503 85),(R (R Z2835 u115 115) u117 117),Z5681,(R (R Z6899 u70 70) u71 71)⟩,⟨Z1850,(R Z3130 u57 57),(R Z5992 u68 68),(R Z7141 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),(R Z7168 u71 71),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1980,Z3259,(R Z6100 u70 70)⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7393 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R Z2240 u75 75),Z3760,(R Z6572 u101 101)⟩,⟨Z1327,(R Z2574 u118 118),Z5386,(R (R Z6775 u68 68) u75 75)⟩,⟨(R u96 Z1603 96),Z2959,Z5786,(R (R Z7055 u71 71) u75 75)⟩⟩,⟨⟨⟨Z471,(R Z7268 u101 101),Z471,Z471⟩,(R u112 Z2067 112),Z3331,(R Z6240 u75 75)⟩,⟨⟨(R Z1036 u68 68),(R Z7452 u77 77),(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z2313,Z3823,Z6648⟩,⟨Z1374,(R Z2676 u115 115),Z5476,(R Z6829 u68 68)⟩,⟨Z1723,Z2999,Z5816,(R (R Z7076 u71 71) u77 77)⟩⟩,⟨⟨⟨(R Z617 u68 68),(R (R Z7324 u75 75) u101 101),(R Z617 u68 68),(R Z617 u68 68)⟩,Z2146,Z3488,Z6368⟩,⟨⟨Z1148,Z7513,Z1148,Z1148⟩,(R u112 Z2385 112),Z3874,(R (R Z6724 u68 68) u70 70)⟩,⟨(R u96 Z1444 96),(R u54 (R Z2756 u50 50) 54),Z5622,(R Z6865 u68 68)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3077,Z5865,(R Z7127 u71 71)⟩⟩,⟨⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7367 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2186,Z3641,Z6496⟩,⟨⟨Z1254,Z7781,Z1254,Z1254⟩,(R u112 Z2477 112),Z5137,(R (R Z6748 u68 68) u75 75)⟩,⟨(R Z1515 u77 77),(R u54 Z2843 54),Z5704,(R (R Z6930 u70 70) u75 75)⟩,⟨(R Z1870 u68 68),(R Z3155 u117 117),(R Z6020 u68 68),(R (R Z7145 u71 71) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z7172 u71 71),Z261,Z261⟩,Z1993,Z3264,(R Z6120 u71 71)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7402 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u48 Z2261 48),Z3767,Z6592⟩,⟨Z1340,Z2647,Z5399,(R (R Z6783 u68 68) u77 77)⟩,⟨(R u96 Z1643 96),(R (R Z2968 u50 50) u57 57),Z5794,(R (R (R Z7060 u71 71) u75 75) u101 101)⟩⟩,⟨⟨⟨Z501,(R (R Z7296 u75 75) u77 77),Z501,Z501⟩,(R (R Z2105 u9 9) u33 33),Z3339,(R Z6260 u75 75)⟩,⟨⟨(R Z1040 u68 68),(R Z7458 u77 77),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2333,Z3848,Z6672⟩,⟨Z1388,(R u54 (R u49 Z2682 49) 54),Z5492,(R Z6842 u68 68)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3018,Z5827,(R (R Z7081 u71 71) u77 77)⟩⟩,⟨⟨⟨Z634,(R Z7353 u75 75),Z634,Z634⟩,Z2167,Z3515,Z6388⟩,⟨⟨(R u85 Z1185 85),(R Z7539 u101 101),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2409 48),Z4869,(R (R Z6734 u68 68) u71 71)⟩,⟨(R u96 Z1452 96),Z2789,Z5643,(R Z6883 u68 68)⟩,⟨Z1821,Z3101,Z5871,(R Z7131 u71 71)⟩⟩,⟨⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7373 u75 75) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2203,Z3661,Z6512⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7814 u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2482 112),Z5192,(R Z6758 u68 68)⟩,⟨(R u96 Z1546 96),(R u113 Z2921 113),Z5720,(R (R Z7037 u71 71) u75 75)⟩,⟨(R (R Z1897 u5 5) u33 33),(R u54 Z3163 54),(R (R Z6044 u70 70) u77 77),(R (R Z7150 u71 71) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z7156 u71 71),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,(R u54 Z1943 54),(R Z3208 u118 118),(R (R Z6072 u70 70) u101 101)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7380 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2223,Z3697,(R Z6540 u101 101)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z5259,(R (R Z6766 u68 68) u75 75)⟩,⟨(R u96 Z1557 96),(R u113 Z2933 113),Z5757,(R Z7047 u71 71)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7193 u77 77),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R Z2025 u71 71) u101 101),(R u112 (R u96 Z3309 96) 112),(R Z6148 u71 71)⟩,⟨⟨Z1005,(R Z7408 u77 77),Z1005,Z1005⟩,(R u112 Z2279 112),Z3793,(R Z6616 u101 101)⟩,⟨Z1350,(R (R Z2652 u50 50) u51 51),Z5415,(R (R Z6790 u68 68) u77 77)⟩,⟨(R u96 Z1651 96),Z2990,Z5807,(R (R Z7066 u71 71) u75 75)⟩⟩,⟨⟨⟨(R u3 Z532 3),(R (R Z7301 u75 75) u77 77),(R u3 Z532 3),(R u3 Z532 3)⟩,Z2115,Z3418,(R Z6316 u77 77)⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R Z7475 u77 77),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,(R (R Z2346 u77 77) u101 101),Z3860,Z6708⟩,⟨Z1408,(R u49 Z2698 49),Z5551,(R Z6849 u68 68)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3044,Z5836,(R Z7100 u71 71)⟩⟩,⟨⟨⟨Z697,(R Z7359 u75 75),Z697,Z697⟩,Z2176,Z3564,Z6416⟩,⟨⟨(R u32 Z1219 32),Z7734,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2433 112),Z5028,(R (R (R Z6740 u68 68) u71 71) u101 101)⟩,⟨(R u85 Z1497 85),(R Z2813 u51 51),Z5671,(R (R Z6892 u70 70) u71 71)⟩,⟨Z1844,Z3109,(R (R Z5960 u68 68) u71 71),(R (R Z7137 u71 71) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z7161 u71 71),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,(R (R (R Z1975 u70 70) u101 101) u118 118),Z3225,(R Z6088 u70 70)⟩,⟨⟨(R Z931 u81 81),(R Z7386 u75 75),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2236,Z3706,Z6560⟩,⟨Z1315,(R u113 Z2556 113),Z5309,(R (R (R Z6771 u68 68) u75 75) u101 101)⟩,⟨(R u32 Z1577 32),(R u113 Z2939 113),Z5779,(R Z7052 u71 71)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z7261,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,(R u112 Z2058 112),Z3324,(R Z6168 u71 71)⟩,⟨⟨Z1019,(R Z7440 u77 77),Z1019,Z1019⟩,Z2295,Z3816,Z6632⟩,⟨Z1356,Z2670,Z5453,(R (R Z6810 u68 68) u101 101)⟩,⟨(R u96 Z1657 96),Z2996,Z5813,(R (R Z7073 u71 71) u77 77)⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u75 75),(R Z7311 u75 75),(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,Z2136,Z3447,(R Z6348 u77 77)⟩,⟨⟨(R u85 Z1122 85),(R Z7485 u77 77),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2375 112),Z3868,(R (R Z6721 u68 68) u70 70)⟩,⟨(R u32 Z1431 32),(R u54 Z2750 54),Z5583,(R (R Z6857 u68 68) u101 101)⟩,⟨(R u3 Z1774 3),(R Z3051 u115 115),Z5860,(R Z7121 u71 71)⟩⟩,⟨⟨⟨Z735,(R Z7363 u75 75),Z735,Z735⟩,Z2183,Z3632,Z6440⟩,⟨⟨(R u96 Z1236 96),(R Z7769 u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2473 112),Z5064,(R (R Z6745 u68 68) u71 71)⟩,⟨Z1505,(R (R Z2836 u115 115) u117 117),Z5684,(R (R Z6923 u70 70) u75 75)⟩,⟨Z1852,(R Z3131 u57 57),(R Z5996 u68 68),(R Z7142 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7169 u71 71),Z158,Z158⟩,Z1989,Z3260,(R (R Z6106 u71 71) u75 75)⟩,⟨⟨Z936,(R Z7394 u75 75),Z936,Z936⟩,(R u48 Z2248 48),Z3761,Z6576⟩,⟨Z1333,Z2628,Z5387,(R (R Z6777 u68 68) u75 75)⟩,⟨(R u96 Z1605 96),Z2962,Z5789,(R (R Z7057 u71 71) u75 75)⟩⟩,⟨⟨⟨Z472,Z7280,Z472,Z472⟩,(R u112 Z2073 112),Z3333,(R Z6244 u75 75)⟩,⟨⟨Z1037,(R (R Z7453 u77 77) u101 101),Z1037,Z1037⟩,Z2314,Z3830,Z6660⟩,⟨Z1375,(R Z2677 u115 115),Z5478,(R (R Z6831 u68 68) u101 101)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3005,Z5819,(R (R Z7078 u71 71) u77 77)⟩⟩,⟨⟨⟨Z621,(R Z7325 u75 75),Z621,Z621⟩,Z2156,Z3493,(R Z6372 u101 101)⟩,⟨⟨Z1167,Z7515,Z1167,Z1167⟩,(R u112 Z2386 112),Z3875,(R (R Z6731 u68 68) u71 71)⟩,⟨(R u96 Z1445 96),(R u54 (R Z2757 u50 50) 54),Z5623,(R Z6868 u68 68)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3078,Z5866,(R Z7128 u71 71)⟩⟩,⟨⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7368 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2187,Z3649,Z6500⟩,⟨⟨Z1255,Z7793,Z1255,Z1255⟩,(R u112 Z2478 112),Z5158,(R Z6754 u68 68)⟩,⟨(R u32 Z1532 32),(R Z2888 u118 118),Z5705,(R (R Z6931 u70 70) u75 75)⟩,⟨(R Z1892 u33 33),(R Z3156 u117 117),(R Z6024 u68 68),(R (R Z7146 u71 71) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R Z7173 u75 75) u77 77),Z262,Z262⟩,Z1996,(R u48 (R u32 Z3280 32) 48),(R Z6130 u71 71)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7403 u77 77) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2269 112),Z3769,Z6596⟩,⟨Z1341,Z2648,Z5408,(R (R Z6784 u68 68) u77 77)⟩,⟨(R u96 Z1645 96),(R (R Z2970 u50 50) u57 57),Z5798,(R (R Z7061 u71 71) u75 75)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7297 u75 75) u77 77),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3372,(R (R Z6264 u75 75) u101 101)⟩,⟨⟨(R Z1041 u68 68),(R Z7459 u77 77),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R Z2342 u101 101),Z3852,Z6692⟩,⟨Z1395,(R u54 (R u49 Z2686 49) 54),Z5499,(R Z6844 u68 68)⟩,⟨Z1749,(R (R Z3020 u51 51) u57 57),Z5828,(R (R Z7087 u71 71) u101 101)⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7354 u75 75) u101 101),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2168,Z3553,Z6396⟩,⟨⟨(R u85 Z1187 85),(R Z7545 u101 101),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u112 Z2428 112),Z4875,(R (R Z6735 u68 68) u71 71)⟩,⟨(R u96 Z1456 96),Z2795,Z5644,(R (R Z6884 u70 70) u71 71)⟩,⟨Z1822,Z3103,Z5930,(R Z7133 u71 71)⟩⟩,⟨⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7375 u75 75) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2204,Z3663,Z6520⟩,⟨⟨Z1281,Z7829,Z1281,Z1281⟩,(R u112 Z2484 112),Z5211,(R Z6760 u68 68)⟩,⟨(R u96 Z1547 96),(R u113 Z2924 113),Z5723,(R (R Z7038 u71 71) u77 77)⟩,⟨Z1924,(R u54 Z3167 54),(R Z6048 u70 70),(R (R Z7151 u71 71) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15697 ok15697)
