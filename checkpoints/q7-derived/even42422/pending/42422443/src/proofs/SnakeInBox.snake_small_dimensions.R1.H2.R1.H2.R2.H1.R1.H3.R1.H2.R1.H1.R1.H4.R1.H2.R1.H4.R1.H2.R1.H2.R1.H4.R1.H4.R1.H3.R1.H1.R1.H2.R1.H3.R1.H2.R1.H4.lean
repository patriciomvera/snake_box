import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s33291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 7674692301558441803812) (lf 57349)) (node (lf 1053944579064430763) (lf 9298275989428408090648) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027399367) (lf 1112485875721568288) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735759) (lf 1153018270220419086) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82814444134824463330082835) (lf 3391859) (lf 7674692308155511570480) (lf 82814444134824463330082835)) (node (lf 62126769446953) (lf 9372080988917983051816) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 1062958375723958342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 7674611227969055965204) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832328853) (lf 1135002773273673774) (lf 990900775847395398) (lf 14832328853)) (node (lf 1515577) (lf 9298059838636526469184) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 8117261021547782684680) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445872513900345131196) (lf 738675007189975066) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078338083) (lf 9297870665461944008728) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592303) (lf 990890333439754248) (lf 4362592303) (lf 4362592303)) (node (lf 15504023753) (lf 8191345235418162102280) (lf 15504023753) (lf 15504023753)) (node (lf 3227907) (lf 6494019613846566944800) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 9445669804630327558180) (lf 4764803079)) (node (lf 11879686315) (lf 8265006123018195828766) (lf 11879686315) (lf 11879686315)) (node (lf 893021) (lf 891811143516471332) (lf 893021) (lf 893021)) (node (lf 70926084186161) (lf 999913472794427406) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136316053) (lf 3359103) (lf 8781587024572645507120) (lf 117110136316053)) (node (lf 132504104607917) (lf 8855337969871575646252) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287234073) (lf 120958292295768) (lf 53332287234073) (lf 53332287234073)) (node (lf 974935) (lf 846758099712180244) (lf 974935) (lf 974935))) (node (node (lf 18144022421519) (lf 1035930178541109306) (lf 8191345275000580702288) (lf 18144022421519)) (node (lf 16711622809) (lf 8412679177889687191624) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471084095537184) (lf 9445453616455050592264) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445881521099734106334) (lf 8117360110635189665818) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 810742502202319010) (lf 6862963498122637312024) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 17114325167) (lf 114361222430734) (lf 17114325167) (lf 17114325167)) (node (lf 16711753897) (lf 1062930883167813646) (lf 16711753897) (lf 16711753897)) (node (lf 3260687) (lf 8781442900588476366880) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152083657170950) (lf 3424599) (lf 7674638261661448142890) (lf 9740205152083657170950)) (node (lf 8707709976289488486564) (lf 9371720700947792756776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080978823360086160) (lf 990890335721455658) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175177937) (lf 1071986461069115406) (lf 16175177937) (lf 16175177937))) (node (node (lf 7895918115861830975622) (lf 1134990678645768216) (lf 7674737350748855124028) (lf 7895918115861830975622)) (node (lf 31339638464533) (lf 9150593962542034059310) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057749) (lf 1153057310131617900) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 8707800032884510294036) (lf 8523849851) (lf 8523849851))) (node (node (lf 1297071879269629976) (lf 1135017066924834888) (lf 1071986461069115480) (lf 1297071879269629976)) (node (lf 1548349) (lf 9150593984532266614870) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 8781415865796572561416) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 8707755000186771390490) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1384489) (lf 7896017195049270280216) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 1112473780288176148) (lf 141300197728417) (lf 141300197728417)) (node (lf 1941613) (lf 936836688792256526) (lf 1941613) (lf 1941613)) (node (lf 3178785) (lf 8117504229121800667168) (lf 3178785) (lf 3178785)))) (node (node (node (lf 148437156880390) (lf 3424615) (lf 8117504234619358806058) (lf 148437156880390)) (node (lf 131404458762415) (lf 9150422822457658785832) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916693) (lf 1071955129416925232) (lf 14295916693) (lf 14295916693)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278484) (lf 864783497096069160) (lf 1153024867290513468) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 9150548929844295155764) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 6051198663690790535176) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492573) (lf 6051252716781923729434) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15101075617) (lf 1135033559599251558) (lf 15101075617) (lf 15101075617)) (node (lf 139100906021045) (lf 806225706286743560) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 8781496930589865377800) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751809) (lf 9445723842328297963546) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11879653513) (lf 9150485864056349065240) (lf 11879653513) (lf 11879653513)) (node (lf 1468220762355195910) (lf 1112477079225761818) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1080994218402152620) (lf 1071946878649925646) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3244331) (lf 9445732852826087604256) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3391803) (lf 8707709969688055742500) (lf 286727)) (node (lf 26941055131685) (lf 9297915704756752678942) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 936847139521822752) (lf 114912455614601) (lf 114912455614601)) (node (lf 9372026984762366017742) (lf 990895278289027086) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 3408249) (lf 8707709976285125509168) (lf 1220629)) (node (lf 11216124835161333678124) (lf 8264925065921484406828) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526426882133) (lf 114357195964496) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 8781415872393642328084) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684894357) (lf 900818891184865332) (lf 8707854103567829532742) (lf 12684894357)) (node (lf 4362543145) (lf 8855446067257749012544) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 9445426594857286320136) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872510601273245884) (lf 9445471640749164757018) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 55528894308389) (lf 6862945483724127797272) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 1071955126732570632) (lf 4228341791) (lf 4228341791)) (node (lf 16711999689) (lf 8707863076682223829000) (lf 16711999689) (lf 16711999689)) (node (lf 3514795) (lf 765699903489130528) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 1071946878650351652) (lf 10134560903)) (node (lf 12684992683) (lf 8265105202209998159902) (lf 12684992683) (lf 12684992683)) (node (lf 14966972615) (lf 990890335318802468) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132323012656) (lf 120952453791758) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 2080579607) (lf 3473791) (lf 1062946276331159600) (lf 2080579607)) (node (lf 132504104607889) (lf 9298167914032467279916) (lf 132504104607889) (lf 132504104607889)) (node (lf 103972048106303450790821912) (lf 135805524607064) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023639) (lf 8781496937186935144468) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 1144016569598197818) (lf 8707863116264642429008) (lf 52228882915343)) (node (lf 34638576050203) (lf 8855446071655795523656) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 7674584199774221926408) (lf 123710025212065) (lf 123710025212065)) (node (lf 9408965512754617893054) (lf 9445525683944693301274) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682631073957) (lf 8412490000317058220056) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 35738221944865) (lf 120958292295694) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664419893416) (lf 738675003700232206) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3178773) (lf 8117414157129253093408) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92919001391241) (lf 3178845) (lf 7674692304856976687146) (lf 92919001391241)) (node (lf 26941189349391) (lf 9371729708147047514152) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 846775148047990832) (lf 5839167571) (lf 5839167571)) (node (lf 17248952497) (lf 7305604288900155785236) (lf 17248952497) (lf 17248952497))) (node (node (lf 48930482233365) (lf 810734804009386014) (lf 8707755018878469062716) (lf 48930482233365)) (node (lf 93091568025198314593337380) (lf 8264979113515059462196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853205) (lf 738665108095483912) (lf 14832853205) (lf 14832853205)) (node (lf 16980599019) (lf 1062930883168370708) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225560) (lf 1008923973939626070) (lf 8781650099156684619868) (lf 10625756967207516225560)) (node (lf 33539064504365) (lf 9372081014206750490710) (lf 33539064504365) (lf 33539064504365)) (node (lf 1053968771944571042) (lf 792708307113869320) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926621089889) (lf 8117504225823265783834) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10920724719606218145828) (lf 7379535382582227583000) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595545776) (lf 806241100255068180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68727060930605) (lf 1062937480237678606) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293473) (lf 9445669802431304302624) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11879456905) (lf 3195245) (lf 990885382684606506) (lf 11879456905)) (node (lf 1071961176731410602) (lf 7822284270745919422504) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1098999269653364884) (lf 135802303217724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023603) (lf 6272631656766815633428) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1144006673993547816) (lf 9445723861019995635772) (lf 1269787)) (node (lf 1515671) (lf 9298167918430513791028) (lf 1515671) (lf 1515671)) (node (lf 140202699612375) (lf 7305577260705321746440) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329235005) (lf 7305631313796454940698) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2885984291) (lf 1144046256412147824) (lf 2885984291) (lf 2885984291)) (node (lf 106115557138605) (lf 806232303356608520) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029808365639) (lf 8707754990291166740488) (lf 61029808365639) (lf 61029808365639)) (node (lf 141303956250849) (lf 9445795899922336022554) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 32438613270563) (lf 8265105198911463276568) (lf 32438613270563) (lf 32438613270563)) (node (lf 127008023044231) (lf 806241100657721370) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 93464394285070) (lf 1957999) (lf 1957999)) (node (lf 3457325) (lf 7305676355290286866468) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 8117459195324550135844) (lf 1335431)) (node (lf 59926403964965) (lf 9297933719155262193694) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646729) (lf 1112510064977739808) (lf 1646729) (lf 1646729)) (node (lf 9372026984762097385646) (lf 1153024867290284046) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182981059645284720658) (lf 3506553) (lf 8117459201921619902512) (lf 10182981059645284720658)) (node (lf 106114751783081) (lf 8264952087519248678956) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882121) (lf 999913478498795600) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549845) (lf 7674638249566820237332) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607393) (lf 1080962876280012852) (lf 8781650087062056714310) (lf 14832607393)) (node (lf 8120639513) (lf 9150666030031676768320) (lf 8120639513) (lf 8120639513)) (node (lf 53332555800609) (lf 6936696422425988169736) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138711704186634616894) (lf 8117333089037425393690) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274378863047984037892) (lf 8412471985918548705304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 98416625664014) (lf 12953575611) (lf 12953575611)) (node (lf 16175112393) (lf 720657306387382286) (lf 16175112393) (lf 16175112393)) (node (lf 3211529) (lf 9445498665645463912480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 8781641061171104284708) (lf 13356032135)) (node (lf 130304007577765) (lf 8855446048566051340318) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1112518861339328548) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 140746079010830) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671562903) (lf 810731505474502680) (lf 8707854091473201627184) (lf 10671562903)) (node (lf 434227) (lf 7379562416274619760686) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 1062970470351863900) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515480) (lf 8117459186528457113620) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 999887088878043286) (lf 1008911879311720512) (lf 9445795929609149972560) (lf 999887088878043286)) (node (lf 94905178124557991190806554) (lf 9371972920119112007752) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345474257) (lf 8781388844198808289288) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841377) (lf 8191201130125690634266) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912598055) (lf 6641611576436974796824) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 129749620252686) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 990876586591076366) (lf 16846266603) (lf 16846266603)) (node (lf 3293461) (lf 9445579730438756728864) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900803498022609030) (lf 3244383) (lf 8707709972986590625834) (lf 900803498022609030)) (node (lf 61026184060943) (lf 8264952085320225423400) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1112503468981616688) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 8707556838504631844884) (lf 1007733) (lf 1007733))) (node (node (lf 48932092911641) (lf 1008893187614048286) (lf 8117504244514963456060) (lf 48932092911641)) (node (lf 6936804533563976614036) (lf 9298023803242437673012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353237) (lf 936823494652575752) (lf 16980353237) (lf 16980353237)) (node (lf 17114816731) (lf 8707854076080038838292) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953329823) (lf 1035951069262037088) (lf 9445804943405474496604) (lf 12953329823)) (node (lf 68723839311925) (lf 9372063005305799114848) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789605) (lf 8781442887394336833544) (lf 15369789605) (lf 15369789605)) (node (lf 141304359002353) (lf 9445669799132769419290) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 92919941079177) (lf 9297996766251510611992) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602263833815416992) (lf 936847138716516372) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507057873069) (lf 792723697592205326) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227941) (lf 1071944679627096096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 14027202705) (lf 3285391) (lf 8707854088174666743850) (lf 14027202705)) (node (lf 26941189365801) (lf 9371810772940340330536) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 1062952878165819452) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 155035032051730) (lf 837765197866680366) (lf 9445795918614033694780) (lf 155035032051730)) (node (lf 1466519) (lf 9298023806540972556346) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 8191020976244990836744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768237) (lf 8191075029336124031002) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 6346391613663047041048) (lf 11208532131) (lf 11208532131)) (node (lf 16980123837) (lf 806241099449761800) (lf 16980123837) (lf 16980123837)) (node (lf 16040911075) (lf 8117504215927661133832) (lf 16040911075) (lf 16040911075)) (node (lf 9482770506747171700960) (lf 7305649331493499338784) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1342104577746755618) (lf 8486511163792654336024) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1035945575462789254) (lf 1112503467505221658) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438291503) (lf 846773490995822606) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244337) (lf 8707628904894762926116) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 8117504231320823922724) (lf 2483101701)) (node (lf 59927477755949) (lf 6862999530218191224862) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 1112519960582537248) (lf 1925339) (lf 1925339)) (node (lf 62129856946225) (lf 1062958370958917646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147925139) (lf 3375485) (lf 936845485422542896) (lf 12147925139)) (node (lf 132503030849681) (lf 8264979109117012951084) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526963769429) (lf 1071971072536854608) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443416757) (lf 8707655917696434176020) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282853200020) (lf 864793392700719162) (lf 999913472794493008) (lf 990895282853200020)) (node (lf 16711622837) (lf 9372062987713613070400) (lf 16711622837) (lf 16711622837)) (node (lf 70925010280529) (lf 8117288043145546956808) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358887647) (lf 6936768489915630878746) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229436579) (lf 9297915701458217795608) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 98418102239246) (lf 12819325103) (lf 12819325103)) (node (lf 15369576617) (lf 936830091722391566) (lf 15369576617) (lf 15369576617)) (node (lf 3326217) (lf 792721501253402656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 9445732855025110859812) (lf 9740061028098481635332)) (node (lf 12684992677) (lf 7084324435803647606824) (lf 12684992677) (lf 12684992677)) (node (lf 132505178546321) (lf 891811143919124522) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 1153042459476590606) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429642899) (lf 954846693550620696) (lf 9445732861622180626480) (lf 14429642899)) (node (lf 1466531) (lf 8855337970971087274030) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1153042462899437660) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259286072) (lf 9445624759837960749076) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1318945) (lf 1135012668878323776) (lf 1153042459476590680) (lf 1318945)) (node (lf 7010609527555859234970) (lf 9372062992111659581512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714698912) (lf 7674611221371986198536) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023808577) (lf 7674737332057157451802) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503515811) (lf 9371729699350954491928) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228420168508112928) (lf 130853897093134) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16040943787) (lf 765699900402040846) (lf 16040943787) (lf 16040943787)) (node (lf 3244315) (lf 8707755003485306273824) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1417361) (lf 3375457) (lf 8117459198623085019178) (lf 1417361)) (node (lf 91277957943850287122137102) (lf 7084387486198430908456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 1112510066051481648) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 7305631310497920057364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094446217) (lf 1144001176435408926) (lf 990895278289256508) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418591) (lf 1062924286097997832) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 8781650059574266019860) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12953329817) (lf 1144037460319125600) (lf 12953329817) (lf 12953329817)) (node (lf 11658900736126696767532) (lf 9372081028500401651824) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2007269) (lf 846751502642413576) (lf 2007269) (lf 2007269)) (node (lf 141304358904001) (lf 1071941381092212762) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11879653541) (lf 9298023787849274884120) (lf 11879653541) (lf 11879653541)) (node (lf 1867976) (lf 1062930883168067604) (lf 1867976) (lf 1867976)) (node (lf 132507057823917) (lf 90165859352590) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457321) (lf 8781641058972081029152) (lf 3457321) (lf 3457321)))) (node (node (node (lf 114910844690577) (lf 3441009) (lf 8781650071668893925418) (lf 114910844690577)) (node (lf 62125695688745) (lf 8855401018067335692328) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 1153057306910392380) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 1008901983707070510) (lf 8191291226307494019142) (lf 14698373275)) (node (lf 1368215) (lf 7896107289032050409536) (lf 1368215) (lf 1368215)) (node (lf 53332690051161) (lf 6272586614173472079880) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224653501) (lf 6493992588950267789338) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235113123) (lf 7084261376612771282968) (lf 15235113123) (lf 15235113123)) (node (lf 16980091053) (lf 936847137911209992) (lf 16980091053) (lf 16980091053)) (node (lf 131407143297191) (lf 990866690986934280) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770504547611443392) (lf 8191093047033168429088) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 129205167038635) (lf 9371954879332323426328) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964745) (lf 1071955127940530202) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584177088541540398) (lf 990888681219162126) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3424565) (lf 792723700276658212) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 846766895805202468) (lf 155653)) (node (lf 1053944578930204834) (lf 6862945487022662680606) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1646791) (lf 846775146974248992) (lf 1646791) (lf 1646791)) (node (lf 140203907735727) (lf 891816085010481166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 3539315) (lf 846773492874969136) (lf 14161207443)) (node (lf 11215908654132681343016) (lf 6862972516317008347180) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553853078) (lf 1071965574978715718) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 765693306419363860) (lf 8389566517) (lf 8389566517))) (node (node (lf 1548443) (lf 1144009972528431150) (lf 1062958370959065158) (lf 1548443)) (node (lf 4362543157) (lf 9371846814931498893376) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329689) (lf 8191047997842755108872) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445872513900345000124) (lf 8117306067439661121562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 6346436649659320827928) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1112510063367127048) (lf 4362592287) (lf 4362592287)) (node (lf 15504023721) (lf 8707854069482969071624) (lf 15504023721) (lf 15504023721)) (node (lf 3260675) (lf 6936741471616401489952) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 990882084149723172) (lf 1543626759)) (node (lf 130304007577771) (lf 8855301933377975222302) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 936847139790258212) (lf 14027448519) (lf 14027448519)) (node (lf 62129722499121) (lf 1062963868517138446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295670933) (lf 3383707) (lf 9445669811227397324848) (lf 14295670933)) (node (lf 132503030833297) (lf 9371846803936382615596) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 120954265763928) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 8117414150532183326740) (lf 2040055) (lf 2040055))) (node (node (lf 34636831121423) (lf 1080966174814896186) (lf 8707854109065387671632) (lf 34636831121423)) (node (lf 9150449853405299277976) (lf 8855401035659521736776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 106390194929469984315408416) (lf 6493992579054663139336) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 9445881521099734106302) (lf 8191147086930162090010) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026915284316102818) (lf 7084324427007554584600) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325151) (lf 135803645329422) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664420122824) (lf 1071938082556772366) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3293455) (lf 9445525687243228184608) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170948) (lf 3178841) (lf 792726998811541546) (lf 9740205152083657170948)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 1062947929759514666) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177905) (lf 1153051255569743886) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 1143997877900525592) (lf 891816086218522684) (lf 1253401)) (node (lf 33538661720085) (lf 9298167915131978907694) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369941) (lf 1153052358504087662) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 8781587009179482718228) (lf 8389615675) (lf 8389615675))) (node (node (lf 1297089471455674392) (lf 1144024266179592264) (lf 1153051255569743960) (lf 1297089471455674392)) (node (lf 35738222026805) (lf 9298167937122211463254) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 6936768480020026228744) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 8781541976481743814682) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 26940786663461) (lf 8264952076524132401176) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115288670369) (lf 806232304161914900) (lf 106115288670369) (lf 106115288670369)) (node (lf 68727060930661) (lf 87966836064270) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211553) (lf 8191291205416773091360) (lf 3211553) (lf 3211553)))) (node (node (node (lf 148437157003279) (lf 3457383) (lf 8191291210914331230250) (lf 148437157003279)) (node (lf 855780697969082534) (lf 9297996775047603634216) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16443482325) (lf 1153019922709741616) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 8707583860102396117012) (lf 2007219) (lf 2007219))) (node (node (lf 828746454143238280) (lf 1008898685172187176) (lf 8191345264005464424508) (lf 828746454143238280)) (node (lf 1515699) (lf 9298122882434240004148) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 6272559592575707807752) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 6272613645666841002010) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677861009) (lf 1144040758854008934) (lf 106113677861009) (lf 106113677861009)) (node (lf 12685107373) (lf 1112470480947937288) (lf 12685107373) (lf 12685107373)) (node (lf 15906676901) (lf 9445579717244617195528) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686305) (lf 8707863086577828479002) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12416524425) (lf 9298059816646293913624) (lf 12416524425) (lf 12416524425)) (node (lf 1468229558448218118) (lf 806234503587856410) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1135039063399415980) (lf 1153011673150554126) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260715) (lf 8781713116566119088160) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 9445579732637779984420) (lf 286739)) (node (lf 33538393350187) (lf 6420241643651337650206) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512009) (lf 1112503467907874848) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762366017710) (lf 999902477677985806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29138736029715) (lf 3424633) (lf 9445579739234849751088) (lf 29138736029715)) (node (lf 11216124835161333661736) (lf 6862999537914772619308) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53332287348809) (lf 135803645395024) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114389) (lf 9445498659048394145812) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832378005) (lf 963869285968166964) (lf 8781641079862801956934) (lf 14832378005)) (node (lf 4362543129) (lf 9150593972437638709312) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 6051252706886319079432) (lf 70925010329633) (lf 70925010329633)) (node (lf 2089087) (lf 6494019610548032061466) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 7084306412609045069848) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 1153019920025387016) (lf 8523341883) (lf 8523341883)) (node (lf 16711999657) (lf 8781650052977196253192) (lf 16711999657) (lf 16711999657)) (node (lf 3547567) (lf 8117333092335960277024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1153011673150980132) (lf 11208302727)) (node (lf 130304812884139) (lf 8486466131094915432478) (lf 130304812884139) (lf 130304812884139)) (node (lf 16040714439) (lf 1112510065246175268) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 122052099637262) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659603) (lf 711652313672171544) (lf 1071953475720118320) (lf 5838659603)) (node (lf 8855301943827497320616) (lf 7084360467899201519662) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 103972048137830297449857048) (lf 130853897093208) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 9445579723841686962196) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 900825488254632000) (lf 8781650092559614853200) (lf 52228882882575)) (node (lf 67623924883483) (lf 9150593976835685220424) (lf 67623924883483) (lf 67623924883483)) (node (lf 141302345490641) (lf 738665111585325064) (lf 141302345490641) (lf 141302345490641)) (node (lf 2105473) (lf 7674692296060883664922) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 70922862567473) (lf 135804450734094) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117024664285675688) (lf 792718200033984526) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3195157) (lf 8191201133424225517600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110511187435657) (lf 3195229) (lf 846770194340085802) (lf 110511187435657)) (node (lf 61026184060971) (lf 6862999535715749363752) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839151123) (lf 1112492473865175088) (lf 5839151123) (lf 5839151123)) (node (lf 16174948529) (lf 7674539170375017906196) (lf 16174948529) (lf 16174948529))) (node (node (lf 48929945329673) (lf 837756401773658142) (lf 8781541995173441486908) (lf 48929945329673)) (node (lf 93091568025198314593337364) (lf 9297996781644673400884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218709) (lf 765686706262360072) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 1071938082557329428) (lf 16980599003) (lf 16980599003))) (node (node (lf 1297089473536073752) (lf 1035945571703898198) (lf 9445732885811436437596) (lf 1297089473536073752)) (node (lf 68723570860085) (lf 9150666047623862812768) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 8117360100739585015816) (lf 1876069) (lf 1876069)) (node (lf 70926621089857) (lf 8191291202118238208026) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10920724715757726105608) (lf 8264979098121896673304) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9445602264933595545760) (lf 1112485874916261908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792429613) (lf 1071944679626637326) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326241) (lf 990879885126467616) (lf 3326241) (lf 3326241)))) (node (node (node (lf 14026940553) (lf 3342701) (lf 1062942977796276266) (lf 14026940553)) (node (lf 1071961176731410598) (lf 8265006128515753967656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 990895284127760444) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 6493992585651732906004) (lf 2056419) (lf 2056419))) (node (node (lf 1270046982769172498) (lf 783720902826508332) (lf 8707863105269526151228) (lf 1270046982769172498)) (node (lf 2023609) (lf 9150666023434607001652) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194702) (lf 7674512142180183867400) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 7674566195271317061658) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6644080675) (lf 1135043455203901560) (lf 6644080675) (lf 6644080675)) (node (lf 12953559221) (lf 1112477078017802248) (lf 12953559221) (lf 12953559221)) (node (lf 13208400242012121219110) (lf 8781541966586139164680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141303956250817) (lf 9445804907121590779930) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10994520702001000833058) (lf 8855401009271242670104) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1035945575865450695) (lf 1112485875318915098) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69826572574823) (lf 990885382684229646) (lf 69826572574823) (lf 69826572574823)) (node (lf 3522863) (lf 7674611236765148987428) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 8707755005684329529380) (lf 1335443)) (node (lf 59927477723179) (lf 8264925058224903012382) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027399305) (lf 1062947929088426016) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 936857579513495566) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 8707755012281399296048) (lf 83418980840614172431630340)) (node (lf 97318524493969) (lf 8855247897879028072492) (lf 97318524493969) (lf 97318524493969)) (node (lf 48934106505241) (lf 1112511167710609488) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549813) (lf 792714904183635988) (lf 16980549813) (lf 16980549813))) (node (node (lf 1548437) (lf 1116991673299042356) (lf 8781713137456840015942) (lf 1548437)) (node (lf 12953526453) (lf 9298239982621621616704) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 7305631303900850290696) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985967) (lf 8191120065332397817882) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88255274414894044026257412) (lf 8486258962213521129496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 98417028366350) (lf 12953575599) (lf 12953575599)) (node (lf 16175112361) (lf 738671705165299726) (lf 16175112361) (lf 16175112361)) (node (lf 3227913) (lf 6936768493214165762080) (lf 3227913) (lf 3227913)))) (node (node (node (lf 891803995751907463) (lf 3490121) (lf 9445723847825856102436) (lf 891803995751907463)) (node (lf 12685025453) (lf 6420241649148895789096) (lf 12685025453) (lf 12685025453)) (node (lf 1513271053890756680) (lf 1071955128611618852) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17248952559) (lf 999920069864292366) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893319) (lf 837753103238774808) (lf 8781641067768174051376) (lf 10268893319)) (node (lf 483379) (lf 8265006131814288850990) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 1112518865097424988) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 8191246162823429537812) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140627843104918) (lf 1035933477075992640) (lf 999920069864292440) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 9150666034429723279432) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890896033) (lf 6494019600652427411464) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841345) (lf 8707709964190497603610) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11342766243) (lf 7084333434206809341976) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241696) (lf 129754385448974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 1062934181702746126) (lf 15906726059) (lf 15906726059)) (node (lf 3490073) (lf 7674737335355692335136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294115631238) (lf 3277151) (lf 9445579735936314867754) (lf 900812294115631238)) (node (lf 61026049810447) (lf 8412526037910170271784) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698602707) (lf 98418102566960) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 8781343814799604269076) (lf 958563) (lf 958563))) (node (node (lf 84628054252200188107210772) (lf 1080950781652107294) (lf 8191291220809935880252) (lf 84628054252200188107210772)) (node (lf 9002857885867424759972) (lf 7896107282434980642868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520916) (lf 74772696383496) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816699) (lf 8781641052375011262484) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100813471) (lf 1080987065535823968) (lf 8781713150650979549278) (lf 15100813471)) (node (lf 68723839311917) (lf 9372081019704308629600) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 9445525674049088651272) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002337) (lf 990876586591584282) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11879653543) (lf 7379562404179991855128) (lf 11879653543) (lf 11879653543)) (node (lf 15369674953) (lf 1112503467102568468) (lf 15369674953) (lf 15369674953)) (node (lf 139104127639781) (lf 846766893925957646) (lf 139104127639781) (lf 139104127639781)) (node (lf 3260709) (lf 1153009474127724576) (lf 3260709) (lf 3260709)))) (node (node (node (lf 97317584773257) (lf 3309935) (lf 8781641064469639168042) (lf 97317584773257)) (node (lf 35737416622125) (lf 7896107275837910876200) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 1112518862949941308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 738671708655091732) (lf 1859763) (lf 1859763))) (node (node (lf 1270046982769172498) (lf 864786795630952494) (lf 9445804925813288452156) (lf 1270046982769172498)) (node (lf 1564839) (lf 9298059835337991585850) (lf 1564839) (lf 1564839)) (node (lf 9371954918370892693662) (lf 8707529810309797806088) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768221) (lf 8707583863400931000346) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11476967587) (lf 6420178589958019465240) (lf 11476967587) (lf 11476967587)) (node (lf 12685058221) (lf 846775145363636232) (lf 12685058221) (lf 12685058221)) (node (lf 15504007367) (lf 8191291192222633558024) (lf 15504007367) (lf 15504007367)) (node (lf 9482770506747171700928) (lf 7674584212968361459744) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1342104577880973346) (lf 8855446045267516456984) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1646665) (lf 990890334647713818) (lf 1646665) (lf 1646665)) (node (lf 1648386740367253606) (lf 891809487940616206) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 3260721) (lf 9445498667844487168036) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 2483200005) (lf 3375425) (lf 8191291207615796346916) (lf 2483200005)) (node (lf 59927477723173) (lf 7896017198347805163550) (lf 59927477723173) (lf 59927477723173)) (node (lf 15705260238) (lf 806237802793877540) (lf 15705260238) (lf 15705260238)) (node (lf 70926084202577) (lf 1071965570347876366) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136283283) (lf 3391869) (lf 8117504237917893689392) (lf 117110136283283)) (node (lf 106114751766697) (lf 9297996777246626889772) (lf 106114751766697) (lf 106114751766697)) (node (lf 48933972287513) (lf 1112519963803762768) (lf 48933972287513) (lf 48933972287513)) (node (lf 991351) (lf 8781442893991406600212) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 900822189719748666) (lf 1062963868517204048) (lf 1302559)) (node (lf 12953526425) (lf 9372081002112122585152) (lf 12953526425) (lf 12953526425)) (node (lf 53332287299617) (lf 8191075019440519381000) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358887615) (lf 7305703371390492999706) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413531813) (lf 9371702677753190219800) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 103366105989134) (lf 12819325087) (lf 12819325087)) (node (lf 16712081609) (lf 81369766199310) (lf 16712081609) (lf 16712081609)) (node (lf 3162383) (lf 8117360113933724549152) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143286557491204) (lf 3293521) (lf 8781713118765142343716) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 8264916056523206393896) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353681) (lf 936847140192911402) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 1062971565098647566) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546503) (lf 1008889889079164952) (lf 8781713125362212110384) (lf 10671546503)) (node (lf 1466515) (lf 9371846805035894243374) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 1153057309057876060) (lf 16846119067) (lf 16846119067)) (node (lf 17249018041) (lf 936830092259754004) (lf 17249018041) (lf 17249018041))) (node (node (lf 35736342749209) (lf 1144019868133081152) (lf 1062971565098647640) (lf 35736342749209)) (node (lf 9224227824150620029098) (lf 9372081006510169096264) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 765686709349597192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023743041) (lf 891797394520850458) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11745419399) (lf 6862999526919656341528) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 140749501890574) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442795) (lf 792721498568917006) (lf 15772442795) (lf 15772442795)) (node (lf 3277083) (lf 8781541979780278698016) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409168) (lf 3440993) (lf 8707755008982864412714) (lf 1409168)) (node (lf 97318524510375) (lf 7379535391378320605224) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076821) (lf 999897535378866224) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 7674566191972782178324) (lf 2023669) (lf 2023669))) (node (node (lf 101715631349897) (lf 783718703803252776) (lf 999902477678215228) (lf 101715631349897)) (node (lf 516153) (lf 8265105214304626065460) (lf 516153) (lf 516153)) (node (lf 1576312652513853470) (lf 1071931485486956552) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 2072701) (lf 9445732846229017837588) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 1117018061578109028) (lf 15100813465) (lf 15100813465)) (node (lf 11658900736126696718380) (lf 9372081032898448162936) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 16443547813) (lf 8117414143935113560072) (lf 16443547813) (lf 16443547813)) (node (lf 141304358772929) (lf 8191345245313766752282) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12416524453) (lf 7896107267041817853976) (lf 12416524453) (lf 12416524453)) (node (lf 1867988) (lf 1062947928283119636) (lf 1867988) (lf 1867988)) (node (lf 139104396091565) (lf 990882084149297166) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522857) (lf 9445723845626832846880) (lf 3522857) (lf 3522857)))) (node (node (node (lf 936845490254913672) (lf 3457393) (lf 8781713122063677227050) (lf 936845490254913672)) (node (lf 62126769446959) (lf 9298167911833444024360) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 936857586157355078) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 8781388850795878055956) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952621714) (lf 1035923581471342638) (lf 8707800060372300988486) (lf 981886983952621714)) (node (lf 2023591) (lf 8265042170506912530496) (lf 2023591) (lf 2023591)) (node (lf 53332690051153) (lf 6936669400828223897608) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527037) (lf 6936714446720102334490) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8338730055520019054755) (lf 7379409281792660979736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9298023808194401697964) (lf 1112503466297262088) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870067985174806694) (lf 999873890375893000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482761497348356702400) (lf 8707601881097975398432) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 102816082649251) (lf 9150611964845915668504) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933703852041) (lf 806234503990509600) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648386740300070958) (lf 999895880608120846) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3473717) (lf 8117360116132747804708) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 8117414159328276348964) (lf 286725)) (node (lf 1053944579064422562) (lf 7084306415907579953182) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13490512009) (lf 891811143248035872) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485287) (lf 936852081955274766) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 3252619) (lf 8117414165925346115632) (lf 14161240211)) (node (lf 91882494649641645491191848) (lf 7084333445201925619756) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798001593970114710) (lf 1153030368271532102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8117333085738890510356) (lf 7852564533) (lf 7852564533))) (node (node (lf 1810587) (lf 837768496401563700) (lf 1071965570348023878) (lf 1810587)) (node (lf 3825639465) (lf 8265105220901695832128) (lf 3825639465) (lf 3825639465)) (node (lf 53332690018337) (lf 8707556831907562078216) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513899808129212) (lf 8707601877799440515098) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528357437477) (lf 6420223625954293252120) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 1062947927477813256) (lf 8523358271) (lf 8523358271)) (node (lf 16175128777) (lf 8781641045777941495816) (lf 16175128777) (lf 16175128777)) (node (lf 3293443) (lf 7305676353091263610912) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 999889283538681892) (lf 2617368583)) (node (lf 11611234469) (lf 7896107270340352737310) (lf 11611234469) (lf 11611234469)) (node (lf 14966989007) (lf 98417297260580) (lf 14966989007) (lf 14966989007)) (node (lf 70926083956785) (lf 1071971067906097166) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 954862087250813074) (lf 3408255) (lf 990888681219489840) (lf 954862087250813074)) (node (lf 106114751733905) (lf 8265105209906579554348) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526426767385) (lf 135804450734168) (lf 66526426767385) (lf 66526426767385)) (node (lf 2089207) (lf 8191201126827155750932) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 1116994971833925690) (lf 8781641085360360095824) (lf 52229017165839)) (node (lf 1531963) (lf 9150548940839411433544) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 6936714436824497684488) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099733975230) (lf 8707655920994969059354) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682362613922) (lf 7379472332187444281368) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1581121) (lf 12013207566) (lf 1581121) (lf 1581121)) (node (lf 1117024664420122792) (lf 1153002877057400846) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3326223) (lf 7674692299359418548256) (lf 3326223) (lf 3326223)))) (node (node (node (lf 84122371432583) (lf 3227993) (lf 8117360119431282688042) (lf 84122371432583)) (node (lf 26941189349415) (lf 8264925063722461151272) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080987069898621072) (lf 1112518861741981738) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347153) (lf 6272586620770541846548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143619768329) (lf 774706006990356510) (lf 8117459208518689669180) (lf 18143619768329)) (node (lf 64325524299813) (lf 9371954891426951331886) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567320846489067604) (lf 666607512983814152) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 8523833403) (lf 9445669795834234535956) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516225560) (lf 1080980468466057300) (lf 1153052355081388120) (lf 10625756967207516225560)) (node (lf 35738222026797) (lf 9150621006130030886998) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 7305703361494888349704) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525313) (lf 9445624763136495632410) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 31339370061861) (lf 8855247886883911794712) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695665) (lf 1112477078823108628) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129722662957) (lf 990879885126008846) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244321) (lf 8707800039481580060704) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1215997190170861574) (lf 3539303) (lf 8707800044979138199594) (lf 1215997190170861574)) (node (lf 8781505959783715651750) (lf 9371783751342576058408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832803989) (lf 936852088599216188) (lf 14832803989) (lf 14832803989)) (node (lf 2023651) (lf 8781370836397368541204) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278472) (lf 1080956279210246184) (lf 8707854098070271393852) (lf 828750302635278472)) (node (lf 1564857) (lf 9371909858729212428340) (lf 1564857) (lf 1564857)) (node (lf 140202833862863) (lf 6493920521460625080328) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889361469) (lf 6493974574551758274586) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 1117024658647875696) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 806229004821676040) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 7674737322161552801800) (lf 16443547813) (lf 16443547813)) (node (lf 141304224686273) (lf 8781650062872800903194) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6789194545579406164104) (lf 9371846792941266337816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 1112479278249050138) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598572) (lf 891806189405683726) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309867) (lf 9445795903220870905888) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1161947396767268868) (lf 3178813) (lf 7674737337554715590692) (lf 1161947396767268868)) (node (lf 59926672416811) (lf 6862963501421172195358) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712329) (lf 98417028825120) (lf 1712329) (lf 1712329)) (node (lf 8855513644349823500462) (lf 1062952873400696846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 7674737344151785357360) (lf 10182836929063844724740)) (node (lf 97318524526761) (lf 7084360466799689891884) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 990906279244038224) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 6936768486617095995412) (lf 16712114357) (lf 16712114357))) (node (node (lf 1548449) (lf 1008905282241953844) (lf 9445723866517553774662) (lf 1548449)) (node (lf 8120705081) (lf 9298167925027583557696) (lf 8120705081) (lf 8120705081)) (node (lf 53332555800657) (lf 6272613635771236352008) (lf 53332555800657) (lf 53332555800657)) (node (lf 70927023726687) (lf 7674611231267590848538) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88253503491431971867082756) (lf 7379454317788934766616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 98416222961678) (lf 8523341871) (lf 8523341871)) (node (lf 15503794345) (lf 8781713103371979554824) (lf 15503794345) (lf 15503794345)) (node (lf 3383707) (lf 8707628902695739670560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 8191345250811324891172) (lf 13355786375)) (node (lf 15906218155) (lf 8855401012569777553438) (lf 15906218155) (lf 15906218155)) (node (lf 16040845519) (lf 1112511164757819428) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 129749620555790) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 756688309945958424) (lf 1153018270220746800) (lf 5838725143)) (node (lf 8855301943827497287824) (lf 7896017207143898185774) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967087323) (lf 140754065293400) (lf 14967087323) (lf 14967087323)) (node (lf 70926621122649) (lf 7674737328758622568468) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 122608365609119) (lf 954868683783176256) (lf 9445732879214366670928) (lf 122608365609119)) (node (lf 94905178124558541550665770) (lf 9298167929425630068808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025113761) (lf 8117306057544056471560) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023841401) (lf 846761398247063578) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3154452519) (lf 9150359763266782461976) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 122057803939854) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 936833390257324046) (lf 16040960235) (lf 16040960235)) (node (lf 3227925) (lf 8707709967489032486944) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261177481) (lf 3244381) (lf 8117414162626811232298) (lf 110512261177481)) (node (lf 61026184060967) (lf 7084360464600666636328) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 891811144321777712) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 693635712381304852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31338296188937) (lf 864777999537930270) (lf 9445624781828193304636) (lf 31338296188937)) (node (lf 93091568007182266614972436) (lf 7896071253637961613364) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101305045) (lf 792708304429236232) (lf 15101305045) (lf 15101305045)) (node (lf 16980598971) (lf 1153002877057957908) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805829785) (lf 1080981567977685078) (lf 8781713149551467921500) (lf 10805829785)) (node (lf 68723570860077) (lf 9298240000213807661152) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676963) (lf 8191147077034557440008) (lf 15906676963) (lf 15906676963)) (node (lf 70926620958785) (lf 8707800036183045177370) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10920724719606218145800) (lf 8486340027006813945880) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602264933595480224) (lf 846775146168942612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429788193594314358828) (lf 1153009474127265806) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178789) (lf 999887084515426336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11879587985) (lf 3162479) (lf 1071950177185234986) (lf 11879587985)) (node (lf 1071961176664260774) (lf 9150449844055423057960) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 1112510066856788028) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056403) (lf 6936714443421567451156) (lf 2056403) (lf 2056403))) (node (node (lf 155033153003538) (lf 864785696119324716) (lf 9445732868219250393148) (lf 155033153003538)) (node (lf 1564851) (lf 9298239976024551850036) (lf 1564851) (lf 1564851)) (node (lf 8265145767599913156766) (lf 666607517547266056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 720660608680460314) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2886000675) (lf 1144050654458658936) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472885) (lf 806234502379896840) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400238163494748198) (lf 9445624753240890982408) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141303956119745) (lf 6493992592248802672672) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1342097980676988962) (lf 9150548914451132366872) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 963883583378350214) (lf 846775146571595802) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129856897071) (lf 1062942977795899406) (lf 62129856897071) (lf 62129856897071)) (node (lf 3178801) (lf 765702102512386084) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 10872832134) (lf 3309885) (lf 8781541981979301953572) (lf 10872832134)) (node (lf 33538393350181) (lf 8855220868584682405918) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794255) (lf 1112518861070893088) (lf 1794255) (lf 1794255)) (node (lf 70926084202605) (lf 108857557303310) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981059645083369476) (lf 3187075) (lf 8781541988576371720240) (lf 10182981059645083369476)) (node (lf 132503030849705) (lf 9297969755648862617644) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882073) (lf 1062963873282097232) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547861) (lf 8117360107336654782484) (lf 16443547861) (lf 16443547861))) (node (node (lf 1810581) (lf 1135006071808557108) (lf 9445795924111591833670) (lf 1810581)) (node (lf 12416622761) (lf 9372026958916594040896) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 7674566185375712411656) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358985951) (lf 8707628899397204787226) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274414894044227608580) (lf 8855193843688383250456) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 98417296834574) (lf 12953575583) (lf 12953575583)) (node (lf 16711983305) (lf 792714901499052046) (lf 16711983305) (lf 16711983305)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8707863092075386617892) (lf 1122313)) (node (lf 130304812916909) (lf 6641602578033813061672) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353737) (lf 1153019921904435236) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 1062970465587003406) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 864774701003046936) (lf 9445723854422925869104) (lf 14429659287)) (node (lf 1482931) (lf 9298023799943902789678) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 1071977669606621276) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950812216) (lf 8707754996888236507156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581619609754) (lf 1080969473349779520) (lf 1062970465587003480) (lf 999903581619609754)) (node (lf 105015911211163) (lf 9298239987019668127816) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345375905) (lf 6936741458422261956616) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808625) (lf 8781496940485470027802) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745435815) (lf 8264925054926368129048) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288176160) (lf 129750358917134) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943843) (lf 1071941381091704846) (lf 16040943843) (lf 16040943843)) (node (lf 3162395) (lf 891800693055733792) (lf 3162395) (lf 3162395)))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 7674737340853250474026) (lf 900812294652502150)) (node (lf 61026049777679) (lf 9150395800859894513704) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 135801497911344) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091))) (node (node (lf 84628054252200188107210760) (lf 1116979578671136798) (lf 8707800054874742849596) (lf 84628054252200188107210760)) (node (lf 9002857885867424759956) (lf 8855337974269622157364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 990866690986328072) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 9445723839029763080212) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357598865) (lf 1117015862554853472) (lf 9445795937305731367006) (lf 88521357598865)) (node (lf 68723570810925) (lf 9298276037806919712880) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941733) (lf 7305757404690416893960) (lf 1941733) (lf 1941733)) (node (lf 141304359002305) (lf 999883785980543002) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11342766217) (lf 8265006119719660945432) (lf 11342766217) (lf 11342766217)) (node (lf 15302557896) (lf 98416223518740) (lf 15302557896) (lf 15302557896)) (node (lf 130307900350637) (lf 891802890870751246) (lf 130307900350637) (lf 130307900350637)) (node (lf 3309861) (lf 8191345248612301635616) (lf 3309861) (lf 3309861)))) (node (node (node (lf 114909770817673) (lf 3342703) (lf 9445723851124390985770) (lf 114909770817673)) (node (lf 62125695688749) (lf 8855337967672552390696) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 1071960077420576828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 8117306064141126238228) (lf 1728691) (lf 1728691))) (node (node (lf 12550660251) (lf 900815592649981998) (lf 936857580050448454) (lf 12550660251)) (node (lf 1564823) (lf 9371846811632964010042) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 8781316786604770230280) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719085) (lf 8781370839695903424538) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15235063971) (lf 6641539518842936737816) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 1112492471180820488) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040911047) (lf 8707800026287440527368) (lf 16040911047) (lf 16040911047)) (node (lf 9482770506747171569856) (lf 738678305724858400) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 102816082665643) (lf 9150593950447406153752) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 999897533902471194) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648379043718676526) (lf 936845484885409806) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1105927) (lf 3408193) (lf 8707800041680603316260) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8855247890182446678046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 761937) (lf 806241101328810020) (lf 761937) (lf 761937)) (node (lf 70926084202545) (lf 114355115524110) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12147957909) (lf 3416479) (lf 8191291214212866113584) (lf 12147957909)) (node (lf 97318390276241) (lf 8265006130714777223212) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426865689) (lf 1153035865829670992) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040503) (lf 9445525680646158417940) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454287) (lf 1008908580776837178) (lf 1071971067906162768) (lf 18144022454287)) (node (lf 16711688377) (lf 9371900862525073948744) (lf 16711688377) (lf 16711688377)) (node (lf 70925010280481) (lf 8707583853505326350344) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358756543) (lf 7674638252865355120666) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692598437) (lf 6420241640352802766872) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 108863664209934) (lf 17114325179) (lf 17114325179)) (node (lf 16712081577) (lf 990873288056143886) (lf 16712081577) (lf 16712081577)) (node (lf 3211535) (lf 8191147090228696973344) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9445795905419894161444) (lf 9740205152082650513412)) (node (lf 15906218149) (lf 9150359772062875484200) (lf 15906218149) (lf 15906218149)) (node (lf 1080987069898670280) (lf 936842188968034346) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 1071978764487606286) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429708439) (lf 1035911486843437080) (lf 9445795912016963928112) (lf 14429708439)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1071986465699643500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8117504222524730900500) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 1008916277358231624) (lf 1071978764487606360) (lf 53330676293663)) (node (lf 9224227824150620029082) (lf 8486511197877514797142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564843680) (lf 8117333079141820743688) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023611969) (lf 8117459189826991996954) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503581351) (lf 7084360455804573614104) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 140754065293326) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846250155) (lf 846764694902669326) (lf 16846250155) (lf 16846250155)) (node (lf 3293467) (lf 9445624766435030515744) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1215997190170861574) (lf 3490145) (lf 8781541985277836836906) (lf 1215997190170861574)) (node (lf 105015240155307) (lf 8264979106917989695528) (lf 105015240155307) (lf 105015240155307)) (node (lf 64327403610133) (lf 1062947930162167856) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056437) (lf 720657310145576980) (lf 2056437) (lf 2056437))) (node (node (lf 6789122479188201341064) (lf 810740301567524904) (lf 1062952873400926268) (lf 6789122479188201341064)) (node (lf 466967) (lf 8486466143189543338036) (lf 466967) (lf 466967)) (node (lf 1576329145255452702) (lf 1152996279987585032) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 68727732019261) (lf 8781713109969049321492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12953329809) (lf 1135032460087623780) (lf 12953329809) (lf 12953329809)) (node (lf 103916399665325) (lf 98415417606152) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876133) (lf 8191201120230085984264) (lf 1876133) (lf 1876133)) (node (lf 141304224751857) (lf 8707854079378573721626) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11342749833) (lf 8265042148516679974936) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 1112518860265586708) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 999889283538255886) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162411) (lf 8707863089876363362336) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204243) (lf 3482023) (lf 9445795908718429044778) (lf 1204243)) (node (lf 35737416605737) (lf 9150666016837537234984) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951430) (lf 1112503470458011718) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 9445471637450629873684) (lf 8121131109) (lf 8121131109))) (node (node (lf 1319067) (lf 1080959577745129518) (lf 8781587036667273412678) (lf 1319067)) (node (lf 2023575) (lf 8855337980866691924032) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 7674539163777948139528) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104127525053) (lf 7305649328194964455450) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 98415418212360) (lf 1564735) (lf 1564735)) (node (lf 16175128805) (lf 1062924286098604040) (lf 16175128805) (lf 16175128805)) (node (lf 3162371) (lf 8781388857392947822624) (lf 3162371) (lf 3162371))) (node (node (lf 837765199746654370) (lf 9150666008041444212760) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1477224663142154248) (lf 806237802525442080) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 140203907735787) (lf 1062946276330831886) (lf 140203907735787) (lf 140203907735787)) (node (lf 3522869) (lf 8707655926492527198244) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 8191201135623248773156) (lf 155655)) (node (lf 1417261) (lf 8855193846986918133790) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1112497970349654048) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485231) (lf 103359999082510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 8191201142220318539824) (lf 7748434236364146507923)) (node (lf 11216124826914795126824) (lf 7379481350381815316524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287348821) (lf 114361222496336) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980582645) (lf 8707628896098669903892) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319061) (lf 864790094165835828) (lf 8191345269503022563398) (lf 1319061)) (node (lf 8120639541) (lf 9150548936441364922432) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 8781343808202534502408) (lf 70925010329681) (lf 70925010329681)) (node (lf 9335178535360133824700) (lf 8781388854094412939290) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29139809902597) (lf 6641584554839210524696) (lf 29139809902597) (lf 29139809902597)) (node (lf 4228341807) (lf 1112518859460280328) (lf 4228341807) (lf 4228341807)) (node (lf 16175128745) (lf 9445723832432693313544) (lf 16175128745) (lf 16175128745)) (node (lf 3318163) (lf 7674611234566125731872) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 1062939679261392932) (lf 4764852231)) (node (lf 130303739125925) (lf 9371846796239801221150) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 135800692604964) (lf 16040730831) (lf 16040730831)) (node (lf 13577380161132323242032) (lf 1153035862406725646) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1237015) (lf 3441023) (lf 999895880608448560) (lf 1237015)) (node (lf 132503030800529) (lf 8855446056262632734764) (lf 132503030800529) (lf 132503030800529)) (node (lf 103971162662587912732344344) (lf 129754385449048) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023655) (lf 8707709960891962720276) (lf 2023655) (lf 2023655))) (node (node (lf 17044242358287) (lf 1135009370343440442) (lf 9445723872015111913552) (lf 17044242358287)) (node (lf 33539064422427) (lf 9371909869724328706120) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345490653) (lf 7305649318299359805448) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881518900173848766) (lf 8781442897289941483546) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026919682631049378) (lf 8264916047727113371672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738222010417) (lf 16576610318) (lf 35738222010417) (lf 35738222010417)) (node (lf 1080990369708572840) (lf 720660604922314766) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3391763) (lf 846764696781946912) (lf 3391763) (lf 3391763)))) (node (node (node (lf 92919001325703) (lf 3277145) (lf 9445525692740786323498) (lf 92919001325703)) (node (lf 34637904994347) (lf 9297942731852075089960) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728595) (lf 1071955129014272042) (lf 1728595) (lf 1728595)) (node (lf 17248952529) (lf 6493947549655459119124) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143619751945) (lf 783713206245113886) (lf 8191246184813662093372) (lf 18143619751945)) (node (lf 93089501971846011145191444) (lf 7084387492795500675124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709890978005) (lf 720650709317566472) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114833147) (lf 990873288056700948) (lf 17114833147) (lf 17114833147))) (node (node (lf 1297089473536073758) (lf 1135023663994601556) (lf 8707863122861712195676) (lf 1297089473536073758)) (node (lf 68723839311931) (lf 9150666042126304673878) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 7674638242969750470664) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 936833390794637338) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 26940786647049) (lf 7084387477402337886232) (lf 26940786647049) (lf 26940786647049)) (node (lf 7121298999747529801888) (lf 806237801720135700) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8389533805) (lf 999887084514967566) (lf 8389533805) (lf 8389533805)) (node (lf 3277089) (lf 8781587015776552484896) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10805715081) (lf 3178861) (lf 8781587021274110623786) (lf 10805715081)) (node (lf 1071953480082866342) (lf 7379562412976084877352) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443416725) (lf 1112503469786923068) (lf 16443416725) (lf 16443416725)) (node (lf 2023635) (lf 9445453623052120358932) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635262088) (lf 1134999474738790440) (lf 8781641074365243818044) (lf 828750302635262088)) (node (lf 1515687) (lf 8855446060660679245876) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 6936642379230459625480) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329366077) (lf 6936696432321592819738) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2617548835) (lf 1135039057157390448) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 1112473779482869768) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (node (lf 141304224555201) (lf 8781713113267584204826) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 118211393151111) (lf 806237802122788890) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399366828) (lf 936842186350477326) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3326251) (lf 9445804910420125663264) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3195197) (lf 891802892078989348) (lf 1204359)) (node (lf 33538124898341) (lf 7084324430306089467934) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399305) (lf 990890335050367008) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762365821102) (lf 1071960072789655566) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981044251920580612) (lf 3473785) (lf 891809489148756016) (lf 10182981044251920580612)) (node (lf 106114751783085) (lf 7379508371979579588652) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348761) (lf 1112510068198965328) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549861) (lf 7305703368091958116372) (lf 16980549861) (lf 16980549861))) (node (node (lf 1810593) (lf 1035926880006225972) (lf 8707863110767084290118) (lf 1810593)) (node (lf 8120639529) (lf 9371954901322555981888) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313305) (lf 6493974564656153624584) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138711704186634747966) (lf 765696604954247194) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88255274414894044227608610) (lf 8264898033328603856920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 135799618306062) (lf 8523341855) (lf 8523341855)) (node (lf 16712081637) (lf 9445795890026731372552) (lf 16712081637) (lf 16712081637)) (node (lf 3178761) (lf 8781415878990712094752) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 8707854084876131860516) (lf 13355901063)) (node (lf 11879686309) (lf 9371909846634584522782) (lf 11879686309) (lf 11879686309)) (node (lf 1071978771065200838) (lf 1062947929356861476) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507192107217) (lf 130849266401294) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 783709907710230552) (lf 8191345257408394657840) (lf 10268893331)) (node (lf 1466419) (lf 9297969756748374245422) (lf 1466419) (lf 1466419)) (node (lf 14832853203) (lf 999920075568562268) (lf 14832853203) (lf 14832853203)) (node (lf 70926620893241) (lf 891794095985967124) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 855771900802187414) (lf 963875883037933632) (lf 8781713142954398154832) (lf 855771900802187414)) (node (lf 94905178124558541550665754) (lf 9371954905720602493000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490593) (lf 8707601867903835865096) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841393) (lf 8117414153830718210074) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6912548903) (lf 9297933715856727310360) (lf 6912548903) (lf 6912548903)) (node (lf 70922862469153) (lf 135804584968206) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 84668301131790) (lf 15906726115) (lf 15906726115)) (node (lf 3277077) (lf 8781496943784004911136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 756688309946753158) (lf 3211615) (lf 8191201138921783656490) (lf 756688309946753158)) (node (lf 61027123601455) (lf 7379508369780556333096) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698586323) (lf 936847140595564592) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107209818288) (lf 8117261028144852451348) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48930482233353) (lf 900806796556959774) (lf 936852082492309564) (lf 48930482233353)) (node (lf 103916265447573) (lf 8265006135112823734324) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980386013) (lf 846751500762988552) (lf 16980386013) (lf 16980386013)) (node (lf 17114816747) (lf 8191345242015231868948) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805829777) (lf 1135024763506229334) (lf 9445795936206219739228) (lf 10805829777)) (node (lf 35738221977645) (lf 9298276029010826690656) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876195) (lf 8707655911099364409352) (lf 1876195) (lf 1876195)) (node (lf 141304359002361) (lf 8781587012478017601562) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10920724719606218129416) (lf 9150422813661565763608) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 9445602264933327044768) (lf 1112497969544347668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091627) (lf 765702099425329166) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195173) (lf 1062937480238137376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 14027071633) (lf 3211631) (lf 8191345254109859774506) (lf 14027071633)) (node (lf 1450033) (lf 9298023796645367906344) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1062952873400696883) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 7305649324896429572116) (lf 2056371) (lf 2056371))) (node (node (lf 155035032076315) (lf 810743600102408238) (lf 8781713131959281877052) (lf 155035032076315)) (node (lf 1466535) (lf 8265006138411358617658) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194654) (lf 8117233999950018412552) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658288700) (lf 8117288053041151606810) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6644129827) (lf 1144052853481914492) (lf 6644129827) (lf 6644129827)) (node (lf 12953559213) (lf 806237800914829320) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012120989734) (lf 936823495189987336) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 141303419248833) (lf 6936714450018637217824) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1342104577880981547) (lf 8412724187497681911832) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035941177416278150) (lf 936847139119169562) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826572574767) (lf 1153014971685486606) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211569) (lf 8117333094534983532580) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1409359877) (lf 3326269) (lf 936838888352776228) (lf 1409359877)) (node (lf 59926672416805) (lf 9371729702649489375262) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925327) (lf 1071955128343183392) (lf 1925327) (lf 1925327)) (node (lf 62129856946257) (lf 990900775847247886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645284720644) (lf 3219847) (lf 9445624775231123537968) (lf 10182981059645284720644)) (node (lf 106114751783057) (lf 7084387488397454164012) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332287332425) (lf 1112518864292118608) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547829) (lf 8191147083631627206676) (lf 16443547829) (lf 16443547829))) (node (node (lf 1810621) (lf 1144013271063314484) (lf 990906273405534288) (lf 1810621)) (node (lf 12416622745) (lf 9298276011418640646208) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 720650713075810312) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985919) (lf 8781415875692177211418) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 99517145063587) (lf 9150341748868272947224) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 98417699536910) (lf 17114341567) (lf 17114341567)) (node (lf 16711983273) (lf 891794094777597966) (lf 16711983273) (lf 16711983273)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 8781650068370359042084) (lf 40134926082057)) (node (lf 15906250925) (lf 6862963506918730334248) (lf 15906250925) (lf 15906250925)) (node (lf 123709085524113) (lf 806241101731463210) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194289) (lf 1071977664975962126) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546515) (lf 900803498022076440) (lf 8707863098672456384560) (lf 10671546515)) (node (lf 1532083) (lf 8265042160611307880494) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 1112519964609069148) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466033208) (lf 8781541973183208931348) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581619609750) (lf 1116998270368809024) (lf 1071977664975962200) (lf 999903581619609750)) (node (lf 138001260044443) (lf 9372026963314640552008) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564942032) (lf 7305676339897124077576) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808609) (lf 9445579727140221845530) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11342766215) (lf 9297942723055982067736) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268019740704) (lf 135805524606990) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846282987) (lf 738678302235164686) (lf 16846282987) (lf 16846282987)) (node (lf 3195163) (lf 8117459193125526880288) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900812294652559497) (lf 3342687) (lf 891806190613872682) (lf 900812294652559497)) (node (lf 91277957943850287122169894) (lf 9297969753449839362088) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 981902380739747986) (lf 990890336124108848) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 88520954929289) (lf 1134993977180651550) (lf 8781587031169715273788) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 9298059832039456702516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701855) (lf 999873890375286792) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 8707863083279293595668) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780625) (lf 1135030261064368224) (lf 9445804952201567518828) (lf 10805780625)) (node (lf 11658630518499585720364) (lf 9372063014101892137072) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15906676901) (lf 7674692286165279014920) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969569) (lf 1062934181703254042) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 97318121808009) (lf 8855301930079440338968) (lf 97318121808009) (lf 97318121808009)) (node (lf 1736904) (lf 990890334245060628) (lf 1736904) (lf 1736904)) (node (lf 139104396091621) (lf 936838887815544846) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424553) (lf 8707854082677108604960) (lf 3424553) (lf 3424553)))) (node (node (node (lf 114910844559497) (lf 3375473) (lf 8707863095373921501226) (lf 114910844559497)) (node (lf 35737416622121) (lf 9371846801737359360040) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 1153024870713393212) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 8191093040436098662420) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 963865987433283630) (lf 8117504250012521594950) (lf 12550627475)) (node (lf 2023615) (lf 9298167921729048674362) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 5903651732698609958920) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 9445453626350655242266) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476983971) (lf 6862900447727854010392) (lf 11476983971) (lf 11476983971)) (node (lf 16980091061) (lf 1112497968739041288) (lf 16980091061) (lf 16980091061)) (node (lf 15503777959) (lf 8781587002582412951560) (lf 15503777959) (lf 15503777959)) (node (lf 9482770506746634698944) (lf 8117306070738196004896) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 129204361732267) (lf 9298167903037351002136) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453641) (lf 1062947928685772826) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648386740367253550) (lf 96762929217550) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3391797) (lf 7674638258362913259556) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1006706695) (lf 3440961) (lf 8781587017975575740452) (lf 1006706695)) (node (lf 97318390292645) (lf 7896071241543333707806) (lf 97318390292645) (lf 97318390292645)) (node (lf 893009) (lf 846775147242684452) (lf 893009) (lf 893009)) (node (lf 62129856716849) (lf 990906273405468686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295441557) (lf 3539325) (lf 8707800048277673082928) (lf 14295441557)) (node (lf 132503030833321) (lf 9298023798844391161900) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769417) (lf 120952453791795) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 7674692292762348781588) (lf 974951) (lf 974951))) (node (node (lf 52229017165851) (lf 1026922979286351930) (lf 1153035862406791248) (lf 52229017165851)) (node (lf 12416524441) (lf 8265105225299742343240) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 8781370829800298774536) (lf 70925010214945) (lf 70925010214945)) (node (lf 140204578824415) (lf 792718202718519322) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229469349) (lf 6641602569237720039448) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 135802974158862) (lf 12819226783) (lf 12819226783)) (node (lf 16174882985) (lf 999880487445102606) (lf 16174882985) (lf 16174882985)) (node (lf 3244303) (lf 8707655924293503942688) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 7305703380186586021930) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 9297933724652820332584) (lf 15906349229) (lf 15906349229)) (node (lf 1008921229322158224) (lf 98417699913770) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248952557) (lf 1153043558988234766) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642887) (lf 1080947483117223960) (lf 9445804919216218685488) (lf 14429642887)) (node (lf 33538930286629) (lf 8855446057362144362542) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 1112519965682810988) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8191291198819703324692) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293657) (lf 1080973871396290632) (lf 1153043558988234840) (lf 53330676293657)) (node (lf 9224218816401005428890) (lf 8855446079352376918102) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214430625952) (lf 8707628889501600137224) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889590897) (lf 8191246166121964421146) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503515783) (lf 7379508360984463310872) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 806229005626982420) (lf 141300197744801) (lf 141300197744801)) (node (lf 9224444023324234498218) (lf 891800691847462926) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3326235) (lf 936836689329520672) (lf 3326235) (lf 3326235)))) (node (node (node (lf 148436083138566) (lf 3514795) (lf 936842186887659562) (lf 148436083138566)) (node (lf 131403519221931) (lf 8412553059507934543912) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832804051) (lf 1112518862144634928) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8117288049742616723476) (lf 2007267) (lf 2007267))) (node (node (lf 720660063086346376) (lf 837761899331797032) (lf 1071960072789884988) (lf 720660063086346376)) (node (lf 516119) (lf 8855401024664405458996) (lf 516119) (lf 516119)) (node (lf 123710025195735) (lf 5903624711100845686792) (lf 123710025195735) (lf 123710025195735)) (node (lf 68727731888189) (lf 9445795896623801139220) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15100813457) (lf 1117019161089736806) (lf 15100813457) (lf 15100813457)) (node (lf 12685107381) (lf 135798812950536) (lf 12685107381) (lf 12685107381)) (node (lf 16443613413) (lf 8707709954294892953608) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751841) (lf 8781641055673546145818) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12416589993) (lf 8855337958876459368472) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 806232304564568090) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135039063399416036) (lf 1062939679260966926) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195179) (lf 8781650066171335786528) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1812111379) (lf 3359091) (lf 7305757426680649449520) (lf 1812111379)) (node (lf 62126769446957) (lf 9298275998224501112872) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 990900781685899334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 6494019607249497178132) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269909) (lf 1116988374764159022) (lf 9445669823322025230406) (lf 1269909)) (node (lf 9076653869361316282518) (lf 9150485886046581620800) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 693629115311538184) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131228) (lf 7674584209669826576410) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29139809902627) (lf 8855148807692109463576) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592315) (lf 135798813556744) (lf 4362592315) (lf 4362592315)) (node (lf 16711999717) (lf 1071931485487562760) (lf 16711999717) (lf 16711999717)) (node (lf 3195139) (lf 9445471644047699640352) (lf 3195139) (lf 3195139))) (node (node (lf 1053937981860438178) (lf 9298239960631389061144) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1477229061188665352) (lf 806241101060374560) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 140203907735783) (lf 1071953475719790606) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359031) (lf 9445525689442251440164) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p33291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a635282688e431a94390433f856e0cfa394c6a50e511c8e352872286770adc19d47278d4a1c9a043c2bb010d0b5615a82d4837b1a9c0de457b8d4e15ea8aec68522b905ee15c817a88fb1aa423e44858d52121223fc6a908fd120e3548482a363089c8d84b458d362d12429c87110a54a66016840522f54a5e10f91aea52b07640d1529388c615962b283daa52310ac20d5277896249da439c85510e54a3e2a785590ced4a3638685f6a51300a4944528b87760984156528980560bfa943c017019600ea3ccc8190f314a160f08056a5071a3c38052818b72097c0ff527f8a62110a93ec0cf0a22052a939c02124e5220617086591102200293dc68f0e0d49e60638970a4ef12bc33b41e383c60bfa93ac7870f79201617088231009494e193891ca4531ddc91487788f6f225c3db47c7a4a61f1a2d5c5ab0b52150c2bd5273819e0fe401d5163856e458a368c6d10e4949c6067803aa3db14ac8f651d38d52474a19ec2b7067949be1938f8ca4db1b8c3758e3889031aa4240526b8dc61bac7ed5269a43205023dac7b5011e22543d4526787520a22932c22524c705cc1014861911a2182930c44d0ced497e2ae83daa4bb01644d5525b838e0a2a92cc0110345495e20891f6a4ab48fc33b525390e21e52928d251087610d44955251926a10dc57e524f8a0a033c0a1524d811e1eae3c88043912e1eaa020c04300020102925c40d23d5058e0b1831b24930bd41e3524788c6117c919524588be48d28eac6a923a920be446882ea48718d421e47ad910a1eb2920c9bd0696271a42dc88b10b521064468840a47f16ec20d523d8b7a16ec33b523b828248e63da88950f8148de41e87cb90321f2a91ac41b246716dc2da8676a4631b94884522f8752051a916c07f011948ae299843ea4531a1c38352278d9a0cea912c5b9044a46ba911c17303410d661938358901f225c407522194c60d0c52b521f881e47da90ec22500b5486e0b982250341204e4388812a43321c43e347dd8fba22543f6484b912e212a90bc5b9083548561938926a42706840d282250aa216fa907c4ad0e32483a908c4ad241f149c278520d8aba0f62905c5b90409482654f80591271481e35486a509e9481635486a509d51eee43887baa40700b420283eea40305cc0d151ff85760ae400a450da3fe143428d8fd4a3ff44cc28a8fcca3fb15d420183ee8feb21543fa51fba3f647f4280850d229547f68fd912709f244b28fdc5030a32143c89051f983c6036402a51f788ca0f5a8fac5b3083513ce0298051063e0382277c4f3082a13ba8f9c417083213b22fec6010bfa106a8f8c0b908fd46de352839d236d1c963528724a3df0ad404e831705a90ce615b8338a3db18e422141098222042423451eb8c8e10f28f4c4610ced479e2aa85dea3cb017c8e0c03b0f371e6c44a878e86730e6c19c46bd8d461af23c9c8850f2522868e088a090d3225c43451818d4646028f1c81d059547861909180a3bf027c070432f85660cba8eec2e905ca04ba451c8a31141476e09480eca3b305841e651d782ba0f328eac0bd23a7113424051d185f204ba8e7c829110a1e7a8e6c05f000e03b28e5c7a300c51fe644687f8900f228c403454d8a9a19da8e4c1350595471e31286210c3a44ba8e2c3a10c19175e34785d6907f15541ec47fda38220fa3c5c78b0ff90b2e15882caa3870ad41b683130d260b528e0c8a3110d1f6643e87d8a37f176c38251bd903e222e446888a85b30ad416c51bb8fb221f444751b9856a0c4c16a45d78bae1c0209ac7f7111104c609882f5026921fe349870290431e2c410486390fa218a3c6c78d10fe196240ec81d0fef22743fb51b78da61c923ffc78d0ffe0b823ebc88d0fad21ee43e887a8f671a5c16b47898f121eca169c2b505a50b5e15a82d6a36b1b0c196c2b3065946ce0c281c884d31b1c391426784ce0bcc13451b18b6646be0b981fe8f5f0c7c05a80e28b8b269c4f985c513dd1c2643887ae85a30ad416847058e12197438251ad856e1b3419f51ab8d5202d4226847e96af0adc19c4b558d221c1a1e8ca6d14d2126453540e78cba19b423440df81ce0ba406f43cd87a20b941e64b1196222d543998b56825b039409682fea3530f141de82fe940308f402d49ad935a0bd439349fb8d5217f420d845309d21b4423f82f50e4926b6352847f0cda1c822e5c9fb1402172c4d651a7912a1f728d2c22f00b5468e08e91a1804e017a3f2c44f0ced1e1e3c387e48fab21543ea519f896619da8cec42704d9466e42e81ec8fbf225c3ef5199803e01828cbc027232b09440305193a2de1f328c8c06110bb21743ef518f896e106a8c6c4250a75462e21386350881462603891878442016a8c2c0210079460e12581eca3031a1c35e517f845a016a8bec01122f707840294881913a2202412c895104945e63e788970f2145de2ba83eea2eb031c0a15173804e0182317c62f22e3109c220516f912a1e6a8b6c0d705fd45ae44a87b4a2d301748b3c7b710bb225c3ce47d1910a1f4216fc417087d0b7616e82df076511ce42f885c889311242395165885a18428b1c39d0da60cf28b0c31b02b203828afc383027a0eda0b1c31b02c603920dec1bd0af5457618182b103160d3c164515b83be074c17f4b458d3e1a845a2515986060d0c1d845418a8215aa358c69b0d61) (ReplayFast.packedGroup 6 0x1fc86780df24e60fe43c8878f00862094047845907ae0f6c2ca855d0b3240040e383e10912265a9afc11d112d4d369ab90c11aae3a7c702807f004207a47d280c7002e047495e934d00be40043ce879f00861e4c046817f00714ac674f81e91f4a4ac421584291c0a435c8698125219e0324282935b1aae4d64840825102864d769978062a6b7007c99a535980d24a62958d2b126af04147955355882248329a7c55d03494ac68608e9f03d23e9403f934f1aae433c06492b1210210441eb845926aa1ea4047920d003640029aac1e91f4a45bc8b5934121a6223470252b19d3e4d3c6ab807f00d2469402d9001040e088400d904902d238140f48fa5004e04743c092bb0f72094c9a092b121ad4d4e40087b8a57b009c08e877f25794d463dd800ca69f00840f48fa5002e4c5c0f48fa50f1e45bc9958e04a69b07a47d280c7002e01fc1178e05023a017c3ce879f00861dfc3c9808d02ca00e415e81c103414d2e20291f683c707540f1534982e6089c0d1529ba4e60084237929aa68f12b4269447988f2115a9a2c4ad08354d0e0cc8014a683047c076533f846206a299ec39d0da60cea99dc11d01da48e40a15289823a4b0c07640d981b24a2299cc7190a7d4cde42e8062a66b04942829333a64e4cc60a1932fa4321e82996c03105fd4cae08e805ea65301fc0475327824a017a992c173043e068a991c5ad25654c86214841aa63f05e42a4531d819e4c6e00f803aa633031c01d5317a4e6433a8bbc1ff040606d41cc826a910310ac8bb478584920182195c7870f090ca6194832b1101022e0b48209031a022c3c052918b5a4a422bbc57707e14c563d687b8a50b01cc94253138252018a988c31505a54c3e2d8930d8b5e19da985c69705b115860d081a30ac20b52984c6f70bc54c1e1f182430ace1832982c7df23d94c0e23783e0a3db05a48f65301a41e1e6c01c52ff8026068a97ec56307b1473e1f191cf22e54bee25c8676a5ef18fc38152e18252017a95fc7870f614ad642784da83d34afc41f841103d145b6113916ca55f16cc11192d090fb1bdc2ef4823805a208a0f4c1e91c0913a622984e908fd07a697b90c11aae03f479581071d3e01fc95f81e925e6420495a9001038e4abc82485b3045a21f490792e121ad4abe0e3801f02d24aba97bcd57003e041c74f801701fa3cac95f92f7209216cc11692a0a5ef355c0838e9f01fa3cac03f92bf25ee435c2d6801f1d3e005c95f92f321024bac3ce877f02ca05a4800823d0ac6068c0d392d925f30c5416a52f79aae007c0838e9f002e03f4795807f257e4bcc840920f0f3a1dfc0b28169200208f42b181a3034e0f6c97ac3150d320b52979c06d25e308dc02d52ef8ac60f6a976c77b0ef2154e36387288a9b154c2a652eb849245ca974c74f0e054b9e20b85e0a5c3155497052e5889a11fa0f4c20703d2019c02d41e9a57e355c0f49049020e3a7c00b80fd1e56381400f85b3040e4a8243ec01f002e1e7c3c9887d007107a60f49001040e0824840926580da016a0f4c0fd1e56041c74f807f040e4afc702801f03d241242d9926483d34afc5008e05003e01b484081071d3e005c07e8f2b00fe09240f492b521814b8e2d692e18c56178295ac563256907a68b9879d0f6e1dfc0f480f0a2db158c1ed85b302e64b640d381a3062a4b5a06dc0db22d94b7e2ab85e0a5bb0e6419e52db89b6214c41552d98abe179434883daa5af028c16a52d58d221c0a969c8250f1d4b4632185550bc14b3e2f292cd89a20f6a965c405005a0142964c71909d54afe86a8421257d4b1e17f80b701760052962d16f00bd4b0e3dd87a100bd4b0603f80eca57f043c86852bd8f3a017a95dd19b00c94ae60b481eca56f15d41f552b588060f62959c42d231d4ac621690d2a55f00643be878f0f9a00f40c892ad87e64aae2a583d8a553006c0ca92a7812a4a962a592a388b20f6a950c07f253e090c030879d0f6e1dfc4fd8165064a080a94fc1ff0402059419287810f7203c2932d265235e090c192806122ce03c294ec79d00c14a6e3c7882507c1225612491911129489e21090d0a41f007c8ca51fd883218222a8c1750aa147b612981ec8b47159c2d15159805a101402949fb80fe03c24d6c46507b5227620191f6913710ac2ba860c912f007c02f45518aa215c42a44895849207ba446c42d0852435c8cb90c0910b04a48ed800700bd220e12885f690fb032c8674871a2de0182096c0b10259180630089fa90db10b48f6485f8d4a26b22a0c69f0a8115b634f856c8adf1a7c2b7456b8d3e15aa198c2b3066111d6350847488931a8422446b58d361ad235cc69b0d711ace34d86b28d6f1a6c35b47118d3a1c42387c69d0e1d0b1e15882c685930ac416442cd85620b3242ac37f22b1211e15b9226904710ac8fe4819885a483a3f5c8230fd51f6e41187da85c3223417048179032205a3f3c8190fcd1efe40c87be8f4b20643d2477f912e1dfa3e7c8970f9d20ce42f88328fd321f43f4483190fa20c2040c89d0101211644e889a90132274404481590aa2052414c871108d1e064428780900722144224801910a20a23bec8950ef91e9e44a886c8cb3220c32c42e190060b823c1c80105c102063d38080801b1e0c006477f8efe00323c2c78500191e063c0800c8efb1df400651e18d4647828f8c45523e1)) (q (ReplayFast.packedGroup 6 0xe8c39352c589024d6c23f43118d360c4405482e0953f007c962803c952f2f241618c1c95172a2c54f8a9506862a6a545ca8b152e0d2c5464a8b868e0d445454b4181422d02059c7eb10c902be05980af00294f9620883d6a383007c8e08060a73f107c5c2531f8a9e15c498f4885a2d645bc44253578c5a4e7a5a0c69905ad02de05b801480bb007c02e4b1f93da2c7c59289dd091a2782592c495091e2caa58fc9ed163e276c2518b2493db4d5c5a089e9093e27b25a0c4a509422d029abc48b0922124c4fa4859914621624d7c02700c926a628084328b8726bc4d585c31351227e34093568f171e2c44f53e3911621e29f0c80711314f7e20c841527bb1a9c3528608a7b738ec2808e2ca7b300649ebc01f00794f5601783eea7a70bc401991fea7a311bc9e7c2c315a54f3603f93c8a7970a249b89172a7934c4c9e3d16723b54f161f983d6a78715c493b53c1884e18e421e44ed823613b29dfc02707c54ef638684dca77711bc9dcc02707c14ede2d98202a76b00841f053b3818e01fc04793b18f5245bc9af46cb8cfa1ac2364c6c90d96106a0aac155026d0e361c6870ea75f092c0f752978b724a5a9d6c53308854eae34086b6a75305841b583caa74f1a4c366833d235a0b941cc91b105a54e961c183b28bfb17f439153a386ee47ba9d0c4990d694e7e2d685e2a73b1b1c3925397880e0f5a9c0c64108794dfe2569319885a106a94ac1730aba4a528b2c71922c931be36682029897105c8f984eb07461c8a350c7d90ff511c620c85e082db03040b68d43083a107c6ad93991abd117629392c88653005c98c416da6fe0fcc060841d083e05b483f90c5273243220b6c16d273a04546368c6b21ca08dc2aa92d107b616c42d7816f88ce47a20b6c021018204e406f816d1892312c8418e8d210a422428d80cf250e15543c983db1072118c22f8433261e184c2ef84cb00f622ea0b6c021273e146c0b6843310721e4c9438ea327323a9a0b6c61302da005c75193971d4d05b6309802124e61e443c7879522de209490c83e107c61a84238846d02da439411b855525c6439c70485ed00c105b6067939720a231bc75387b7008604149c0814b011e0234799877f08ba0c0c078816f02da0ca29cbc2370aaa4e5a9cfd0d9273243729cdc55d03b20f6c11780a303514dfe060841d083e4dfc9cd539da10a4e34844539b9f263ea47d69399846e1554321939787b613442f3537fa6fe4e560879084a6ff043c9bf52c9885a4b22962d2c50f1d4e4e35185a4a723179c2f086c926194e3e2ae89aca71b15544d6538b8aaa4b8a9c4c5b10b5e118c22f8676a70f05a43bf53858196023a9c1c7a510794af603f92bca7033a9c872807f26f54dfe97990e4a6fb1e6441e537b820a3cca3c1d0ef21e243ac8728719085a12b4275408181021e0a99fc563267d4de642380faa6ef05a40c85375883e03029b9c28700c64dc68b787eca6df15142a1801507e20fbc21491f0a6d309248b791a7232a00249b4535b88520fba44ac20d11294c5e201920ca5371b3419e5227a2f206428cdc3f92535435625a90d18b7a106a867c1c713054306259854ca10320144495049896a106a7d2c505024a009c23784db10ae3cae3d2932683d3033c9ad40c1818207a408a919b21a13816208883e9aaf1c6430441e983d23e9470290c1210203046ab807b003e016c08a80ff040e4344795811d0842225c94490d50f3a002c11687df26ca4122860c0c101fe03048608487022a489c86a50c183d23e94795811d0182355c44b87a124324c5c8608403219e47dc06790d10a22050a98bc01f03d23e9408e88970f3e1e4c9448003262d4db62159234a6d709440315369841a07b29b3c5b925654d9612481eca6c7002c0f65357860e1aca9a6c25322e54ce6047800700754ac603f93408da71b4c1ce8722a323094c8c891ec92a324f44a483df12a1121e03492f08183121c86880c12337104495850d7866e1b62633c44d08d10306060840318cd3a7e12992ba98cb049427f9332818303046ab90c1090e3a7c7028c6518cd434e12981690422466c8b94c6583d23e948688021111a3cac00b83f326321e3c8b7882500c24c9c44b83e121a6046c23584b709da13d420d933921ae094c82485b318c94ce60f493388183430424390d11c0a0304958c3d90aaa3192633c3d90aaa4354243922698cb108486a488d80fe4a22060cd5703d23e9420b80211d3e031c00b848721a2319463383f3256a4c6479587910f1e1e54021916f104a48644148061264e225c1f0824321a6046c235842d111a435c84082532092088410090cf01be07fc07b833508b6144493e801102ee03048ad809709560e9417f82bd0d560c8a243c1e91f4a319463392b1090e4d34016840526b20f641eb83ef2102118c22f85670a8649dc33b841b0b7a16dc2d8904921ae435430c824b1c0a4d5c08e806326c317d443987a2a69b041474f8d57002e07a47d290cf01923cac03f934d07ae116404787a922de4d7c702534d9d3e3cac6ab81e91f4a0fcc70292b5802e007c98c878f22de4caa243d357269a430474f84871c0940063db92b4890f433c03f81e91f4a0324013811d00be1e743cf87a10086200490c8143090e023c00d93552001121e24b848707c14d369ab8d5703d23e949a690812182008474f80c7002e) (ReplayFast.packedGroup 6 0xe4c13554df8c3217d2a6ec7810f3d45ee03b917aa38b471430454db881a47daa6cc6450bc5535e3d687c4801b1c2400654d580d24692a69c0c7011953461fd9286a99b0cac0f854c9a34e07c2a5dc40507b152d620783d88b0f108c204806b07de11042c38052a95f0fdc1f154ad847e016aa3fc0070f86010c04753c98a0a11bc26d53058a4a110a921c3210d7943ce208917a9ac7146c308c0c9028514a630885290822358a878c42307d9433612893c88c231844060883f296913ce035802d0846102427946118a5218446b1508b8fa21f82829c01f264d402e21392429c2308f42f24c778b720802294c52921e24dd42068c77211601c470890cd1f63192c91a4e1198ee422c0388f3721e64694805918720a6016c10380210c9611047d88e11260a1e7291ac42308021102876d3070f1d31de91a852921e243848058217038e31dc87994651c2131e601c8009032131de20683d707b2156429490f118f231dc213863521da10f291ac52921e231e463b86130c3243cc213840d087a0f641eb855921db52b4874c45f098e48d2870c40d24193ec62128e1121da52bc9938fb09e6f18f48b84eab880605b2294d4cb018252ec29494c929824334010938d1d5514a6a6090cd0f1e45bc29490f31c224d349079053255e422a294d4cb018252eca6090cd00425324a6580c10f1e3cdc7d88e11104a14a4a6690ec8a5312b4294842d09d93cde3c7916f21c243cc2d690e91e6e4cac70850e9a56643b49938e10a1c31e4c41c841d21d24384a3f93992115533e03892f09d573aac94390e0a99b4c0c8705381881a4e02a65c40d107d5326a6090cd07f24382a63c41d018153162d981fea98717641ec54c1880620faa5fc40507ad52f615e808ca2f301048bc818ca977107487454b9838e007c00c94b7a96600f2a5ac41f21e150de09284ff286d52ce3c7916f0f0952c62128442a95f01bca2890ed0c22041c6b180fd1d56007c79b812925864b02a55c44d08f952a631e840f22e14cce0929332a8a31094a28461180d6104c308805729560142308c06b0826462c8798e1100b6081c30881e1230e506c325805320a6402c2228441003a05a4129815b084a4aec7d8812521d9184603584131c22462c879805b211652bc87694a900a652c40e081dd088a402c0ad86111f6152a6a5790ed0186384400e802d219a52a47d8933521c152c6209806b00a6164ca0a54af80d6104c212843f283a149487894ad884243a2a55c02d219a52a47d8801d00d6104c708918b21e6016c10381c103c20774845900b04a218448ca90ed0f4610943fa84410c260a1aa54c06b082638448c590f3020e03f47558f3700fe52ac0ad852d250a52a2a55d18b21e610fc22284250c9652a6876908b293f0944a3b537380fe51da308c251040e0494a47937320a6186411690f086cb0d940fa8399108d182e30884170c1504d6a4f8135113d4a5e12f92968ddf1b0c37754a78d0a0b2aa52c1b10bda1502a51c67d29430c3c359548987165222a4fc68105915276189949b8d260b4aa4cc761063a46029fdc4a30d024feaa4bc6c10e2152561cc860ea927158c0d35491a34e07baa47d33723d9523636287109eab04947aa548b862a1a5c0cf82d6a9131b1426b87108047008c01282e086330c6416a548786321a3416953ad8c7a4eb28dcc699014646e2a42c6f90bc5520ea418dc3023e38aaa41c129023a3f32a40c413088151fe28d861f086551f60828130a8f701ac02d5437a86e136aa3cc7a510ad51de09491db22ce26baa16c327285a49d49d7547586de0f32a39c06328e34dc4144546f842a499aa36c169230551ae25684250a4a13c2a34c16903e1519e0e38038a8cb483c1289462a8bb04741d480c728b9518e9b88286a8c31c34a1e545fa4664dfaa2ec14128b74cbc44b54598472016aa2bc07f0f6e03c2a2ac31f03c9514e17c81e4a8a314b421f544f862e0b42a1ed43d00c151360168052a8970b0c4775449866a07f2a23c32703e15116075813b06ad510e22d84a6a883008c090805ea87f1cf457f543d8f4621cc2fb543b8fce21d2a1cc423081200b41f7543790ae1e9402f403f807e1eac046543585862452a19c11d01dd50c62b383eaa85f1ef43c381f0a85b0c9c078535d823a4d740a3542b862a0b420e8c1d102e20682a09c23b0b66504aa14c2532381509e18382cc87130acc1c48804a84b049454f542382be2802a10c3330401507e203843d09c64adaa0ec6410881498e1139262a5c7155c11e92e2a60f009c8b78825260e0182795d3bb004e3cac416541987f25062a0dc07123495066010846f25b60f82a0bc22900b5505620883d889db20948b780272772017c23584eca82705cc199820287c700841f154118a4a10faa07c3af0a3a052aa06c17303f9502e2ab85e6a81301ac21f44f380a20fb405a84f2a80f01e422254058a56191421e54038d2211a2a00c51b07f6033c9f9d3f3086511260568448a7f70c1c35a4577806215da996c02f26594fe69fd93f8a7ff012418f80dca7fb07640d453fb875a4fea350c1c90d420b329fdc3ab1f3d4fe67d683af21114fde94393f5a6fa10ca9f9d37d00814ade21592b6a7e30c6c1e553ef85ea0b9407253ed80424c0a9f5c425087d069600981a4a7d304a444b53e7892225229adc4cb0d221bfa273c4e70747))) (q (q (ReplayFast.packedGroup 6 0x23b654c82ed05c657ec1e38c4917fe04145f482f1056a0c9c61b88ed121a241c09e812f119123b61a48a970686089447655fb82262f245ff82b905760054081801d17d201fc9448b9895332a64afcc41d18ad2a6608b8bff1532146c62955f780b2268aafac2b7056a57d4afb8af706862ba2afbc2b7056a0d1c1a88ac8abeb0adc15a8acf15de0d2c5864a9998920bb417183c7056e0ad454c8acf15de0d2402c8a9c95330adc15a95f515920d3c02c8a98abeb0ad41a1834500b22a4211ac23503b2155ca05837703511dee1fd92708eef1f040a146bb8ef61ddc35d871d05fd4d8e9b1808eabe7572c3e155f1883e3472af2d5e51f8957be20f95baabdb006493955eb841e4ae2af4d2730f221e3c3c987df104a20e495c94af0bda10caaf3c46b08ad579620e8fd6abc710746c155e18466016aae9c1692ba5577e22c83d6abbb20943d455dba67a13d2aecc6f70bcd137608f84dd2561205e161821b0dc6205a0c5c9a713de0ddc0c589c2abaf141408f9418abab107468c451f8a3e186c21955d380fe0c9c3c087e128d157461079446a88b01fc19394690fc21f8c3d687bb10265114ad0408181560202273c96909ce234a40bd561102e1732ae7c30f0391573634982d8ab971edc96055c9883e3b72ac9d5932b415696ad292b0ab8f5704ae2c41f2b87107488455c1a1ee108487d55bf883e10748a355bda252108489055bb88423f02adcc421222d56de02895b5813e0f5aad9c327285e547a59ec505167956c642993c8967b11bc59e55afa4ea27eaad6c7df257128761618a1cab57108420f90f6ab530b0c237890aab4f11bc1618adeab4b53e4ad1c7bf10ad568600d959f85860232acec46f167d566e1938169041e50bc4fd41938586064aaccc50510a15616108937690a311bc08f94f9109e21443db88012b0a03b2ab1c2132ac5565e93a80eaab2b2f745ed82feab274afc0f844dd8f6e213c26e55918e121f4aac7d44f00ad1ece26680a48ba732f465f82fe86f71ecc1bd44d38ba6134a18dc31b01c1563600f8328a89320a4255425d84ba5122ac5c11d2399562640087e0a1e300b420490f0ab0f0be417380e0ab0b001c981426d85560b9c1364c6f98de4b72a8dc11d2a35554e21285252aa5560e155826d85ca09b2ac0c5290a3e141c7d540f181e2002c0f8544782d2511aa78c11f1b591bf6a7886fd0676211c2d885deaaff2e745cf8676aafb0e44156557b8af61692abcc11d01d955de12181c1055555d609493bcaae704948d040d980a6036402b432186420382a93c5672a4d55c642e81eeaadf1a9c35185a8a89b0ad415c81a08d5f1024a2646598cb21abc402527f8c9a49faab6d1730bda4efaab5c5310eed55a67e9846f1fc1559e27b8444aacb1e6498d5563864e07c400580eaaac31b8c1d6835aaabf02c406e555d904a4ed2aadc2b705720812aacc575256e4f5430491c508fe19b43925557805a0fc29d6c66d0dfd01e603c93aca3cb007c8f2460b8d4a182a9d6c4272759555620a8440aaa712b427655518a5a52c2aa7c6a30d4a1de238dc64d2a9d0986324842b0aea1c6c9ea826122b5553e03c954c8e37192438d52fba5f603eaaa6c535088922063cf880127751c6e2158575110216a49ea80310d760bfc130c2610e36182aaa5c531278155264ef88b7087627722f9c69d0d3e17caaa3c71d0ef147ae29891eaa68f14949a355458a0a543aa48c3272921538e1d7814a90b3142c1d781488e231884a7145218e22216429055438b7218320ffc5bd03fd550619393aeaa7f078c06d8056aa7b1d54134522d818e0b0c916553b8b3e4802a9cc3ab1f9154de08f8140aa1b547c91c950caa6b108480c5533a3061f74a8b55318f8e052a91dc11f24764ac2a97c0cf018e3aeaa96c20920c954ae064814aaa5348643f955278486182aa92c41b2a471b5419f5521823e1372a8fc32729dd54760e39012aa370c9c0775519849653da900c2252401545e125820b0511218e431888ea37746ec359551583360c541b982d0aa27045c12055118c4a538aa87c46f29f1499e10c9266aa1b047c917550b84224ae2286c5090a1953de10594f6aa13146c219550780260682a82c2390181540e27f84da90d71e1c3ea937704f24ae2408c08d0f5a204240bc81710d5540615e8094a9ff002c04a54fd875e142c0a354fb883a359a3dac0c7256201fc3da54f9823e136aa7bc3a9064e0a24a4887ec872b0e541e354f58a2e0eb40a354f3880e06f2042c0fb0576021498746fd846a1bf42f354f18b66088c2f0540b8c86502aa77c11f01dd4bee25d92faa5bb080c96e81fea9db069c9d385e4a9d71a5c16954a9921e17ac48b549d8d5202f417f53938d4e4e4aa0fc0b101c14dbe211941e8ccb19949b7548f84a6523aa16c20b2859220e30c8882a2f7104c8bd4587805a161a09ac30702692c962498b24a767005c9d953d385de4f4a9d4c31327514e8633f93a082ab0e7c0aa548d80ee52a2a13c38b291950160349186a7571a04a13531f884a501294ac06b282d16ee2dd931e843f087c94a53a786c24e9a8dcc30727550dae1b591b886db0db4a4e52638b66498a8f0c75f23c12d0618b8b40a7471a4c9d140b5816a474a2a8c5b50aa147c635491f0a9d325b449d874312dd539e3be878f0079539621184090881538e1d78288a9c3) (ReplayFast.packedGroup 6 0x459c075539f8c3251ca9c1c42528214dc61eb9247a48e4dfa9abc52b27813cde0388f36a5b70cfc36b952491cf0164473513f88de4b6c9dc4689863a1a243b686bca23f04ec9d244fd89fa44e427d911e8a0f1cb449c44fd89fa141c88b4513a3f644fc88c8513226502de0bd80b705fd475625692c923aa20629a8c61f232a4e0c21952bb80420064104803d2b5a1e42272c6c50659138627284e10835493e2b181a2a4831bdc9ab50cf80b632be083807a8fcf007c08e92890006479222ac11f249d02e628b94e2810f115405c80868f7f1a2c35e40f18f7e1f9c0784c7f883e2fda631c169064e006c03f935113f5217642e92b8983f071c60f4c41846207642ab81a8983f007ca5b4c0584a630da601c5ad26fd2fde5fb9241021e04f25fec3fb002e032c8e04be7848609241288be697ef38148ff82ef05e253040194bf38b66556a3eec7dd050d2fb615b82b518c52f9e15c82b71886482c65e4bcd979a092c1288b9697af033c45d4bd5a6e20a0a5e6cbb90492311a5e3c01f0f092f0e11589c785720adc9db4983804e4aea46ec225137904f615c82b511ba04f411c855d034d04f609e826f11ba2a6417782ed05e2260c1318103025e044c4e38bfb18362e545f18249023a2d8602c88c6938f23744e381030dde260c11f813d04de2a645b0841f05de0bb417182f1188656546408bb317aa2fda5c8c85d2a152d8646e8983047e57e24e3c8dd130608fcafc813d04de23744c1823f138e107417182ef03ca4e7c09e82f105c6237408980dd086209bc0e3807b115a045c0638bd6938f107c6174983938e04f413788dd05de0b8c08b898302262d840f2841d05e20b8c06e8c0f17ae2e0406390ce96c323740898103022e04f41378a9923fe00743778b6102d22f0c20e8bf317ae31fc5c88ba8978705a46028b9317be2f0c975807f003653725b0cbfd178e2f9c4468b96953308a44de49c791ba04f408b8983042e082420e8cb10c6231024dec2ef05da0ae415b81fd040616e4135498391ba045c20e8c2892ef0fdc19446318b6618c246ec2e3027a09bc17683c7083e10744c188dd1c0a0bb417182f1182632c45d983a9020a04545fb812f17b6329c070811d019225e246ec983083a107c09e826f05da0b8c1e382f1056e0ad446e8c1319622e141d4811517b6037406388b5137a271c02c8349134523764c1841d027a09bc21882ef05c60ad444d81e5179a25dc6078b6917f604540e38bc3058628d402c88dc92ef10c409e898311362f3417182ef04de079420e82ed078e0ea44bb8a99038e2e0417182f1056a045406e8b6105862df406489bc979b09bc103925292ef0adc15a8977149a0d2452c4983883a107c8ff801d027a09bc17782e305e20ad46018c7118d6226c0828115183e2fb45e6801b00fe38145b981e501ba32bc0e38987007222b43c880590efe06044c15493856e0ad498cc90712320d2c49c52919712071c619525380f6016a5b6d37124cd2a6609e83a911360b8c1788b6d01ca309406789a300b222d24bbca3900b22382318c2b9056e18c244dc23d12ed18c61168202827b04f4318889b1532107c5d941d7845e075a657cb73018e2f3254cca9924a532860b481938036064a606c23302312a6660681051531303692982ed05e203a4097811d05de0b8c15b841f022a56545fa8b8500d250144658c43064e045c6384bf5a56a4ecc1f995de97ab05a45c8c01b25792d962d6931892ef0ae415a9492913718c409e95fd090e57ec44d8b6f12ee2d94082841d170125de5ae82f105da0b8c15b80e9023a04bc20e8b81022e04545b98b6101ba2df419380c912ed226e1788487046e57ec17182b7056a226c5cb8bd5172210745d48117022a2e6c06e8ba52bea0c9c28d89a11376272c1aa84cf13a12f56082841d1751226e17782f1090e47fc019801d2bf6226c44b935f264e018408d841d17aa04145fa8be7095a094c9488bf897ab0adc15d8bf30f6632ba44dc2f123fe007417682e3056e1e7c3d0879324320ca420e889b17ae310407f8113025e2fcc63580e5194204745dfc327019e25da44dc115020a57d45ea8bbf0a3604740a14631827a0bbc1788b93083e304c2438b69003e47fc019863100c21e7c20e8793181e04545e194d1181918c6afd8bfd0486094c60b85ad0c62226aafec3f3107d50d63759434abf70ae415b8223276d4d3e15c82b5269d075e0eb944cabf3107c60955f5818e033c5ea5253883e490620e8cb0a3c71bac4604c6385860c9c4824a99883e2fda09ecbff18c62dc43778c4d15322f2409e8c5b173204948d0879d0f6e4ac45f481052bf1318e54c8bc9027a316c5ff8c6307f6314a631c0c7002e0ae415d8015003a00ec3c7916f264e2e6254cc41d022a315a09ec13d2bf124761a191e310a91ece25b80fa827b04f45ff82ed05c60ad415d8527079e318c629891d018603243d98bc8923b04f45ff82e305e2247408a80e0923b247408b8c48923b0adc15a83ad2482133c4ec48ed85c60bc407246ef805a47fa28ac6830ddd04f654c8bff0cde198c17682e3056e57ec1e38c49027a045462b85152bea1c1c02d80ff045a2fa49298c36827b57ec62482ed05c60f1c54c8bff056e0ad409e8c570a2a24744868343126104f654c82ed05c657ec1e38bff05e20adc08288ed123a246409e812f1195)) (q (ReplayFast.packedGroup 6 0xf6434a845921b631cc63881c700821e5441484a708d60fb41f5801d1c1a150ca59867721aa4142799d2a11abe0f840608f330032438e87090089e673ccc9508d5f00424dcc7d690dd24e21e3c8b780ff21c53cce9508d5f0042199484493731f5a4c0c1eb845921b64374753801706524b4c3c8878f1aba010c8b78e0d26521e148ca8f3320a24d9c8775373a6060f8406083d708b2436c9508d5f00de041c07e94511d4e3ccc6ae801700fe023c3d4916f27d238329b6c3f927d94c0e1f092ab881a030286dd2a11abe437406780cb21b63eb2950c3e101824a84103947aa5430f8406092a10b0e4322950c3e101823834332908921ba009c95090ef04a24aac2128d5d08de4c0c7d69335286e032487281151d4d4c0e9818e0ca557199484483e10182383495090ef04a2009c20783d721ba502426690e52556357423794371f5a4c0e07e81071e664dcc75352ab87c20304035840f0882184ca0486652112383495090ef04a23cc42958fad0a520ebca389196a5430f8406090eb80d6584286dc1071d4d199686e83e10182199486d807121923eb48758d5f07c20304325840d21c2110480484250032466c6ae50eb87c20304639840f291a0f5c325917b03c200ac01480570b56027c19050db87c203047d883e100e20302863c461251d19961f080c1020e462475380fd20a23ccc03f8e0d0cca357c9ac948d1e6243248778d5d209f094ca3b466587c2413c06043e187c243ac6af9359218e0f848758d5f297e117c2318c7318e200b4a5d84050cca49dc9b690ef23ee3a9c86e90db1f5a42240828e0d1e6604746b1932f26d543ae87590dca39f031cafa50eba1b63eb41fd841d21ca033c28d803507c2100c8fb83d701be277626689dca1c738349af8f32a1b7043c8634eaba97e52ec435c69508d1119603990f287c3107487283e1021e3eb21f0d0eb21ba146c86483f50866107487283e108b20f6c2a583d721ba43241fa8431082215746af90db2012438c3cb878f003235748b7882508ca43bc9bf85b920a23aac3c1c20910d5119686490dd07ea4aaa1f0d0dd0a36107486483f508ca357c01080cf239e10cc87192a11d4e4a1c00b87910f1e010c8b7882526520f84799846b0f0643bc955d56d1c191e0e6ae90e5086231cc63885e926e24d9c75586250a52149c3c152a1883a04548724465a7ca432486e83f508ca3574871cf2b1c19119670690dd083a43942328ea70192146c86483f518e631c4871879f22de20044018835277e12ac21985670d56184c20893710b5243bc0f0861f2111436e1ed90c921ba0fd46af802124e2157486d51cf90721e4c86e841d21ca43241fa802124e24a1c00c8ea7271e4022875ce0d106a45bc20e90e52192438e8d1937aa1b7006480450c7883a4392307c0270e3210b430786090486159c8e7504f8c9601c491a90c90042413c7d681072aa243747538d5d07f211bc98180cb105620a4863810f21c9431e27c9442a09f192c03892352192506c8048019200e35748cd90dca00f109420684409f5714ac6ae4f3180ea50426aed60b01823574b124ea58482016a6aece051ab9382e00c81c70079357670590071aba582c06090c700da436c7d5904f1d4a4ad4798841d020a438a827d60b01820454b105007a6ea43ac6ae960b209e006400b90071d4a421e11e90cea09f421cb058d5d003e431c950904f0f0a1e7c3c9879d0f9e010c03d937521d6307c803823d0ac64bbc95d90cf08b203f401e8ea51e62070403f95010351307e60f81c704120fcc9559376a543431cb05807b1aba4dd4875801f045a16cc86780fd1d4a3cc400b92a0a6eb582c9ba53d9838e4f6295dc3f3241909862018260a1b7582c06083fb21b5431e863908725e2582cb1280c0a44f006491393d6a18f582c0608d5d218e071c8038a012c49431eb118fab00b6582c0608d5d21b6146c06783fb00821e543c992191072052c219827b0c4643ac500822d2982431c80392bb209d589620f90eaac47582c060810f2c431074871561fa96a103c029805102b6164c222561da96600e2a61d4c30889586e0359480ac23104c8c546d18c124714368560bac16438ca659610ac330ebc29456178846100491a843f0c9a14eab0ac2ad005600a48d45613805600a402b83210b55584621090ea8ce319c432f8468ac1f1034805560bac16043c7d5560d88ca4e5ab05d4db020a3cc4705811d1d4a436c064960d028613dcb058423218e468cae5d5cb0f39583608e95f31d49582e75290db019204147988e0b023a04e409894091aba037c9d992b5092e25f2a04c40f281149a693487a0ac1313341eb560787d64b969ea92e4ac0b109c90b554d80ea104c323954cac0713e4094913e8c07180c1d08722801f003c02956018022014a58bcb5916221d165ac87448e5f1cbc5888b592c011cbe39a873b0e5e2c5a5adc39f04d51d163a28b5a96b31d2c39c8b58ac031cd43968b1296b31d0c5ac55ff8e5a1cdc58655f985e219d423f483390662242a31d46300c118462828610abeb04948f255ad87f24b4e01093ed25a64a1a4acc1292582459c8d043a38a161c3446883a312b1565608f8d6324724ac2aadc3f51e554c8625b9320aa4b094428d935ca9c71e3c25b84eca9bb10a401683ef0b06014aa5bc67708c2115aa08c40f28a14f062079382a76f) (q (ReplayFast.packedGroup 6 0x4ec05b41d3874a17a44b3826f048617bc156896f03a6077c99e857b124e197c42a8b3c863b1acc44f867f122a028c4a34259836217b412c42cd92ae0e5c1e582e9025e235c05d853a84b318a443c8861111615ac32986b2816f02dc46b41ab96ae0e64abe412b8372151c0bd4127863a01c44a0941b0226521c48a82b101fe016c08a918904de041c21880890c9648d44b38441088a109409888d7024e25742cb857f11ce258418281af025624041478939070614ec395875712de17ac34f86290ade21e41ef82e1129e029c241412b84861a24156412780e2109409888d70c96259c158826f0356239c146829b0b16240449c896107020c0c34f81b10bda529443287eb100a0964093812102563bc20d5c685060a062416687fb0fb2073c0e48035006e06ac0d688c112024fbc8ce431d80e2506c0899487122a016c13780890b2a0c74342895c863b16842ca858911ce25744b08305031206bc35042a1813a230205dc42500e203fc8c4811316ae249c02d941b020e259ca5884410a560a8449c80bb0a521cec3a5896f12d6138436785a10e46181c15642a1851e0a6c9d493f107962404473891511820c0418e81ad015225ac34d86810712224c44f86b70e6a12544b784e3129d02ee1a18915013a521c460896b02761d2c1dc40b780e203fc8c4834116ae249ca0d8107054224e41a18915025e0ad417482f905fa02ec169865f016d0a86038805b2312506c150812f16b204c46a9c52b29612d661a082e905e20be417e80bb079602dc49c865f06862cf6169891493030bcc17281e490bb09243c2820910b9199600c86648c5f1184233939089bb137474e862f022a4c0a317c4dd1d3a428c20e811521691766207862e89bb137408790b516b2176426e80fd1e52043c85a80671e6242e4700961f025242b401684f9212e1df62378b3c8bb313742ec810f216917665ac8d530bb2425c85683f9019612fc3be84dd01120f5c1ec8fa301ce1a54086815b0e06532c29489e30dd642f22eccd53215a032c25f877d09ba022421183d707b201bc02d80fd01ce1a5421f844128a21764086815b02a63ca43818e01217242f429481290dd626027d1c4dd00de016ca6191b2967b4004960477d87e6354c00b84dd215a1df4851840101fa425c0878f29004242d403f928708b61e4402193848efb1374087933889bb4c14950805b1f46022485680c909ba354c06f8b3d246a425c85f877d1e52040c8238a01045a3ffa823c529216a42f438291e29fff532c120477da15a3e8c950930509ba354c59e9235212e42fc85a845b0042005c064805b011203a403f932902321ea4a2c82290efa3ffc0b49046a17f041464a8f292bae42e259ec08909ba037c6a98fa3215a03249828b3d07ae0fcc21a90bf216a144422d89e6a17f4d847d14b3d89ba354c7d193052542116459e81051e521ed485c840d27052cf698292a100b642d420683d90bb246ca26ed0ad260a4a8402d840f296a0f5c8c685d9217a1374213843f099a46f226ed2a100b64c14a5a85d9217a380404484f3212e103c1eb8fa3217e15f42c98057016a108485a81052782133479490b9167a01fc28284dd0be251da8c6c445088213348c65305a1464dcc6a98e0526094dce8518fa3215a0fec20e90b526c3041470092b51e514ce620e90b4a5434a8403d84112542428c1ec8555260b107c85e52a1a5424c0e85a8421299642f2950cfa300d638046a990ad26060f5c22c92a0a607007c1f984010652425c3c795ad2aa642e2969c5252597109421e52a1a766041479451c981924ca28dec42121692d6620e90a285830b04161838316b146ce21090bc8adf18a42b7886110f1464e9f186289f231b0c37693e1065d09c60d6827123651216335866d090a0be42bd4553862a526a1dccf91064e3bda1dac3a10aa50b6e1dc82db07692b1e28284ff21b10d361aa834d158d2b4e1fc846f15a5461620a84170db11d6e3ad8726a23f1a048e4889e96b30ec48de889e89fb13548fd84fc962b0d141a9834f15952c463978b1116b22c52877c2e705f20392872c02d080a4b2c02991ab21c7160caab50dd80420fdca734fa787ee10c401a841d083e43641f08fa704de432482592eb0f3e1e4c9ec900321b7402450050c9845a422602d9009821e01ea7d3c41d21b2402408781050f3e3e9c9af8f2ca0131e4c84190091f4e043c97990d920a310841f0500987ee00841948ea1022a107486c4fad8032071c8c24f33880a00b402a472f8e161cba753c7392bfd14561a5851486170c2c88f47b5802e1ed2286c1390a19383603795509abf0824a3644e58716139264ac425260908c6118940a82ab02c40aa4c09827a3022639cbf7192900fe00b803e98e3005c99c4c1f8d9e106a332d2eb2326307a2a1d20f04a24d821f0c3e10182437433290892542357c86d930326e63eb42a183f92192108c8709009038e0064706801f00721e4ca59879f20a24c9c8ca8d5d21de485c80584df256d150e9508d5f0cca42249b98fad2606436c1f080c10a863a9c06f80171c1a4c6c00f878f22de4c9c8ca8d5d21de4d5c29483cd27f2274a2a1d2a11abe199484493731f5a0f8406085431aba438480481c700325094706454387c2030487193731f5a437498191f721ca14441f080c107ae118479990c908464a846af86652112) (ReplayFast.packedGroup 6 0x41ac91a885120b5013e103842508460a3c78a905b20e23fc483b8ded0dca13fc08f907d009e26bc3d08853058d013e32682cd0006002c08f8c451886090c163884f10ae1edc3e787cb0f4a53bc9af8347069634fc0a2818d01860704b0a804e859b4d043db884f058f543c835428f88461094213828f001605a4782903b1bbe404c8279034851f109414782a12b66047471d42a19ec604946d9428f8846109c1478f411ece02fc6d9428f884a109c19395b3206a454c71d80ef24ea47b212cd41b00e209647bd8ef31f1a049c7eb86e51fca19346a98fdd02d20a3c14dd42f01dd0a3e0948dc884b3506c03886eb24d63e2c7bb8eef0c9a354c0b483271faa07c43f187bb01de04a46e241df80e2045408992f1020e0f840ef84211f51077e03892f102260f8407f811504b2077c147811d1c110a3e03881130c960a3c8038d5c851f01c408a811303be43643259235218a2b1ca0c8d5b03c2104c146d5b500ad077e038811303bd09662108f2e83bf4bc482841d3881a0f620dec46707b505ee2a2817a83572ba41a18b0c827719346a9412787c249bc77940b7861a1d2c05b40bf84a6260a05bd1930d6502b6211841a814f01c407f805b022a462408992f1283609bc0838089015a1c148d6872b0c9a029c05f81270e0e1b1c05b896512d21b243af842512a6248c09888d309ae521c6ae8343122102de13787050e56049c383864d040e04ec14680b6824f1a3c34381d3124a256c18181bc816f1c1436386bf016e02ee1bf838111e102de3958431024e02ec05b896c824f06ac09388ff0b1623ea0d5c96d0b16258a09dc3a50e0a1934395826f055a06ac0e9870702760dfc12c948703bd096648986c929360b9c172919c83a71a1c349891283571c14395830303561c1c3478687124a256c0dec85506862074a5341ab8606090c382872b0d7e04ec1bf88550686207c40d83e10ff2201c163832d065e05a40f687870f4610847d49235218a468c704413b8d8e1afc335872b08622494494875f0d920e14222842729e6248405dc5eb017502fe05383a500e2045408992f10e0a1934395918901fe46b4a0d826f0862022435580bf055a074c0d5813b11be227c447888910f61fdc31493ab0bd2062448f868f246a1c1c33581bd081a16a20d5c089235a074c18681ab06fe0e1448289290d261b1c38341ab8e0a1cac21881ab03be1c1c33086790cbe1acc447887b0c5217a42df82590886106c29584bc84b317a42128423076a06f4a5441df886219ac35f86c70d92245c2138423017606f42f5890e83a71c143958923027624440d5c69329361c1c17382e5233a1b2209dc30d027502fe053830d00e2045408992f10e0a1934395918901fe46b4a0d826f0112154c05f8923122204ee340891c817f506c03881130aa6016c14680a7061a045497887050c9a1cac8c480ff235a09bc2188089017e1d4c36384450e0e163433c86b31126208409d885511de0964487413b91e2096449040bf861a02fc09d911f068624a42f788f0827723bc2f78916817f18a443c88771116228c359889f0ca223bc1c68916814f01c408a811325e21c14326872b00b6506c1378431014e0a3414d855311e624d448380bf126e0c1c44f8259111e24cc43d86290bde24ec3a9858d088902fe38280b78ebe168422240a780e2045408992f10e0a19348c480ff235a016ca0d8431016e029c180830f060a526c4898761120d02de382872b04de238447288df0eaa0a3c47488db071604ea053c071022a044c97887050c9a1cac8c480ff235a506c13781070862029c49a8919055a02dc49b81ab110e223c451887b017e18a43a983a10bd252c497640bf926a1cac218893b0ef20e2c362852b017617ac499812b284e02fc49784d90262233205fd1f1002a0fa405f84828357227c35989070cfe028c49640b7926a1c1439584310e9e1d7c49d94b1088624c49148427084619ac09881bd119a24cca4485eb016d029e038811502264bc4382864d0e56462407f91ad00b6506c0838755051e1d9c1b68761078a52c422184270262029c4b288d512da23fc4aa85ef09ae38f47b2811d1fbd029e03894b101fe041c09880a711e2231c47c88ef12065224450889e814f01c41378431014e24a449189050bde464c44f40a7835a01c4a5880ff020e04c4137843105660e1c053895311a625a4a4488a711160c449d088bf013e2512053c387056606b4053813b8d8a049e2f780bb8e1e02de314887b1151029e34d88d9122e227c443888f0ffe1f6405380a9039a230c01a80e4815b01c407f805b022a044c083812712d6192c4b380b7015a1cac39a874b0e9225bc1668938816f0c3418789390536239a056c0710c96259c91a812712d61a6c07f805b2312044c137810708620c74443888f10f618a42f480b712720a3c14d890111ce06ac12c85ef035a249c4b0896f05660e1c1cb87ff014e04bc46b80bb015a1ca4242894e816f09bc21880710c96259c093896b063a223c43d8629112620843ec88870d36016c8c48113016e25842f685eb120225bc146933d11ce249c0d782b310aa0dfc3ff81cd122a0edc06282a0816f09bc21880710c96259c093896b063a223c43d86290bd2224c410923501fe016c8c481132836074c480828d037a06ac32f892710aa0dfc48a83b1076e027416988c105ca))))) (q (q (q (ReplayFast.packedGroup 6 0xadc15a87590eca1dbc1e38a8114c6295c53f8a7b113e221c0a888a3291228221c7c3410e560bb417182b7056a1bac373870f0eb21dac3b783c7027214842c884d70696299452e8a6114b6127c0a8838f1405135e5288a55149e127c26b86b08a4304e415b82b50e4a294c5288a550a42128c0ac89868e4b04e41a58a5f14ba2984290815909462622387c2b7056a29341a58a588bb718fc1324285856e0ad491082b7056a0d1c1a88a4a84cb068433782ef05da0b8c391864f0b822fdc64c8c4f193a176c1328c3b04960a145198c2304760f2438780c08bb717045fb8c9d189e0bb417182b7056a2f0c4e383c90182176c1d58a4d14b20d2c53742858342184c17782ed03ce092c6af8265146629248d385db0fda291c39982848e1f0eac52146d7a34a08bc153944c8d971374337866305da0b8c15b82b507921c0462486e30cd6524a362c40107b11b0663f8ba08d6f2fdc62741098212477a359d409081e5822355c6e3075629ba350c42118ad0686315863518e6107c0d0465f884232320d0c65f0c6a2de43198c9d0c6e313c30982b9056a2e84350801f00c2518c3d181c1038e1fd46118289075654140d046a185720adc121920b0d55197e350865e8d572e841248c3a8d4307749a7465f8c6618d431586370c26197a342c10d0481197e639865f0cf3107c627465f904631cc15c82b70cbe482c4de82430452107c63d8c9d174203048b983ab28e119ae48a8343124d199e5dd8b9b0756524a32fcc73083e31ec6118c3b1742194e1248b9125d5194620192b70b6e0f5c1ec844d251d18a62c985912c01171e4a0896107be253a2d0c3970e49163660f84ea8b17199c2344589a2de1ea22a9d09f2a5a4072290c6cb09af216c29141bb89ae05dc0dd81fc89af05dc00a438f8d82135c1c785208933126439b855284e30c3c138456f90660ffa2a9c6b11142509a2a3c41f1fad144e24c8741227113f627e851282e305c40d1444989b211222a2c6a30d4a1dc2269c09d01b912f61fc960287cb381c8618fa71ab106de1f28480836706dc0d94485836a2d6a241c31f27fe0124a294387802e116c9c2432f865e3e4c2418d43070e35740878107210a03f47468f19002e01fc84180cb08b6023c3d4916b23b637c21c3c38701820cbc7c9841d27290e1e212832f1f2614b41c3840d087d120e1978f93020e043c1c39083090641fc0168eab080a52fca5d8053089a438a241cdf1065e3e4c087908501fa3c640838e8d08aa357479894c688ab04a427c877c865f0cbc8414409823a22143bb43cba9ba43921dcd16b0f821842197c3b9210a0e1c08a8e8d020a3c641e5832f1aba047c95887b7109e4f2483f83e9884610049cb84cd087d0f2e1dc9085020a3c6408a8e8d018237c408e95f31ac50ee61dc841d25550ee620e80c1077235742128387283a41421dcc3b91a86381482843b99be2049427f90530f4248648ba8e8d01fe3c6422a9082876f16dc20d43b58a56492a1c3c387210a531c1c39085299641421c6d4c107050e1e1c683870182107c2aa83e0871b0e340878f92871b0e1c09c941500f50e269c484d307b50e1e037806b1be2350c7c9832f210607a46ae4385824a4cd4a3f86108707107c1f0436da772183c235841925910cbe29284252812350c841836d20fe0fe4197436d884a1494a048d43272e583422c8e8d020a37c49d98f18865f00846f895530f1e0ca408a8e8c865b2ac455b873d15750c76092936a8623094ca1e425f84be31da182c6cd274e1c02180c19b0aa506ce0d98014858f19f4359429b8c96501a147c14b0f86212c2624259836a09aa100c40d2315077e37b91e6832b520c7768f551b5d063eab48fbc827716cc10040f1803200e205fc195000a063a053c6d725b9013e083807125e2044c8c4811500b603fc10380a703be096402786e30dd604ec05f829b051e41d40789058851f01c402d82072312506c147864b084a354c220840122190a3e166910701e20a3a14dd41b00e240cc80880f18c9a48d205fc13b03be029c02786eb0dc6041c03892f10226462408a80ff00b6081c12c941b017e0a6c6a98301064e0b1c816811f01e2215c9e49022860301c407f81072836462408a805b040e4bc408980a703be096402786e30dd604ec05f829b1aa604c4837811f0b8e234a163c327059a05a471981f1023a009c3c38e9f0f4645249af8f37081e360214dd007051d02fe326863d20ea38e4819915102d2047405f428fa0ea452c16690328277077c053804f0dd61b8c083807125e2044c8c4811501fe016c103825928363c447b08f030c9a354c7ad8db102d2049409d842708463d7c05f8f3c827711047a981e9081e3402027c10700e24bc40899189022a03fc02d8207014e077c12c941b009e04ec7ae86e51ed2193422084431aa60fcc27b8f631eae36cc15081e9227e34142048f40827701c49789189022a03fc05381df020e044c02d820704b2506c02782c7051e081c14d811d1c6a1b940388e3b0276390a14dc30102d20c9c14d4301a83601c481790350dca04ec81e42c783be01c49789189022a03fc05381070226016c10382592836013c147832709aa047ca8f87bd0f6e1e1c42782c7059a585c80942cdaa3e1ef43c39446858f4f24a349026851f01c478a90710dca41f43268d530882110c83b83f309ee) (ReplayFast.packedGroup 6 0x42601b8207021217044e38bf7022208243208c3a822304242e08bf7034219046114109834202ac01b82070212085c1068110821306840558037040e042461741a1806e081c15c82b5269e164c0d34111937a306a084c209137a310a05dc9bd186d02ae32586430dae00dc10382b9056e31cc0558c23042230ec0fe829900b502ae1039265027900de01b864b006e1b5c63f8c23015631fc5d091ff003a00dc08482210175042605591ff003a00dc15c82b700b60a640fe80bba32230ea055c1a1015631fc64c40ab8c9600da022c4cd0d4100de01b8b9901562dc400f81a1008a317405d83d1186e01843ce87df03de108462b8117020a31241938be8817700dc0228c5d021226f4114864700b21b2a055c2b705720bbc17681a104d602ac1e88205082e00dc0228c5d02121acc35040ab806e01145cc83790212184c32380ab189a50e42be94b48157009c26e8c5d296a4d3c2a58c1d253a21a43ef85cd25721b8c61b9295065d01163208108806f00dc2be858507b100de08486470212103402283790212068401b80ab0c822d7417782ed04d604441e880bb17662eec337866305da0b8c1e4870107822e6a088cbb3177619bc33182ed05c626f446e8229172a0f243808b9b038e1aaa055c2ed0cde0684022837905de09ac33182e305e202ac5e68251137a2fcc2e98cc3050a237415740ab806e011417782ed034209ac08480ab0c82044405dc10d11d902ae02282ef05da068413581090c2619040e58289050e071c05590e1252102ae90787a310e6438461a8c2f075e10844418bfb18521cf4299806f11f100de02282ed0cde06841bc82ef04d6042433182e305720adc15a8641015602ec4de8205006e09445f38cc3050a484c157c22925220f243808c750dc629ba142c3ab045231d201bc2ef05da068413580bb137a04243208379006e08a4088cb85171619bc33182ed05c62dcc1e48701078102ee084864105da06841bc82ef04d6184c1e8803717122e2c5c28b6f26d21fb421082890e222e041d58b6902222dca01bc2ed0cde0684391861303960a2414383a5038e02ec21d803721c230d205dc0bb11e9072e00f88710fd902ae08482ed0cde068439182ef04d60b8c5dc80ab07920f3c54c83d100de2eec481870d28a22eb2055cb5d17760684084864105da19bc391837905de09ac33993d308460fac0e580ab07a216fc01b80ad09be57e2055c0ab1379072e0d0810916ba2eec176866f0e460de4177826b087600dc5e68059137900de19681cb006e26e44d9873d1369072e5248a430e7a291205dc037115d02ae337866304520e3a022c37905de0bb40d0826b021219bc15c82b7287211cc24c84130c8e1904391828503ce08140558bbb173a01140358056808b104c15c82bb01760b7c0228014817719043238413287219bc21d80bb07ae02d49ad85210b8e1ccca7440ab85da19bc391841305de09ac05585148177198c17186bc81570944a1c8035055e0adc15a806b11e6015c47788fb11e2240c46d830901760d0c34f81af09ca202c3eb802305c2072c8ca818702fe1e743bf80ab07ae02d447b4515882e104ca1c8c831986145460b83af00d6148602b893312560f7c49780b507ad145666182ed05e20bbc17185d32872320c209866f0cc619d403a922b09021bfc65a86e10b8d0a1608486412872068414281a107a20424320864705de0bb413586130a2a2ecc5dd8b95172e357c8d387df296a219c437854b0b1e10842fb928d0b9a2ea45d68525071514560d083d10212190432394390c2614546108c39190232146af93690fbe219c3f694b510de0a242a585f70e66173228ac1a107a20bb4084864108260de4177826b0a2a01ac17182f100ae23ac120811301c1145620994390cea0bc403a88f511f612041ef88f689af1a14a3d449982120de417682e30826191c1e7807502b2015a24bc7db11265282239d0e102110f465e68c61180a2e621bcc1090b2643841bc43c187561b8c55a438f8e02199a1c5c72d0e622b021bcc2ef05c652d40f2428585de0bb417182f10ba631846198bb91906194c623410998fe313c0d08c99021207043098ba104a2518c00f802716f21bbc63d410998fe09940848379050a2de21bccba10342099464c838b05de0bb41358379191a094404482ed05c60bc4643810f020a30240708bef025e032408e8972871709940848c7f17a20a145bc9257191a0de67028378850b071c9a78c2282130424132cc7f189d042663f85db021209943378663021a0304142810f0e0d0de62108c7284cb042460483a90182176c08b865f18e50546013813384a2518a084c5db18e6099433182e30cea0bc409980c102a2166c3b58769190e299c5358497094229a4084898a82a30544060872b056e0ad41bc8a4d14b229b444f8889108a108428a43798e560ad41e087590ede30241bc836f14690de615b837906de28f21bcc89f110e2224451884506f20dbc51b43798a2a0dbc5208a3b09fe0e2ca4b4151818205443b2836f147d05460608a3906f229ba099c5db18e609941c781330ed61d74537413384ca176c639838f06821cac337866305da0bc415b82b502a2293452c8a6f14da1d8c38387510d02227c53584bf09a229c4443889107a229a445184730932522429184d5140a04e4082813282a30d0439582ed05c6)) (q (ReplayFast.packedGroup 6 0x44c73181171fae3724a3d8d1d038e007c7e7807f01960e1c3d580f08a43081c08b8fd704de487429090e100f51486a3d8515883a3f12272c79d09bf1edc0774379884a12cc20d432da826125218cd2f9034d0bc618c832d1dca0de47708217042a3bcc77394cb1dd6045c1784499889e106a24ac5b324c605cc2b194ec891301ac90e4483806215e41f743a1848608b4a62431986323b841bcd0e11dd62f845ef841f07410c661bc8ef306325304774438f8f36018218cc3791de60c6477a832d1dca38149c58cf7045a3b8c3328da686330de4779832d1dca0e3c0e3831887bf18fc98443d18fba357a1c7c3791de60e3c18c41518c3e05421e7c01f27ae1e6c8ca438f86f23bcca65832d1dca3bac30f83ce86f30cb4772837907a233dc0e383df071d11ce121820487bf0fcc1eb832d1dca0f7c2398ee90846369c2248ef50aea581a1efc3df1dd211ce1fc8eec87bf0cb47728be117be369c1ef8ef508931864a3243df884a18d4328857526de18221e8c38f06f20fcc1968ee50b0e01ac77496111b4e3bd4013865304a218648cb8ee328c61e8c94a81c10fea21cc7738057051217d41d583df07ae3bdc05a864712990de61c783791dd20f4467b8021065a3b940e38019007a369c3c794b322de209477183e322e6483c2b382431dea109c31a954287a30f4477a841f21d63baa1e8cda7282a152c20883791dd20cb477282510c32465c329841f0f3a1e8c7718eeb10d21fd494a806b28f617341448ee711ea07d41a3891a86f30de467b8587071d0de620183d907ae0cb477281c706f23bd430c83cfa8ca369a1bcc54f0d2a2f845ef86510856106c93b8378879301a41bb43c1815e03821d0cef303aa0bc2196c32d1dd60bc41d093991de50e86196838f883e3baa1bcc4211ddd0dde606805a865b10341964367a91a01dc32581e12c2643ca196c64b009e01c41eb805b065a111219cc46321d10cb611984cd02310c667028cf686130084876803c85e31074777426987421b1c9ce82690e06300c38042ef8cfe122422487fd0d690bb61cf92c685bf1a0c1a882c88577068ca4342b98d16490a15bc37710fd04d6241817d02690abe3468318854b03d419c4299889a4b1214bc36725350a4e10593ae83ab158c977938909a2384206dc0db005600a4a9f40db80a2014c0ea80da850b01fc99d4265846e4b9a0fec071296107be038844083af0884a3d41cb815601120d0d45b0285044638c92288213257c4a58495117902ae63f80aa81cb28b451785eb145502ae331867523fe02ac0728071009e03ec08484cd08d1042601b82ef05e21114207803281f710341eb40e58cde198c15b82b501ca01b4979810d021e02dc083918718e60304646870718462f4461d80fd0dd60b0c5f783271595039605591ff05de0bc401981d700d2121ca028c2300b631cc61d823301820394082865e81cb2e8460482ed05e20adc15a8bef025e04742108327191a286408a82c317a102ae337866305720adc15a86ef01f60394afd8221230e462463981fd16f22e8460482970526486c611810917de2fd45e88115022602aa084cc730cde198c15b82b5020a040c055c70701560302072c0fb0212081c02d80711876039408180c1041e084c611889b18e503966048ba10dde2de417682e305e20adc5f7812f023a2fd45e88113190e03945df80c0821300dc0848111045e08cc02c92351876323461180c1022a04145e88bed17dd044607d86ef05da0b8c178805b00e22de45d08c09191a045408281a0821303ec377866f0cc60adc15a84bf0222016c0388c3b03960304084889b289a1c1c1528a8a839730245d08b7905da0b8c1788103022606865f7812f17a2037408e92788213308c08494c118e5042606084bf0cde198c15b82b50b821bac3838a9b02122a52088c22f046608dc02c866f097e198c3838037056e0ad491a8c3b0182308c63986eb122a249c084c2c3064e2f4407f8bee81f700dc3378663056a01b4979810d021e02dc083923518e61c1c6468bd1018250d461140b780da4692022c265008a438460e4045816e1bbc626810918c202dc17782ed05720adc15d80450f3a06845cc826b004e4d348d08111186e046c5ff8205083203ec5f4812918b63cc433c41a1808a1e740848c4d18ba318417782ed173209ac9a68bf3186d01165cc87df02123184022820705de0bb415c82b723da09ac61b8bf3040a317420b8679016e00dcb0d4111856e0aec993805f23462fa408d87b318b504260228111045231243188c5d016e05f401b866f0cc60ad40848c4f027a043c033810718ae1c1c54b86eb1229044605b804502fa00dc0848c4f027a2fdc2e086848213109cb0d40b7816e099205dc72f162e2c6a05bc045006e02dc6268059246902de629840d08620bbc0be82e303ca2dc401b866305da19a417882b507ba0fe405d8c5b084a10f427b852b0a5a1af41e78bff01ca16ac06785e92a9226fc4f089d30d0202da05dc2f10cea0f742408c5316e20fe420682ef02fa0b8c0f282b515a611bc53981891642155462e86a118a647dcad68bc8808b01142e08bf72996313a055c21b1515011662e867928f6317401b82ef05e210348ff83d70066108c022843c806f02ac08480370342307201bc1090156044462e8037040e084405d4111815604242e086410d6d) (q (ReplayFast.packedGroup 6 0x13744e19281052e035407c80f704b61a4c16e82b701621b4c4be89e723ea1bf41e782d9291627e433f82e902fa4d0c4c782ef016a27a401a83e7006506264ea874b0a52184c18686cd136a17bc13d84dd033e27bc163888f0fb221ec31385c10b8a0b744e188bb053a263c0c481ac833f275434787010bba269c155834f13860c540cf94ea8bdf17a42f786d313f106fe8eb88ba837306e40df80148d970fdc7d646c3884a066216dc35105b5161610d85848d7711bc35a46b99f9e44ec0928e2c8d6f07d413346b5804e50da358d135214a188c88b46ab883a4532351c2e924911a867e780c71d911a3620e902e8d030aa48eb467d8a32143c80c42db8d060b6c3c586ec8cf751f429c466f883e424a32ec4211ad1177e20e901080930124a2a45ab883a42c228ac345065d125e363868725d10f1e78e832720810c3e10c81da839b0bac17b83c6835f0c3c0d784970399144e1c8833a86ff0dfc7c8450d8d461a943b944c1898209441258de6898337d412990408947099c1cc9262836b06d4a70449d836a260413544838832312a240c5b10bbd0ed6105954083ab226c0ea434d86a60d3218bc73b062d0cb621283b4847708ec1964397872e1d6a1dbc06f28a10ece0eb90828763103c1eb439b8856120a1bec3972a790dd6aa786ba81171f440454373841e574a1b0c42b2ab10d7e037961e86bb55bc2d543178c261d12185c52723a90c1600b94d286070064916408588320212176c12905e10b7e21a853e85bb1a4c36683610e010b6e18182de85971edc3ef9562859345bc412956c856b1a6416c42a58016063205ac30f016909de0b481c721b9083625a83b683a308641099040839f00b401484808393143488b84ff2231066e25983d910d60f5a0ccc4ad08c6117c3374197894e55744214183a65e48ba0a6c2e705aa074209fd36d07f25594416413588064ada07ac6c70d0e1d3c38040d589a24b52069c09f22c102d68dd81ce81631b34182810110fd02a62ee927a81432ce4581830d01622b64050888f0fb202a405a8aa301a60d049d18b3b068e2bd404e91ef2a2a09dc32e8a7702fa072455d839903ea0cea069c0b115b202a49d180b515462ce40588ad916062cbc3a6877506e614a205ac0a9167202c456c80a1112620844448845110e201c5818b2f0e9a0c3405a93a316761dd433d852906be2bd41bf86c3236a0ec410686ec816b0d4c9d18b3a81532ce40588ad90142224c4108b03165e1d3418680a914ee02d41cd8aa304fa0dd48af8a26816b02a453b8b2f1606279409f8b3901622b64050889310421d3418683b305b60e041bf827d15762bd4551835d06ca1dd429440a9965e2c0c4f2813f1672128c0588ad90142224c41088910f120ad43a6830d062a02d40cd8197154602a41d9830b05b60e04513826f04fe2aec59b81b505da12143198cac81530c341a0835306ea2cec51386930152034c16a40b581622b6418a8b2f1606279409f8b3909460284449882111221e243a6830d016a0d0416882d329361a6459d8775163a1304289810b1fa502d61d982db05ba0e0413780d5157600d428a40a196062cbc3a6830d0142279425186b881432c0c1868b2f0e9a4e8458e83171682028407a8a7729462cc40cc80af026a02d40ab83c0826b0c3435c40f596060c343a693a1163a0284a458b310cfa1ad42468b270f5e01244a140b196722c0c597874d113e2c0c597889310422ce415289e5093a1d3418680f522be0b6c1d88855144e04e41be80b081eb2ce41868681093a22243fb82cb01120b244498821054a27943a6826f01ea04e44a1813514ee060c02c8aa281eb4e941d98a2706fa0dfc0a680b181622bd407a812e854b1274340874d061a128c9fd813f1112224444987f70f12208416482db274a0ecc16e8a2707020dfc06a8abb15ea071c1528a77154609fc8ae8b370b262cc224ec34f15460e6e02c894281c713445aa40b5891a038c5938053005a02d21bac35306ea2cea069c0890146034c24e8b1c86eb0d1457a829781ea0e6c14b430186ea0c02152c36305490da61898369078d0a960fa82a48d171b844f145fd983e17f2342c4211af915ae431856a8cf342048dc4673a34616249944395a3ba0e52337d0d524a919a61d5820b2a65199e31f95d88bbf18fc37885de8cc710847cf457380fe527a2a4c6a90d4e0faa24ac22709290f5625784b1251e0f542318415083249dc2b9854900220fba32fcb5116a61d0c5874631a52615742a883db0bb749dc92245c78df218fc2f3413785d20b9409b44d3862e134a18cc22502e60c6490043cf8d260b5213cc1c700320f3a0d6c1ad04f2573a13bc09d289d07260d6827703910d9e03f838683af075c060838d1ab2121c1c140738c6e0784039928b01b5075e2e38d591c0e103ca5a8077291a0f5c1e590c3004e437c634804f03ae506c02d8ea12096400c103801b02d247b43f0878100fe3cb407e83668b8f381c2e390df0ba701c410045c7803e01c4a0d805b2312400c10391912095161610b832e8af3167c0d443e5842e071c224438d871a00d41f2452da71221f2291cc6f0bc514560da81e483b714541f0820b1f1a08547bd8173040e157490083db034e076c34c92d68a434fa409495ca8a2b045c7eb85150a423e3410490e11ef514861038521022e579408182f11ef6) (ReplayFast.packedGroup 6 0x1ec9aa8092861f107c7f14093886201ec22e83e71c0a0a741c1830f04e2009c92b8411282a0f5c2a5855908b20b6428c91970f3a1e7c02187cf1002107c7e78e6307ea0b0c00d819326a22b549dc800b09ee163c59280928a333f4473283f50586016454743e787ce107c6e441eb883e38146e440f3864e04a4989879d0f6e1f7c0f580f28a2b107c7c644b1847a493a257c0092329125e2d6862d0c1d123602c8aa08903092410583272ae24baa22ec3e704f507ae00581ea87cf10c41e8ce0500f50e8e1cf91d104d5029e053820281df4b0c077438d80fe05a400d94cc8703565c0f8436b9c0a3e321b2c0430f9e4aa218ac18f1a1e347c6868cdf1a220c361da83272b5d0c2e0c795d4860318fc43e42d78f5a024212bd31501d508762d98522831f107c0c741df8d4e182a0c7c2d704ae063c10e802127323f3c08a83010f56077a180c019022a045c0828e6307c20bc403f80cb2b3d0bbe107919085af095c00c818f043a0fdc20e827b046e190c957855525a20b1c1ed85e70d220b5a16ec20f19410b5e09e8c111fb23e2c7e58dc5261e50a406584611cbd0b1e11b938a84af063c12b829d045e087c9cd81d90aba4ff40d682c70c6e0aac121841f1b92398c5fe8fce858f107c6e48f8d1cc63f3c7f182bb84a62ff2134c02122de20940309527295d095e0c782370c864e642aa938b25a216bc12b939b03b2310411a82af02e255ea0c7c18f04d20a5e20f8f9e850356b47ce42698502188c0c786251fca09c4134821d07ee0a5c7bd86cb0f1e20947e793b526da11ac7ee82b7895a117214bc2690502188c0c786251fca09c414b821c8503063c134821d0502107c1fb86cb0f2620e421984f70f1e20949da846b1f9e4db428c8fdd1fca12b49648fe304f23722140c21d04d2063c140829d083e008415b878f22de465c6e442b78aba26b40ef429d883e3dea140c21d04d2063c140841f1ef63f8c7f282978aba3f3c1ed89ad0616398cad68fdc85030874134818f00420fdc20f8f7b0aba3f3c4d6851927ea077e73194d11f9d063e1348281031e045c197817d006a10c42aa938d1f320f6c72b80df08c60b0c06582d900f622c20c7c21d07ee0a04365878f104a4ed4134818f0c26187c31282970b5a300c2aa829c831f09a408b821d07ee0a04365878f104a4ed43c988390f2e1fd40e38433056e16b460182bb031e18b40ef418f9806063a15dc72b2b0208541d5828a856f0a0410e86cb0f2620e41fb843309ee09a43cb87f5038e0adc13c82bb0aaa04f41ed845f08c6373437b863f090221f42a2930c857714646e142b7822e3ebc10a828b07560a5e2aa8fe7027a0f6c31f8296853b21f40c7428184d20a0460081d51ed90a5e60c852d1fcd0a06134821d052e045c0448281047a158c97792fd2526075426882eb0bce0b542bc4281852e0224010829d1ef2300c7be82810f1e45bc8cb8db6853b0a5cad68f74852f0a5c0ea811517890a5e08a8e5485033dd4a688e5484d309a413dc41d0a8d09ce112925284e3188c30f8fe284d309c410e8269271608b420e83f71f363e2ca5c8dc484e309a4971825684d308741348555083a0fdc7ec8f9b1f961b2c30f81bf0f263e2c41c822d0b6610cc2f085190c7e3f6a134c41d006a10c47bb807b1401095e20e8f76843b07ec10e939904ad087610e83fb1f69087610e81fa84b716ec90b84b1095e49dc947846307b508767ca825b043a3dc49c5822d1f0a52e46df425b843a3dc47ca8fbb0c3e06fc7c285b3045a15541ed85e509a2095a10ec21d04af10747db421d980e07540fdc41f1f7106fe12581c704120f420cbc3f909f211bc22d80cb032d06c634c831505ad06b61b583da833f0e346ac4189809e42920c2c69524c1042e8789439296a0ec42c191ab1e6503e620f90b681eb0b0c06ad4ff032502d605a80d51616122c58340d5893e124458240b595fe2bec2468af881671ccc39c896a8163544c02d409789aa04941d14091812e000c0484033806602c4294832f0166275439d874b04f627e44fa89b50d0e09a2059c033016214a419786250182184c1e6949913ea1cd44fc86c71c1a1682019c9a7037e2754019827f0a2a272a058c3410162275401989cb0686270c180898f0502137439d874b075a27e44fa9487055e125c07a82270202042c7c0832705e102c61a081be8067275436680b313e600cc4fa86870e021c0c05a89f90e7614a406a89a7069e270c05882ae81ab27cc36686870e021c0c05a89f90e760d942ee89b504f6137437e82e5230102d63698c03236d02ce0598059117502ce4ea80b5134e02cc294834f13861a4c16e80b10b9e0612059c9d5016a26d44d3827307021b342eb89ef01aa16744fa873913f21b4c99e85e90bfe079c4f881b10a8202cc12b40d5934e275405a898f01f2173c06a834f13861a4c0588185879e0b6417291af108d03564ea89a7131e035407cc0b5136a1b342eb89ef05ba1c044e1868722ba27d43fd87d904e1035605a89b5134e09cc321832e816b1b342eb89ef06ca0e6430189a7108e27e40f381fb016a1ce44fa859d0d0e263c15d870104fa06144e185c1069e457410e87e90ff502d61cc884703f60d944d38529069e270c34982dd01620f3c16c8315249d00ce4ea830d0d9a184c3a5852903120d941cc89a7108e0cf413f834f03f6)))) (q (q (ReplayFast.packedGroup 6 0x56b473e43298a3e20ec41c87f50f260ca47358e69049654422cece7b206e56b4814438987b6041496784c9071230b4613959917c9150601a8093027a150411b823f079a37846e78de31bb2099c6e8938d019e0ebc12580df136515e69c482eb05f607949c945418a82105c2a2c555259d1506256841b0aaa0f6c9c484cd240914663c884f580860242189c24b1abe0b46a1d928c810b1f7c1da4081810202120f8c31305a1021620e808482ff4d9c6ae412780d2049a042c085012607c420f817e89d716e421690d50fca106a22ec05915250f262dc842d21aa14620c0c11d28e505fe817841102fe42c40349187024e41c41e48ed102060c2c1f0417f84d241c40bf86130c3e18948a6914f0b7244d41fa955b0c1e451a0bfc3d708b205fc8a685b9030245bc41a844b226903d600d821501e9112e1fa95088303009c99391a3228e4acc7ae417fa32e09443ce87a300861fd4a3783e10206044c7ae8ed100364af403f809502fe06040a84269804e2172132c00b0325021620e8084848f497445f4085812607c40428265048e107c134435989e25274275426980320fdc18a8359229a18dc0fd91472ab644d20fdc3f7086210b489a92730f1e09a49838719083207ea1acc019226a058e1fb8162862b009c41a883922de1e4c8d183291eba03fc768426584ca091a160d19704a22db2132c3f7083e006485881c704f252e454f9425229a41c408e914726ce3d72123c41f1b0509161ed81bd23d107c620f8e34810b107c8174081883a381404082c7046e024c09e864303e2009c0428d851af22e0c6968555255e4b441ed85e71a7a16c42d784590d220bbc9a686771ab61e74230810300861512042c2370c8604f41fb82450032091c2aa92af25a20f6c13285e708e216c42d786910582146c79580cf24e610cc8f2878f0236047441282c91ebe4ee465b91490206021423595da8583329489b90690cee50a423080c71d8d058e28d927302c610ca123c027106a20e48b78793234649cc1948f5301fe3b1a122c643046e40c461590230aaa4abc96883db0bce3fbc2d885af0d22094c33b8bfd08c239d20f8c643046e09bc71b8e2919aa376c5d5855525a2146c1fa8021019e00641ed85e70b6216bc01d84590d2219dc3c887950f2611840219219105220e46ce80910286052c255851f0581062e21686c90a31058e164878e810310740c58e050b5a024c31591e70aaa4e2c36d83db07b2151c103823f07e6058c04082451a964114197801902d249cc8cd8791215e1f7c99181f1064e3c82122c0930b5a18ac8f386db0aaa151c9c58207047e0f641f980810a3611741d4824726460c5412287910f861b2ca9580ff19dd09163ef95eb049233541d4851b04890c5669e906f057f00648cd424787521b6c1238169057e1e443658d0106b20c9ca64880c857f0ea436d880f06b213d2123c3a90a3634f4122c0cf2a621b2a040cca3214a327c6bc9069033e006436581c702d20ea43c887970f1e43743e7880f0fea20940c6835905064ed416182bf048e0914225808082c7024c2188d2d1ff6408c7f79005019e146c1d483151e064c8c29c902d295611bc4a48b0502c627a218ac359029620543e4418b812610740c542df8c7e479a146c2c308b60324048418b9c0a10c42aa83db07b211641f985410a360b7c089823f0b8e040c06f853f051a15e42198613062a179c067818a8af320dc41c80430f2657b42a2ccef1a0214b600d91c8851b34b41468e7500424fda16fc51b07e6151416f85470a5a41148598d4b065e083c00c95e88a5b146c2969509062a187c36580cf21ce1e541d49219029514b641b883b10721f7c3fa87930a5a1b2c1d48d85062a545c69e45478b6608b42f042df8a360fcc309863f05be10cc1e6883710721f7c3c985472bda352a2a3c6cb1b0a356c6af83a9042a34f41168a9c8a8b146c6968ffb051a40140679509075220f43e5814a8a83429481191371af2187c36581bf0f2641a441c85b3045a147c2f0863f227114b68738d5f2099148e1d496188a3310b49ee919f083514560bb94e089eb3404a5c8db088bb38246ad94b920990e3608e80ff1ebd0c566c2861f1a950a36818861f1ff509ee36984f483f714fc27641eb841e47b20c7d42b2b1d049e0f084110519024e049827b031e4bc40fd810500b64bc48c38117234a045420f82f1040e37247c68e631ef6049c013838c831f107c13d818f0126045c02d8115062a07ac116822507c2398c7e78f7b07ea0b0c208829706d70b644844315831e38147dc41eb84f6063c08282f1022e0dac0f583151f3e12041f043159c0a063a0f5c1eb031f09ec049810505e2045c02d8207031e10c468883152be2343c66390c9180634340798d1a862b063c13d810505e2045c08a8431062a4324af843e7a78e4b82079c24901e50c2e161805b040e0784208941500ae0f5c2a580c308b23284ac8809084f709ec702830a853b108468e429788c615641ed4093852e063c0498069083e4e6468e4297812601a41854093812610c403d8e05052d024e22e8117086201ec0498e0503f5024e218807b26aa10c403d845d01260f9c70285150a320fd42dc937f07060a7492b8411282a0f5c2ac94ab05b2107c73193d11fb9146620f8fce8a2b0a7408282f10a32120428a45199f06194c1f040938862) (ReplayFast.packedGroup 6 0xc641ed8459241a0fcc04984ab020a107c1f08245089736342bc8d7c848b0f84276824503da3a6430f844a83db00840f6444b9d0e546474c424587c23c947ab83a90c3e091422544ed80423b747b381ed802e031c0f68976895710c425544339b1a34fc6828cf3269a0c9c08e807f276d0c5620f8dfc848b20f43e5883b0fea146c0a580cf019233d46728ce319ce187ca8b41fba2de20942769173277e14fc12185670c7645920b1c03302c6107c049851f083a04f49718551196615749aa920d226a360c1f9851b2ab60c548a38433085a184c0fd80171da20834122451f883a4b8c71a41ed8f564ca20b1c41f0066107404984310aba4d54255914d1c6a44d46c181ed02c64e6c00b8ed089574d542ae8a01047a01ec957939b0c8608c462081d9046a470c1e781712b0511b61f082fd875249f20f6c02107ea146c8a690b10c3e500421981c1106e20e490087df0f2641c44bb927304963b4400281ed0226082c1f042558a7e120a0cfc2fd05ee04bc903408187ea146c28f8835107245bc4128803234245cca2093b9277e12ac091825508da15a43568658806702040cf841f00650ade0638d9a80670adc04980330a8a16841fa955b0996171c6c4841124ae0f5c76b84590036032433981051ec5171e00c80cf23ca047408282a08b43009c04984cb227655cc3ce879f0f6e1e4c2d08d7d24ae3b2495885ae8b4325dc08a8ec88a8b132c81a955b204d00ce2e38093056e151401984cb012638ec66c92571b4256540828db2899716b43158555259a479a019c3f50a3600d40108019019e0afc9388793107210cc71d86130b5a4e34163855523ce045c06f83db0b42132c01945c781260adc2e38e2d1c0a334a2e3c5c7273238b22e3ce2d006a10c42d6862b271a15548f38e2b1b3601ec06f83db0a12031c26588ba8a8b376428d83f51bba15146648e051bbd151623780cf2b5a4db4415882910a6129caa2845907b6155473c845781fe3c1215bc41f08ae024c09e8545056e171c2e7811526fe16e46018d3f19e605a400d92bd020a34122e3d37f0b72300c09e84310baa16ec62f826918890ade04984570a8a009c601813d07ee006408b811507c2171c28d80cf24e647943c8878f0f2a04744129219277211ac15b83ad020a54ac72845d580f602c22a2cc0309aa04f48138c3107ea4dc420881151a5e151495a81051e09115e20f84568b9f104431b81e12ade4dc22ddc41126e1115e2dd8c03027a115c2ea85ce88af04f404981150b8e0fd49bf85b9180612b4010801924e61e443c78825276a11ac14b8ded176e115a2eac411176e4dc22e7cc0319b10ade15b937f0b72300c256907d19820a5c22bc16928be1dfc22f807d08ad171e9bf85b9180612b46548ec920d6006c0b49371052e0fcc208945f1afa117c01089770f221e3c3bf882500fa579c9da45bb9806377a2d0c5ad10f9151673c8c031ced067e20f819e8713045c2c24329875248ea0cfc0810126067c01383290a8a16842e385cf022a16ec1c49405020a045c1f082ef1d0e3c5400d80c90822577c33945bb8b7604546be8cf30192045c08283e11a0a468c03f879d008656822e7c5a10b76171c8548d4f24ae104474c83d70036032422c8673020a3c922e3c61f04a2465c3d187f528de16722ddc3f70032058c08a8ec9256a16be0828f568b43009c813851b07ea4d447fe85af1a5e104403485a107ad16be0b18017022a39e22cec11707c1151681d914107ea15146c6925708223b741eb801b01921164339850c8a8b006406791e5023a14360828f66871342a4034940500b641ac1039190865302040cf809307120ca49cc80270a1a381408b843100f6432402d8105040e464469a8d331a7633e41d495248a1b155470283d91a56348c1f9851b26a10ca69cc832882c70fdc98e937d02c50ca61fb8035004e024c2188115022e0ca413c832f05de43240828e7f17ea3c2a194c035086201ec08b811507ee009c049813d0aaa016c86483db020a081c28684d10652479c309863f1fe613742948f0904a653da1c4c389273215142188e05022e354403d90c91ac20a5c9c682671a820b6467a8249289515167028d3087130fdc9cc8035012610c403d811501be0e242a2851b019e22ec2aa84cd07b5151601a90ab297243248364389822a39ec5fa81051e0d067e049819f0a8a0e247208e2d19b25054208851b07ea495c2a583d71b421164064859d1bfa01a42d0c4cd1279167600d861f086620dc02187cf01ea4ca41f081031b6515e628d8d4f19e6187c1d48433246e54aa1c4c09300420064716877b0f22010c08a8da1022e04141c44545833e377a1c4c3e1060636ca0cfc1cd033d0b7e1d4952a839b08b42d98544833f07340cf83891c0a1bdc09e850d05bd067e702819e8a83148c26e83ad065d067e0cf8389046e08fc1e680930862336c6658cdd199a01ec1338ccf04960eb4479450d846e17542a083da87134e647028388833f024c2868021047e08dc00c8035086215549c683db01be01ec08284cd033e146c5eb419f833e36bc6cd83731bd115062aa85d10af114369cc8035071310c492941cd871218fc37b813d0a8208dc11f855507b6479c9c481cd0a1915062aa866687130e247028cc88713024c09e843107ee00842a0853d0aaa4e649c68389040e167419490392056)) (q (ReplayFast.packedGroup 6 0x18ac2d680331c0a171c2558d470b9e42645b295ad213912ae2e385a5095616c428f85790baf08b49c5451f804e00cc3c2879d0a3e01fc2eac66519f916c631585ad085a173c20d45a5a5c618ac2d685a50baa2d92255c5c725c618ac2d680332646169407e84aa8117022c01c44ab80f615548f383db0b62040c06f85390d22113406082d905862434458890b091e12aa2e3d2e300663a447388ceb271619941168e80828f0ebc28b81468b4700cc70f803325c6171c70285a31bea375c6688dad038e0e1c70e45d58b4a12cc2d845cf8aaa0f6c22785b0870f01fc065838707f21eac02045c79c0a168c991803319a23884ad68e1c8b6315548f3940307b516960198d29203656b480b45a3806636622d0c88125c115ee086807b295915e60198e811e1a2564831457184920824a31455b80861f3c152455187522462276c4ff2a1912c698a92c0892f125c06044ab83923efa24bc5412a723e5a240c20b042a3faa225c79b22e506e60dc857a886705bc1eb43f78b6241221fac5b3045650821dec07f01290cd66708e051cf108361de954680e718dc13781cb03c255bc03941ff8a96168a0eec69908d10536231854f0bb50206259928f282900f60b9822503ba068c90d855b05aa0534172826b03fe0cf4a064033807a02041ee820d021e4d54019403d8102041401e40f782e646c493180f7066a0dce00a802b04d50dae1248bfc810302041fb83f5083a107c6bc8e05226907b638a928e82ff15546a74163818e005cafa408187ba02040b1416d820605fa040c0fd007b107c0f6803d086602049cc8db281030dcc1ee836b089600d401e808107ba0dac049844b004200f40f6843306e605b44bb878f104a4ee42358017018e479408d91c104861e5490c95f5045e4e647b181d90c6e4dfc15591f3074a3d5c27b952a82db05b47288bc103a9112e219803d03da0dcc8d280691a0a2d9c0ea4433807a112c0f6810f1e4a0e8424b41ed883e12c409c803d07ba00cc21991a500d24e6424084ab19b207b42ae92a2895701fc09c83dd0066468c08e83e70f4212ac90c8d62886712c409c83dd00662fdc225803d02da0e8474c93550aba10cc1ed845903d912c601e83dd021e024a225c41f07ba0dac049803d08960dcc08b83a107c20ea401e8021006a0f740498481018e25dc3ca92190296142428d84ab827a0f74040855d227632a492383da890300f409e83dd012605b47288bdd0102157476483db0a3621449238ed688970dac01e844b06e60e849aa8d0488970dac09e83dd012600f41b983a104de05b49aa84338866045c1f08b871afa112c2ae959507b6491c6c44433a6aa33ca1d0c563047a4b3c2d684aa86e70f74019836b821e00f215dd1a3023a572a01ec3dd007a058a13bc07b28b105461149252807b107c01e8067083a05441b582bb04ee3d745008f0286d7121c8d2902e857742c45008ffa84ef019c02d82bb04ee04341b58a0107c2120471a436ba00a12046ed42bb845a089481742779fde28048384151807a10740a88e051eb905460a8801b007a043420e8277090e50141f09071057638d21b2c01b0577009c1b9427782a205f401e806700b6043413b8e05048109de0be806700b604340b6822d07c20b0c1b54151807a019c0868035083a05b47278ed109da3a8c8bf8e9506ca3a1201ec41f007904460ba8110807b10740b6803d00da043497891a5230e0f847ae8d831da241c48178021086500f620e816d007a393c7908f5d1a0204341228f111b6209245fe8f52807b10740a88551074201fc01e8d832162008400b8277205e157489a83db29a2032c22c924c807b107401e8cd51bf2043415d816d09624bbc11e8e09064e082c97180e704ce38dc19f824b150512c680283270962515c3c844b18042534481142bb802e008403f82770af100f6086807f0ae2168401e8ffb25c6429415d90b2807b005c01392eb04921e743cf8bfd0efe1e4c0b2803d038212c481145a1802e009c332857986e60cba2b8cd4b0902356a1d0c16d1d2a04347518365890236720a8c41d02a20e846c190b1021a38d403f841d07c20d941f3902f228e05cc11280a7229a09445fe9134814f10b490b85b9014d0e86086816d048b08b42d992d90aaa0f6c2a385e501ce4bda0a8c41d02da3a546778ed1021a12542d9822d1d4639d496c81c70d9608546ce81510f1e22141d08ed31d9e152c1224551a08a41c40868deb02da3a1469e807f209a0d947f7823d271641a4839825117f90d960e386cb042a0d922a2c10d1d490a9600d821505860a9410a82c325510daea0a841106d514fe34b83da86cb0b0c1b2879086d715641b5451f80364e1a28cd4ad02310f9e01383e689db3b442438cee82db04540b6449787ba00ca219c01706e50e8636581c7042a1e3c913916f02ca0e848b942eb842e08541f04245848a1792157ccaf22fd091624b81750e05083620f83f507ee57f46be418ba3ce06f4216817503161c0c2b88d5682eb10b41064171883a38d20b6c3dd020e058a040c093027a10c408b9293241a15741ed89ad08b2117c18c824504de08bc9cc81d902da04149fe81a302e20af415782d502ea15ec2d282e905d619dc32491d30d7e2d1420f808108663362040c02109da0204063851912ed02066d08bd91d923b7c0678080848b15744d69293022e) (q (ReplayFast.packedGroup 6 0x507a32ccdc11c3a387c6cc86930a0a56940828dac850f10441eb80f92956196421082868d2738742378e128cff403423790168cb310441eb80f9295611641ec85590a9e152c9aa925708be1a4432c86930cfe43fc63d8c7d201a183c756923324ee4a3c09287130de61b64356905504924cdca8546ad822e0cdc06082d90262287233fc1170cfd1a5e3298f868cff030416c867f1ee63efcad38e5a8cff009c7d29327202e3aec33f879c8d27370470e8e1308de14142668b3e8cb310bc32c469184321a1e08b80c08cb319642ac854f0a961a1c63d8c7d201a43f43079277251e049420d948f0b7a4152343c68704ce1a3c2378abd04a23e947e3468fa02e194c82f4687822e03043438c0b181249dc2b24687804e4c9c160879d203e3b0c33fc0430f9e03d232cc5590a9e38745d08ba31c263894237928f24ee106c2de826709822af2143c5390cb2445a0ffc25108223ccc0e0828702661fbc3f6800900021f3c3d3819103fe17d2335c4110cd63ccca5f91ab2aae15fca0a466b8b2e5052334c93f117e124c4a64667964627ac2528b468cbf108489346599f8243dc0e4959c8c7f2d040d880548c5b10846c045f7823a48ba07cc5f7021e03e2315c06704c5188e10c8d5c89eb100c2ba842b25ca04d2123c0e7030903e612380f9048e17dc31184f50c5601ec08a8fdd1b123b5c063913b01be0fec20188b68c5744ec41191530c3e102c7ee851b0c56483481a462b9c76454c1288fdd022e357431381151dad189ea37952905bd099613295a08c47091c019841f221d17deadf82468acb48f420d44f5883e091e89695bd021e44a488c909d1f861594895861909ea35cc06785f72036045c9c78d5d01be086412345f7a232033c30c82170032071c08b8d5d07520a2c3f787f100861e4c93980f121f2001c44e95a11d7d13d684e9129225618647e1911926aa104492b901b07ae3afc22c80c91c42094408b8d5d24ce0b0c27a87ee8acb3f0c84e85f71ae63f0c84e8e210aca04540828d5d1d7e51747a545f7a2320a5c6498c9126aa104492b94151046406c71083d71d7e153c87c865308b2117c00d80c924ee418c91986770ce61c4c37990d71e9515966b98fc31c42040c0898f4b17ea3afa283c70716aa1592259c2c31d7512ae80a90cb05863ada131d4bb04c652fa23cc41d22150b360b482cc882b10546af42d184a60b440f54415a87617da1eac1292aea51e403243cb95fa12ac56a4259894609621bfd5230a0d0d1e20a86d0810312d404040a7a6ce029a148c34706fd066e256819a839313540e44073882201ca0c2c6a9030906d614881b4847708ec8b640838966020a17dc40307a90b3630e866884c70f4c1e541df84220b320eec2fb03b903ce97180f282bf057c0ad805683bb0bdc13181de8107020c23c41a5834a026c0ee460f81263eca305cb5706990286050860b1d4e50fa305cb2f165a1cb4595460385da53c46e040998132541a2ffd32d00290c6e351831a8a0f4cf4a4a8b56816753a40598507126d0e2e561838b1589175e2eb85e18cbe3a9c5a787331615175e2eb85288357177c0d58af68bbf177c1a8834b15dd177e5648347159d0d3698c866b068e0d444824317879e2a2c1a68ad106922bc205dc72f01762c4418b873f1631175e2eb85df15d20d3c58645df86aa0d4c56745d795222aa41a88a9c879f0e9458a8a8a858f4d0c1e785e681e7175c07994c10bbe384c8068e051aca4154163908d2bfa52e22efc4cb01e61784a6085de8bdf031c00f8c648bc3530470280f329f6530407982c7083a424470b938b107e08b41f994b920b117763a383470a51175619782c31b29171e02d80fd00f516b61f992868a9b047427f854c8b4b1f0c3e087b722de47322a6c8850f8248ba276c11d2581139628880c9050912ae1a88b3489030b6434c855f07b511c62f3847126f103ce16380f2855f047427291a281e74b8c079418b879a2332079c0330b5a1204255862b022603cc0228c51055e42742168175083612cc0c542af806638140798d472132008424084ab26da20b43d28df525c203fc78e40f3890212ac70280f30b5a044c216841b096618ac9ee817507ba4f4c0c5c54d031503ce24084ab01fe175c2d28033090212ac08980c11c0a0abc07984ec8b4b120408384aa81e700cc06080f31ae6406c332906289db370403d8e2122fe36b42768de68903041424080330b4a37d22d8d36d07f220b43cc8e0a8b4b120401985ad021e4dfc08b80c10b4a37046d68e211bce54342828e1c8b4b045c06085ad26fe043c1168dc11bae36b40988e212482047c10a85a4890300cc2d6802709024dfc84e810f1f2e045409293271d221e8490c86112131120608280330b5a38149bf810f00f604542408d7322323d2c7e18ebf07f24ad2240c033022e03042d6937f02620bb407991a1045a1e8492088c52432171a079c03301e612042d840f3804e00cc2ea92e10f3e20042ee820901e5175601985d51e19177682f936d1a71173e02c88cc8b8f08547b994fd204116c62d88efe8117006404545b181e63faa2d2c497079a08b450742ed824a0bb22d0c0270b41168ead887a08af32f4c5e886768a3f078c06c42af895600cc84d92e32032387c7028d710cca0abc83041c98a0a0722239c32508e5022e0e387852966022c3cf44ab8b46) (ReplayFast.packedGroup 6 0x33c1f8cf991a92031c74943dd8d4e0fc202fc2ed00bd0d8628282a18b4a48ba0e4c02b06b902fe07c80bf06c207241ee82a1021e00cc049910324ae3ad4aca83ff820a3d021eec1c906c203e405f82a1006635a41ee90130032440c1fd810f0126033cafa8e1887bb00cc6b4811706334a4c2ae938f22060c6475a905b06d6386217dd16f178d0b4e01991088543072405f8271806657120e4c36101f202fc1508035005a101413194bf00ce4d5441181c926961234335863f05a6187c13891411dba565428642d387ba133459482d31695072641194bf080a00b41ee84490a7219ac258935507b21a5401a8b2916960bec8fc81c905a72b9c44f888f10620ffc169849123562cfa150c361017e03e427d840307ae13d4087848d00f60414266813112a62344138811f054113ee05f8361080648341eb84f5083a360c71a902f226a45341fd82788963187c35544af99e635f40648d1c894b032c731448d8a0214247e7444989f614247eb4361883e02fa194c65b0b150bee594803508d218fc2268ae7167e227c248856e85cf0b9c13542d3965227cc2528b4a83ff19441b040bf81f202fc0ff8fc505f60b4c87d911b0652495c7118ec1066f04948d087a124321842194d0fb223611bc7e291230d6a388a169c2d3203a3f14a5d8405297e152c22c8e23024a208c335912f063a1e743d080430f9e486442983292696045c2bc8ec086533f1488d8505224614e4a818b2502850bee05f80f903fe0b4c80e8fc51aea071c88d82bf0a0a43ec17d8403113a0f5c76084590f6a04147a642fb9aea3f1488d80cf0a7201ec24642d3a6aa3f146ba931721f6446c282936d2b5a209c4158ec1008648649c7912305a63b0408982fd01810b4e067801708b64ca416f8f4d059f040c1f041ff817e03e40ff810701fa019c0878ec11e9a098c89190fb1c46115488d41ff81f202fc6ba810701fa388c76085211e9906ce258836682cf40641618ebc82ab168c8d040f5892227f205fc0f902aa02fc20183d701ea13d40879317095e10840b340f588060f5c07a81b3113a037c03d8105099a04c430183371156233ca9784a11f7d079617d85648367100c1eb84f501ea108498b8167a032449410b81c70892387a07ac40307ae345427a8d6f1aee141430c84af113a037c6758287065102fe0aa80f9017e03d4087816682d71e6c943416781ea108408381fe81eb15741ed8459241a0fcc07a816b022e03049c782d32a5e059c87a8ead0a0a0b7c3e187c500861e4c638416783664db4237882b1052059a0d9d38f2a5e3aec00b95f51c3905ae07a816b07b61164adc936d08de20ac41495bb02cf033c28284a681eb35946b78d15095e56642d440bf82aa03e405f80f5021e54d40b3816b884243da0b3c0210b6256e207ac421021e35c205fc15501f2176c05f900d202e19fc7b9936d2b5a14144158e7110a603fca7c8efe817f06cc2ed81150032071c06f82d32a5e03d41f9942500821e443e780bf07b611640b382bf1c25059e75d87b5020a3d1a05fc2170a9616042ca8599032202fc4c98997132a059c0b5889f0c3215aa07ac2d307b20f5c2a5845901ea0afc75687b5020a3ce207ad52f038e43d475d802101e21e4402187cf01ea1a1a0d9d5350bb6108432c409b859e026c0d981e48cb3445c87b82bf1f81176e25781151ade34542828d6508de33acad285a9820a33f22bcc0f5018112be2108d70891b22ec47190ef28a911760f285a8866f04c430188d0850f032414342d39a2a183c72d95ad1f7d0a1ea978d6e83ff445c87b8d712b5a3af20aac0f9050e19ac21081548393044c169415584c6208c3159355066e117444e85391f82406489281c9024a085c30c8251146207fc0aa8abe88bb0cdc411862b0dde10441eb845907b2153c9aa848d08ba18647e3901f1d8644740648505022e030416182df08ff535c048445d8d2210449aa83d7005a18fc13188230c560f642a5847f2aae159c22e8f731cb63f1c12885f510de21d408b87cf0f4a0304257819288bb049408b80c1075251cc128901f1d860b0c22e447f8d2210441eb845f104618ac9aa91ab08fe02f408b80c10d4615e47b981ff1f8d15e609283a91445123629c8fc1222e449407381c90c3206145a58b2909222cfa19bc263005a208c315841107ae4d546e08dd71c3a387c712821724ae186431f8d99066e045c06082c3091a2b7c2488aea866f3874064850507ae46ac194c4cd13e50a1e20883d726aa03e4143810700ce043c086818f018252ac2108ebd203243dcad49116850f108407c828708220f5ca5593550652495c29c86b1203243dc7e0846f0a0a085c4a4805915490ca607c828708220f5ca55861907b215642a7854b26aa1964349845f0af243fc63d8c7d201a183c87a8ead21fa4a3c2ed801b024a03243798713230a0ca482a82490f06472a194c117066e03041948f388af310441eb845f08b20f642ac854f0a964d5407c85791f92302c6048fc71ee63efc72d928f0bb611bc3798713230a1a5c08b833701820b6430181310586286a2bcc12523421e743d080430f9e4864429857927921a3a2bcc11701821ab42dc86bf1d762f445e98ec50af2551493b86f30e26435c72546bf81ea184480b46ad9d8603d480f46938a721ac487b8fc11d7a11bc0e48125019228a44f48137826e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe82297d317113a530420f90b72152112474c83fb019657d40878f9e83cb100c2a481e48a1310c40e584a489fb007c12982ef1ff22ff473544a5a9821292253c2252111129698b837b091b402405843f5805e10740199091083e530485842f3826a100c35483d7248e13d2017c02f083a0fd4179848c865708844cf42f3a7320bca108c169042247b400d832a894700cc6b4448d8066359a23dc11d00fe0c9c6b1923901d50fd620e802f07ea11ec98b848c89370474a47448d891a045c0bd810f01be4e6420183d7083e34bc67984af07c235f4161851b099a270a246c10f083e530468e447b883a00bc08a83f488d704746b143f5883e53046c142d380fe006c16191db0f721eb404a849b011900be20e802f07ea10c407985e9083e11ac169810f012600cc75a81051e822fd414c446b886203cc019811522110fd60ff802e878b047499582cb0f390efe18192bf2ba105ee16c84630a7d00be20e802f02f6107c01983bf273238621dfc105021e024c08a8033077e2fd49cc8f40877f00cc7578e490a360fd20bdc3bf003e00cc8859101083e0fec884817b0126146c06783f11e7a03fc758801728524abc82c420d8a124ef2097c20d025d05ee09c926502f60f12215cbf51ebd00be20e802e87eb033c1f8c11d26624d7a017c1cb083e00bc08783f1113a037c1fa42b7819e0ada1fac117021e4e64201920d052e0f8412e8e2d07b20f5c16c83fb07e90fc608783f1113a037c21544498032005c73c442b822e043c9cc8403241a0a5c1f0825d07b20f5c16c83f507f63b245fa85ae87eb117c20189bf07ea0ccc4ee43f5880610a4256854908364a3c36486d513c60d2c4e443f1821e045406f8117021e4e64201920d052e3f3c1f08e6304ba3dec16c83fb058626fa1eec019002e39d20bdc22f02f50f167ec92f3229905ee93292f3040e0884817919120e100be2188403298248341ec83d7229a44d471a8cb3205e156422c83fb003e00640bd8fd70a36033c93895f523ca50a43ca9147023a41c441484291eba088425390d5020603fc23580df05b200ba0bdc40307b215642a783d7241a530407e810d24ca01b408383e1044205ea1e1c019002e39ea1ddc2c3133d07fe0e581fe873f1e4c98d437b8852100c2a48375880610a40cc83d686e71aa41ee4333891a0ccc28d8fdc807f01fc161803e8667123489d43238c26186c07c42ff80b6044c12042f788920fc40658e5685e700cc20f8d68805f15dc01742958852435212ec6a1019e1292096d0ef0259095607385be805f10a41f683eb26420044017857f0b06097417f8323078a09520bdc2d901ce061419484690e0e0cfc2bb8451069a05ec1dd83c30bfd088e11185b30ac646c496f829526490b5e2aa83da84c30b5c3f041ff84c210ac201854903fd098631b842d080604d42ba854908f611dc3288609238a1c7c8ad928f0b4d07fe31b840304c207fa160d2ef0ac618ba14cce1b01e6386212cc40307b2153c1eb813509ea05d40c24203842246420bbc2230275004e5e1822b0b660fd41998203002605dc0bc826b29c20bdc172839f25f61bec1bd85e483572a1402c88f2830713fc0c140f78c320b0204cc23d236205cc07b82590946046404c8372830704940c1831c81af0434315810f01ae0cbc70284110356019c083935507b20f5c0c7855901ce1c1c2b741ab9c0a0dd206bc1ab05e60e7479980d7053215f4a5d4299880a00b4aab8299297d0e762c994ba835714bc0d5839d021e387a1cece050356108471141ab821e041c06082f31c0a13f43278411006e019c07e935507b20f5c0c785930ab2163c19480e700ae057c06d870702b21dd438e839d035616ac2d490f68b57108488d84f9225116a68928ebd1e9215cc89044fd8a5e13f22d1ce0504e113f608781071c0a570417986330822381401b806726aa0f641eb85450b2615642a7857d0652039c0af84eb030a13f44a8458ba7764d4c8ed45798dc61b94858456f8066424c8488ff5286a3a3a2b2c12900fe55d4ad180ec8967174420d44b1a4da3822179ce050c5612c42b2862b021e0bcc25986250962019c086856e8967043c9aa84b122460bcc25991c71c46104487d8c9718e6446c03380fd020e0f641eb85451e9a3b042ac854f09d6115489444b3821e12c4179872b224604341f087050dca0eac58991d9169a143c88d44b1a6aa0bcc087872b021a1c1420f810f09620bcc033810d01821b8c083810f0c420eac589815902c227fc5a684b30cfa405a259c0c10822063c59a8aed094212ca07ac667092603d22b7c72b0e0a0f84019923112cd0bce179862b0a5f38140878270877f00cc70b43758af2426a179ce05021e0bcc32f913085e715bc033810d020e14bc0878411282a0f5c34a832901ce11a45aa867501b60bd417983bf06e90e9e1d381c50505123e24784a1277115e6210909e8adf381407c456b80fe433227dcdf502523c7207cc0f9017e13ec84f856f1f3e15ac85485791e4a565408a8e988af313ec05f81050ad515be087856b8b56427a2b2d09f0066424a27dc4fb017e03e42b2841f1f2e37d484c85050ad642342bc8d47019e15ba2bcd0990a0a37d49a58e91019215be08284091e3915ae7cb8fa52131159620f80bf09611436201850c89f702fc20f84fa8a1b13d41eb44fb821e12c6210909a8893) (ReplayFast.packedGroup 6 0x15c6016900c8ac300b487b4543805a43d229ec02d2119146e01690168a0300b46b844ab805a3452252c02d1add128e0168d46893300b480d448d805a3fda23fc02d1a5111ee0168f7288f300b480c4477805a39c2235c02d203d11960168c22886300b46cc4429805a389220fc02d1b8110760168e20880b00b46eb43ff805a38721fdc02d1c3d0e860168e12873b00b46684383805a388a1b9c02d1c4d0db60168df486d7094c10983272ae201820b5c01f02d6483a191c42926890c3e798810a853f51eca72829f0d5d091e33882468533063c477427196c2282a132d58903d5017e178807f110a476c3e687bb03261e84004805e84230cbc2bc84dc841b0504a6b808c8127040c86f40878192099201ec63b06d900ce93393690fd900be0828115022e00f2016c033083e00bc01685e90862083414c402f841a107c218802d01e600cc8818431005a03cc20f80332b8610c4017808701ae024c20f802d01e600cc9aa90130822495c1eb8eb508b2032400d841d07fd029e0b98225014d08360168823005d021e043802f086200b4079935904e104f683e903d1c863b7c1b28f68810f00b40178823022e00bc218802d01e6043c0498033280a01a408a805b020a081c04390c31c2a415c1c08f3a810f107c1f08f411d6a416c23d8e18805b0dac043802f26aa00b409e841f228104f609e8431005e035c106925708220f5c22c802d061e372c6ff8de11b46383c28d82df05860842187c02f041a10441eb813d24ae1164016830f0706572419180c900361074064851b058602443d687c505be0cce0828f26861f00bc09e843101ae00b41874323883e40ea108c0c908fd04f61068117005e00b4106813d00664d64a028069020a016c0498e1b219641747a18207070104f6087820c805b00cc016412b88c6117c0cc86770de6461202ac07f042100b60178e05005e4d541ce802d041a10c401780d701260fec92b841f2126440c8098eb51c32094428d86270b3900b60179355005e0834202802d06e610c406b813d083e04ac1ba811706460ccc02a80f90e564fe41e6853d161104ae017820d297e10c406b841f080a00b49a5863f010e0f8412084d1099a0054191833300aa2a9c57383551699021e08b820c802b4d2c01684050852480c1f6812b002a0414043439d805e0e7420f83a085bb0b740f5441da652535c23543fb8c3e185c1b5909285bb422c16e420d841a168c01743c380d257821d0c06900b608cc1f09187234a404c82d812706163ad2106c20d06d73814017420d86d60e841ce841d083e45348588fd7228e10c471a831d024a01543d080f910a60832191c43106450e8618c802e873b4d64017436b805e00b4218846501ad0156017840507ae0f64016839d0afa01548d5955686331014016842907da11dc90183d907ae1a542c18469013e01520a8c10d02a109de0868276805f107c0174135826a57e41794301838e518a166c0e708d216fc24c41718c6603e2017c1710632128c019817106322ddc01781d529f500be18c81711a4e0c640b88b77086203cc6b58bf7005e15541ed841d1ace045c9c481cd1aaa0c0469b82cd1ad90c661b583a10786045c017803302e20c621e1c02f02e20dac1d08033202610c488183fb0786444c14c94b927b2416c3c985b910724dfc887857b13510f0e1fd803304f238621d0c03302e257141b5c02f006605c421880f308f20dac1d08115022e40541e190cb0956071c10a81151d6e20fc0e6910507e64174065816922f10dae017861f08f200cc0b8883f07424e341f981cd091a12947378fe906d63752252c61f006606fc13c8de488f300cc0b8843101e611e4252802f006605c41378431083a08ec88090591c2e421c1b58eb0894b05c40178033107e0fcc20e901104f2385a246d00f037e415a0b8d317298205c42468bf7094a0bcc6c644a5891a05c4a60889d19e6336401782511afa12946c485010af634bc08b83e10c4e043c68e44a5891a00bc5fb826f08621292246d4c12bc605c698b8171086200bc1378543298212320b8d3172982150c0178171003e2fdc12c86ab0c3e15841fd902720d6071c2b845a78b4e033c0658e648b4f3b2c0638fd08ac309e43464543a98200bc5fb8403241a150c179837b113a045c2bd8561003e16ac90785a90f3e0bac2d345aba2a6450476e83fb0a024fda2d4c01f241e51943cf81c70b4f1e4c81394d11cf115862bd8ddf1c5a4f6c6d081c707f6032c9f9454388060f6490694c1005e2fdc2a18259005e15ec13784310ac2016c03d810d02e21a340e382eb28ca1aaa2b0c20702e21aac2bd9465038e1a322a1c5590a9e100c1eb8bf708520a542a4818509d60fac2b3857d0b061aac30f85431bbe38b40e383fb14e90b9e17385608af709bc21886130c4a02fa2bbc1031a0114be2978d008adf16cc11685e489bf1a7434f85f887030c9c08e84df0f3a4cac0048007070114fe2108d788a5f566c69e43f7a0e23d7481783e12b363b4218ac3f70a8e43048fa402f805e0c540198d45083e53046a74509879a15044eb43f5a97a486a18ac02f062a0fd227ec07b01be22ca18ac431062a03cc01981cb083e0bcc8494315806613f46f994c1062913f6019850909fa0e8433744fd8066142484a8431083e424c2bd90c9022a0cbc27e903e8a13142429743a1821e)) (q (ReplayFast.packedGroup 6 0xa066778d2d0a5e356a06ac6b107f6194406a82810d96035c2808301020e1a5a180d20f0f3e1e4c00f8017019600e40e3931708f10a060838697016e11e40368403021a461c1ec80c10b7e152c16e40d58ca20fec08385610d621a5c06a86cb01ae14040edc3f902d5035634b8561004e01b40869187234a03f40608479017b16fc631861680bf043c05e805f29b6017c06a81db1b76101c21191eb1b9a18742c38cc71726438414b83d71b6e117c0df81e51b71076e02f80d5080e108c8f58587107e438414b83d708be0a041888251062e34740ed8fe51ef6007c30e8300862f094430c831707ca2da46908d1b03ca1c3420a8d0c862f342c7bc8f7f003e5182188c1cb1a1e13747cf8f9d03ca007c386861506223e02140c40707b20f5c22f90e107d220fc211854923d6161c9698323006e4a3c36486d5022e01648eb817b062e0f841978f6f07ca344202fc0d5083e193c32d805f0956007c90781150f3e1a3c3c9801701964c5c01c81c708f5017e92b868f18124d5423d82c906561aac06a864f05020f6441f86e70712152c20f810500bd0cae08b80c085934d541bd801485030fcc20585ca81ab07bc06a841e83df108c203864b03dd0356327840301aa01a4255883f23ee0a5c98b83d90dce045c34780df05b211ec2a580c101960b0c16e821b065616c206ad2990956007c3a740bd81aa0b241408dbf1b86122c0358cc7079e370c06a848b00d6103405e459b93b652ac1eb448b9b7e370c06a840d2706371c23781151b22045c6de848b21c20f5c1ec817b2c1236dca5584450586163c56d849f15c1122e06a840d022e36f46df8dc32706371c23781151b2243841eb817b1b6e52ac9e743cf9b8e56b408a8d9085030354245806b0b360a0468b8f99107e3f3c1f290e11ee90a062cd80d5091601ac31494db079e20fc87083d90a960a0432c8d131f720f947b8465984a2465c1fc879d0f46346c68e8d0b10d21fd443986191106085c144928d0e1617341d28d210db6191cab542818502395a05ed1f7017918a6a6d806b017b037c9698037084a12b420d8525240a0f5c1ec845f0b1e4a3c58f86cf23a602f4a35459b881a03521e7c3cf050205ac68987371a350a067ca82811a1d122e06a81150916037c2069383022a0f5c1ec9609020a52ac22282f10b1e2c7c7cc8fb51cba15cc7e6448b81aa10349c1810502620bc408b81150bd243841eb83d92c121164a5584d1088a191c2c786290b260f3402b805301860f0401582e50e4e09ac2cd80a11f323f340ca82510e1a285a050c0a10bc202d424587470e7a2d222cdcf7f1fc2399c00d84fa879f395c72c87371cc10c86a4887a885930354154c64b00e21034b048444854701c4325804f03c20c848bd40d5883e193c307859b05460aa441f80d4855312ac1fc85ca81ab196c3738619083e09448fb935507ae0f64347847b08b2152c10b801b232e4f2c3ce886900861f3c08b85cd01820d4406a42a3a3ee009c327865909560fe43a7868f01be032c943878f22de2094164917307c6277c2f882a905460a5c90683d7022e27944e9810505b213440609163079d1966a6a9405022e11ec2d88105022a03041788c630d1d166e20f864f07e6166c20885cb8cb6107c255816b022a1a3a2cdc59b27321b9a2cdc3f30c1e009c208811701821d3c2cd81150956009c327868f01be032c943878f22de0b249a685b10442087c4d5821b08f5166e08b80c10956193c15485910b36192415183db135a196426684d10d1e037c37180cb0b9627dc3a689d88e9f045c0608115230e04148d2868f0b620bc4631847a8e9710340f080770c9643cc190c057005600a4190835c88931b6437d84490196519a3a4c53d07f2128a3a2d20f0f3a1f7c3a1816b0e4a0ed61da85e48e8718ec1da86a08e7709e423b816b0a351cde440919689f701fc27d9328877b0ef427dd31523b500360b2800c805b00b427d4167805a059a143c02d050d0f1e01683c6892f00b424b44c1805a13020e8c02d03a1154e01685528e6b00b4a974733805a44ba398c02d16f51cbe0168bf08e5b00b464b4729805a323a060c02d01811c960168f468e4700b463d471f805a3f1a38ec02d17a11c560168c3a8e2700b46434711805a326a387c02d19151c0e0168c0a8e0300b45d146fd805a35d237dc02d20391be601690fa8def00b483246f3805a44a2377c02d22611b9e0168fc48db300b476046d7805a427a369c02d22350ff601683fc8da300b485046cd805a4262365c02d21351b1e0168c508d7f00b489146b5805a3232358c02d222d1abe01691268d5b00b489046ab805a3f0a354c02d22311a9e0168d728d4300b4740469f805a3afa34ec02d1d851a5e0168ebc8d2700b46754691805a2f4a347c02d1cb51a360168e908d0f00b475d467f805a447233ec02d225519be0168d768ccf00b4892465f805a427232dc02d1f2d19660168fc88ca300b47e0464f805a3efa31fc02d191118ee0168e4a8c6700b4786462f805a36b2313c02d1e9918960168f4e8c3f00b477f461b805a3d2a30bc02d1e9118460168f508c0700b467e45ff805a3ce22fcc02d1e391796016905e8bb700b469c45d1805a41022dfc02d20c116c60168f868b5f00b46f345ab805a419a2d4c02d1879168e01690fc8b3b00b487c457b805a3ab22bcc02d1ac9) (ReplayFast.packedGroup 6 0xf5c22c832b0e4a1a1c03f851b00360474161821b012a0c443d4940522de4dac36642c9808e005405642878032007c0e393008303180c1c085da82ff1cd41438692815b0604082813929b6037c10682a9081a0f5c0e9854f0a96532c14b85e9015a099c0bf82c9022e0f5c120832f07c2094410b84cd150e26742508a8885930a5ca6594db0272037c20683d703a6152c154820d0a9e02b40bf8459022e0c1a0bfc5e904ce11641a082d9048213440bf82c904a20ea410a841502ca0eec72842c985923c2c16e8e4685930b246a793b31d310b261c48381077639fa0bfc3dd059209444db899d06aa26c2056c45f08b2045c0bf832f07c20c1c1f28b7319f62dd46739277247a032400d8673015a3552183ce6d1df64ecc692417f822e0b6422f84590a960c1c0bf821507fa10541ba8e50882b0f9401143fd8752094408e841528e6033c064861919e505fe0bf8f251c8e0e241bac059077505fe08b845f08b2047402c84c906ea4ecc1dd858502fd0dd60228ce51796006406791e5247a0fe40568e8e860f0f74164841517c63c145f280f724ee48f40568efc8593033c0648ce0841b10341eb81d307d24e0cb0494ab088a163c58f4181827217a4106807b022a016c0828317022e081c060828904a20ea40c083bd219220fc13383f302ca0e3a0c0c25107ca18640c086028513128c2fc8bf50d1908360558105022e03049cc820d022a0c5c1de83cb0436094ca8587870f460e04030801f0c05083608b80c127320a5c09c8221022a037c16c8317077a083410d80190e6a07a41dd86910c761a7c08e837523ca0fe42bd418f8752094408e841526ba12844674165868204e408e827101a30e540d540658df61bdc36c86f906ca189a00ac1390bd21044a0a83d7002a161c035947b27820a8cb04811729561114323858f0a8251d405a401588220f5c22c94150a96495c70280d300ca03440b286fb0dee154ca47812504d21bcc00a86f882cb50542a5841107ae116401a8023065500ce092861a8047186412880330045034601a81e7022e030401186d901921054082862680470ea41288619043203dc14494730fde1fb43f88125023a048c0908869101e45bc3d388030b9a018444185f30bea1b8c36e9497004a2294453880910c220bc42083310ada0ff432a865708ea008c06884a9060e0d5a032c41107ae117c22c94150a96495c70282970396123434686d701920e2403285d121a6523c29e81250592197a032c48d07121a3436381cb022e48f406082c301221ec43d487d522de45ac0c980090016059403281050bf1019608e806508e603aa069c41107ae495c09c8069280a07841e190f322fa04140c784d100ae034c060441587520474934936a871f180c31d801f071e56321e0c6930c061a9c06485050811034e01483c101a60b94305440b819e032466243f784a2071c90783a9042a2f521eece6b1df22fd4691425781920b0c4ba420d8c061a4c08e80c900360b0c03f83bb041a56841a28256879f416c75a8c631e810f2e35085db17ea18ca1ddc0c907750ef637e86d917ea189a18bc4770c3e2fd423f43118bca0e0439243018846581c9cb42818c9601dca404261880e4b4a06ac64b081a4b4a054c6470a622cfa050c6c30761021e161826103d5015610d8086808f017c06a80471b8a02847cd8251081a20fc87081d307ae3f5c7bb83e50c323464035947b0b0e3edc01382811cbe02a4a0b81031f16015417840a99fae438405482408503161c7db806b081a0f5c0e98fcb2b6a1184adb8057039e164c2cb844101ea1094591846f1fa902a67d4854f0ab243847bb840d181e3f2c04482c301ce11a40c780a9030a0a047ea846f15be2b8c323926a85033ea47cd832d06f23f6c1e681f707562aaa050c04f1cbe506c7bb807103a6461c02d854b1f1608cc16e8fa8808f017c06a828121c2011c6fc8ddb1c52041c6ce8ba900de103441f81d307ae04341db8e350a9e4c2c07380e31c1238cc30c818505860c8c70b846f15be2b8c32384b0808f4384083806f081a074c1eb810d076e03f42ac930b08d211341808323008e42947639101226615cc7a9404780de10340e983d7020e1564234844d0646116407e83b7021a20fc02380a106223a5476883e519dd0c4618b83108647108c91a857d07d50c5e18b83e504f20fe48844317a1220cbc1618ad28623006c6ad8d010586057e03f83bc814342bc8a383e51b01011e20683d7020e074c2ac8469089a19d4037810d107e039c071832901fa0edc2f4954d06be036c390801d008e3a547678e4f1daa094428183d4808f0b943df802900360c4405080470b262c7c0b080bb1ec2137429482d3079618648a740a188b2057c02b80c301a6028427d8f60862342bc8a38d5d2296094416183ab0dc62abc1c98ad086033fec73a902d0ad63c0a140c05f01aa041c0f7864b1c1a0b441408e171b3a38a466a95ad1c650a06140806f020e3b1ca0d9023021a03f48c390d91ea6566c8344281881a20fc14042d18c9601bc20981e102be1112140c64b1c1a506c0f7810700de17a4206810d07ae03f48c3871b088a116407394ab07ee056c0a98721250a0a0418083111daa3b3c7518e850c2a0b42188c0cb06220fe48628f3d2b364162188c9df13b625ec4f2861509b2452a180c3dd1cea40b478180cb09f5))) (q (q (ReplayFast.packedGroup 6 0x1a5c1018bf50b7e185c11081030182059c10d899f041f4c2c16c869907b5076e0c089df13e610dc45f41818c26552421a8439117505767d58528829f040c060412785921402032c12727360192093c065009e049a06cc42521a9003e20683d708c2074c2a785590c9601dc14081e122f65394aaa8445084a015c007956f005600a40e794b70a7603641ae8717235247840ae9184824f053c032802d024e11fc2558181255e12a20c0c1130182176c10780ff030105761cc82ac829f0194164804f024e1402032c06521c201940a7802d26aa12ac349817f045e116c0ec9317043e15740d485790bb60af49a685890121053e023941b29aa14043988117020a100c0ea821f0182180c1e5802706d61bf2032c065029e0574016807125e2461c02d8233081a074c1eb854b08b2076c11382b90192108469f808707c1089e2108d2e83b734346888d0b05ba337a09ec29f0279057603b802d0bd2098c3a5414f80ca00b40a780df08fe12ac349817f0a22116c0ae80c1051a021c21087ad0bb61bf43e2884d0b6608b426292d905b254ac1a983ba82bb12ac08182850c05053e702802d280a0f0c060814f09f6055c21086d882af032422d8421010e1bda0a7c3c301821a3c23d830b0b610196016804705920194038814f19de34b48c3805b019234f41198d5b05ba4a94043414f8bd2019a09ec4130545019e14f874a80cb11e4280869707865014060830b0b7d00b603294cb03b6019406b822704ca2804a11810d047a03f40ae8157029e421c060801f027a019403385e901b6099c26080610f3a010c3ef82e709f22a2455989b514260d140658129005a0a4c72242e78d3e0d9c30d4265844e076c083806500ce0b9c08680c106be20fca6083f30e7612342e882650a790d7e24c865f07121a7a173c06501ae05440e6422783b6035c03280670d4e128c1288227210e03f434993cd0c05089e03280d708fe128c11390cf045a176c13494c10af1089e06b847f021a030434981cd0bb6566c2a441dba5e6019209ec139008d036e2d9822724c646c40b9917707320b9a032c4b10272011c25f8065020e01bc06d8067021a03f41f0813d081a48340e983d70ab211a4226832306be076c14d920f0f3a1e7c400936d20263ad40e3855a83b7443c76b81db216d0a6e2879092827b12c4032806f021a0f8407e8139008e12fc08380db00ce506c8c3840d03a607bc1eb829b0e364c2c1af80e702c21c1400f833f079e0fe409e86e515ae2bcc1a18b0086bf35a46828d8908aa33ca06dc4b1021e0194086954d0e0a0b44209858707c203f409c8047020e01d403385e9296a0ec41af920d0ab24c2c19494ab01ce007401584690e4219d406d82e50d7a0e2c27c83d51d6a3d042b2911487ab13e428782510a5e39441ea8ede8a5f11bc22a8f051ed20b0c3728ae28a1f3a6422a8f248717019c2f48ed7216e40d48aa82510586143c1d586e50716058456844fb88421bea268c613238e02fa032c0650272011c2548139008e019c07e810708421bcc36c81b30c4d019606b8069234a0192033c4d100ce19047064067821a041c27d806709a204e4023852f01fa18ecafe816a8a5f483c3ce87df008603040748367039a1d0a033c4fb09a2019c083852f0a9303f4301452f8d26030403f942d039a176a27dc10700ce134427d801f0272011c2a4852f01fa4bcc2fc4549a5e61a32297c4fb06ce1c243ca852f25e653043a4452fa50e13ee97984a289a313642688139008e13ec2108107241e1e7c3c9801f0db2112495d816a89f704e402380670951134626884d9881a0eda268c10d00ce04e402384a9099202dc03680c1003e04e4023918701fa041c21086fb0dee1b646318626879f0f3c80944c988421b5a258c139095f108402344a988421bf2245c64709b9019e2458f3100ce469406b448b9e62019609c804701ae121c08680c100ce461c131810701fa10840324013a826004a04bc72b012d11de00b93848647101c19143a784ba12ba17bc03505ed091610a83a681eb0fcc07a41cd839a09120c4c1890d610c062008300817f09bc05f434788320d1a14fc077053d11d63ba85d6812f17a404b430b80d20c2a0a9c1530cf5069622881a488e724f49f38954834f1b2437f41a383464bd40d34403a62e15e2042c0850f3906ce09481b287fb1084849438b8bc253841c541bd8abe06f215cc42119e50996132936c83930c3c20783b10e364a148bd864b03c20ae40e4429588060f5c1ec8295218d0fde24c861f0b4215c21eec2ed0d550e26065828686ab045c209806b2706161c09c941507625824a5584450c8e163c2a083cd016907d602382c9020a07d2181c3a9042a0a0a0fac1f5060e536c1838355022e0aa41818ced1d420fdc749430386060e24063828687130c0c12885e91ab233fc1d48215279a04740b294731af6099c30c84ad084a47d46be43039a923c7c1d993b106050d567808e731a5604749af80c700fe1e743d080430f6e486418280eb02820d0c08b9002860f0c1c188c1050e490c1e252811d26be1e7408a87b725821a1a0fac1390bd20c1c2c3841300d651ec08282a327060654098831104a2231c13381f5119651ec103811700d6104c1d8960909a2111446888d70c26191c2ee94728623045474990a7211e256478f4307820a495c70284110da6) (ReplayFast.packedGroup 6 0x3c8402b8029039e04740ce85830b2e0bfc58f8593251e078c06c90af0262039429d410982120152072c46f0e2e0392101d47b00d652d41d8840f033a027c02b4109840601aca5a83b1081e03fc230809f2b6e015c00e81cf0b06165c084806b00ae144402085932c3619a421285ed0bd601843d0885308423c94a9090b68407001402084211a9d0156101804100a9080e02084c8834b01040028e05094505ae212918e80ab04543654005800a532c00290e102d60154023802d034a080c14383e504b906960b58055008e00b40d282790405069602a8047005a0694101c4211ef506961fc816b241e1e84429879d0fbe015401682871abe0f9425084931f1a30546098fb9052a03fc7ee82ed09b505ae00294cb005a010402a84af1f3d015600294cb000a43840d280cf000a087c02a8251241e0a1c0b587a30f421fd490c82031cf2108473a4203844e0bf421081a182260f8202ac01f0082074c2a5820303423a548588ffb17ea4a1c79087910206010c3e78055065d068620683d703a61a541018469089e153c020804501ce06140d0420383a6153c20683d70d2a010402280cf003e118411190b11ff6316400c82030cee57d482280d9215d088e02080cf0fce108407f8f24834b0014a65800521c20fe41f980cf000a087c0d28251241e0a1c3d1887307ae0f6434a822308d21134118902f2022537c21194308463033c143920f0f42486428882fd07e210841678f048447483c3d187f5019e0a1c1288223044f40bc30c926702264012111c0cf050e14441f8842108ad087e25f82c8834b010402283f3000a00d401683d707b21a5410f81a501be039c3388469030a113c0d08e9521623fec5fa8f2102060cbc16c858506e90686067851107e201040d084211e4906862888041008a033c2f481e90342046c0ab8421216e1094196827a834b0fcc1eb846107b20104022801f034a42c47fd8c5904064a3c82280d903d242ba0d2c041019e14441f881a5044603fc77c4223803e03fc78582031e490696067851107e201041fc81e901fe069210fc3f307ae0f64020804507f2033c01681e9043e039c338818506460ff4848421f85fe03fcada81a5023a0fc445584f727d604c20d2c0451e363c8c5f58294800b00d4020802d00f60014023865b034a0fcc13c847b1402078621086e6834b483441f847b07ca1b9a002c1e1006a010400284bf059209dc08a84a7020a03043a28288800b00d4020802d00f6001450080cf043e00140678035008200b403d801f0d9612343f3801922fe17e498e80ff04c9001601a8041005a01ec11181a5241e1e743cf87a10fbe1e4c90c931d000a016c13b82070182460c1d4927d044a16fa111c0cf034a087e39d828701fe1f9c30f41e187e657f40f084bf241a0b220f0c3f3241a033c0d2828709f611e20d2c04109921b2a0bbc6470b1e14ec21f8423295611cc282851d0a22452a0abc40d03a60f5c2a78559065211a422892fa815714441f840778a3a1444357400f83c201dc13781cb001e45643a5408788024e5c12383d880cb07643218557188208c411a934924b24bfc16391c304d901060328157019e021c05594cf046e05dc11192fd25de158c1f98041097e14443f381a10236087c113810303b2190c6209259034a11c417282c6843f158c977823725e2533c0de80ff01461184397933f054e4e42020c0872732021c0bb92fd07e64bbc11194cf00ca055c067801f0b7e094c030879f0f264a1c02086970382028c99f4177810e08dca67806502ae033c00f8177043e14443218555107e0f6c2f383f308b21b6c262828f109221341d2916f0f260184abb804084cb1e443c7804322de018412983cb0d42040c14680c0843f007c16484790b7e006412980610f3e1e4cafe931c82af09bc0e5808700ca007c01694cf046e4bc4381815708f6088c97e92ef0b620fcc12980610f3e1e4c943868f0582028c153933e82af021ca678065003e00b40ab8113018205dc17785b082ef4abc0434157810e533c0238065003e00b4347845b02ae030408182f106ce1ea48b7916b00c227ec1218253064a05dc2d84157805a1a3c0658341058602443d8878703d607342d8408780ca00d401681572836013c038918901be016c119821f04ba0f8404381e90c9610340f78441116e10941fc910e810f00b40238e631ef63e3422d8086843f10840328071095e07a4067802d006a013c06f941b0592192c20681ef088222dc212816787f2441a0abc065005a059c37380cf02ae087c28883f101fe189a10fc6bf271e0b220abc065005a059c37380cf0e5a02ac01a86d9077a040c0608265097e14440d0811b02ae1bec11781d9043e15741ed93fd034a19c4073869905aa4bec172833a82af00b43738017019e007c0ab828d04421ea438487ad22de1e543e28061007249f412181c1074a0eb415586490ddd099608286be82cf12bc0b384212736019406780ab003e0b2423c87290032080c2df80ff03d2185c356811d23ca0fe414a856082cf12bc2108166844f033c28883f1044e4c5c2ff4227806a0fe41c78253043e18ca0b3c06502ce089c082869704ca4c5c2b04265802e49cc3c7916f043e4d342df4227844e045c34b8bf50c2d089e00f80350182483410f83f30796094c1b5838e82cf00b4032803501be033c00f82c908f2)) (q (ReplayFast.packedGroup 6 0x1de03b80fb809e01c402d9187046604640b5809f01f501de00284211b0a07a48a4403d824e00540ff8137019e10842b083f902de1a5c07f861723460fc43cf84f700ee200401e416f885a2fd4ac686170f1e12dc0fd413783fe04cc0f485010d7615e2099c4210d59049e00281098842199a072c40d02ea03860e990c707ad034631c853a817f032417b8ce4813f19c412a40418b4e032467a401588421402002c015008e00147028040805b109418a4005805a005400284ab299601060729355005a010400a809f01a2039405f84f328f6090408182f10bd212fca5a83b10a9e156416684250842398c7dc84551fb9034600a802d01ca0344112947b03c1034604f80e5017e12fc0169295023251ec03584f30082005433182510bd252d41d8840f0a9e156498580e706522d542348675089a11442108f7b1cc63ee41f082c301c23f742378aad01a21adc02b848525f503860b5832d03ee3f943728aae813f027ca6580e0813f027c070804101ca51ec08982030481039600a8005005a0a7204fc0e129960054002802d053a038407f806b097e0ec4207826308c2027cadb80570052073c210840f296a165c58f8583002a00b46098c151f724a3c2c981e301b23f74098853b05da0392070c0bf000a00540168e05095502fe016801503c1018e035851880ab0ea40b2404d8c26354a011c4c100c5007620991ea802b0054a65801c8003116c0648c65000205ba00ec01500aa00741d88459081e52d401684f3009a094402085e921c20d542a78023017e038430986192c3640bc212801b02de451a070c69508d21134a3d820700d603840998647084a0de4a3a82cd03ee4a542a081aa817f3ac47688e7501ee194c75192951d09008e02090e107621164a3d806b005a13cc02682510bd21444210802301920a1405f91970f3a1e8442580432432131404882df029602e434183e105224a541b1826711e102fe2888f412026040c1f080ad85be535c1464023809a01aca5a83b128f601041aa84210a221a5423490e108b200b427980051d6a0cd48cb879d0f42212c3ef8853098a357c08486db1d0e3b5c94a832d06f24c2c1f0947503f20d3200ec02d00aa037c00a804d000a438420681d3015a0f5c2a5869508d21164226801d1b0634b467786190046006c0648d5b017e359c3398576817f108c1f5857f0afa03d44ef401d80aa005420683d703a61a5487080ad08d2113422c804d000a144405f80c9003a10846b48027232e4ccc3d08d8924320cb405c8d8e803b094421183eb07da15fc2b3857d003a46543ce87a30f42212c4399219098a537c2fd814b01721b6c38583a50ee6363a05fc055000a0ae2026c04d076252d434a854b005a13cc02080450bd243841aa854f01ce061405f81271ff642448588137084a0cb4166961b09ba4a543098817065d04de0208ffb019200b48578505024a11bcad28f2102060cbc98582c3143604dc4e04127809a51ec1d8804106aa02fc07394b50a9e438434a802d09e617a41fe84211ffa049c85b8425065a502416684dd26b651d494a93f907c24c2c10882c315a1049e14d81090206213c1f08043051902fe0208e9908423a52026c041000a353c002804121c202b42108d4a802b0154020802d0bd200540d282511c0a02fa025ca01047a4bf42b1823b009a012c13381a9133a26140d6827d136502fe03d80df02fe45fc13388ae802b015405f818f024e00149aa8411282a00541eb854b0632116410495c7232e1e74021821f0d7e11e4011852d0182040c30b421fa32e1e8490c80270a22223416f80c10842040c31342098db206762108696824f09440028041005a17a437e807b01be05fc4578267243a1084093418f80821b5c002804109464d5400a815388421b2a05fc055017e38140a940bf80aa063c0a985e904a20014020802d26aa1044a0a801507ae152c34a854f0a721164234844d017e10bc166819d004e082410f86bf08f21ab401182170a0a11bc06082291549087e0648c6508421bca104c69f0d761a5a0cec57b02ef15c40bb859c817f1044268866b2aae2c7c2be80d1017e147455f4153800a0104016807b01be05fc3538505024a22ec0a988aa831f0104346865f000a01042519355082212341eb801b08b205ba0bbc01b02df03241c2413382ee038647e866901a3561c13582f505ca038202ac05529960342084c12527910156068805504a2044c06083a91c0a001407f82230c0614449ae40d182124384084805504a20014020802d0bd2087c0b781331b0651ec035840f040e03fc0898f5d07c2063c1d483a301a104ce08480550c320674a3d806b081e081cada95b700ae00740e08132833b0154084816f043e0014696840d03a60f5c2a58459082a044c6ad416f84a210840b7947b00d6103c10381132b6a56dc1f08057003a0ea40e08bd5232905be00284211a5e2e1c5c2840d03a6153c1eb816f033a34fc07f8209291e0474682419d822603641f081831b1104260028109033a4d54111c1150a01067600293550951042602a8005043e042428084790d7e1044a0a83d70a96116420a819c8213144407f8109033b044c060410984a20ea4210935d0c4d00ce08e803280ab0154a6581a500ab01540848041008a001401694db18b2352ca3d806b296a0ec4207826301fe118404f95b72122) (q (ReplayFast.packedGroup 6 0x37c0cf81850a22116c14281a9043e01a42948635040210340c781031e8a0fe4684418f83b601640c7422387ae22e421b89e6843f18e4295935710da279c02c83d30b8906160cf842d01920cb407a84f70a3a361c886801717ea0fe493994e31ec103d69e981750c6a438420681d32016153c1eb8695030a0ca4275821f075e18844eb81db0d1203d210fd075221a194c819419f8d8a4e5c0c0c69508d219d412c415182da034c064803d04de06040cf851108b60a140d480c1020609dc0a88603062e0f2c00f8017038e58720cfc26f00f6016c10380df02ea14045fa861702064d9c06082410b7e0ea42838249116a2304111851307260da427e834b116106060b680d3007a208c210856103020aec30b4181a6ce16fc134935508f105b6069803d02da06040cf821f1b12451c5fa8f6302060f8417e87c300860a348709034843f060400082271b0656b4884419f81a605b406881818d7e0004379416d81a6032401e826f033e037c10f84270452089c0b6851108b60a140d48d5d02063cfc681801707f249cc0c0878f22de4c1c5e385b91e2505b68838d81004e0fe45fa958d1eb61e5c3c787f522de20945e3806107c641bc12185670b7205b4912860d07520864816861324b508a601e826f0192034c0cf80df043e000411381250a0a07a403b8d66844f13d49cb421f80f614e445d85050a221ab20cfc0d3007a0344411819f00023e942b0419f81921ab4288845b0352053c142861a81a7067c21380d3043e12b40c3c525240a061c01b826127a5088e45780591339087e213803d04de04d431a8201081a4f4c1eb843d035a131cb024211915609bc08b805903c2188c4b8419f81a6037c064803d04de01ec0cf84ad085a4dfc90b805b020a045c1e580c104920ea445788b50c0e0e549089474833f034c06f80c9007a09bc03d8177820a00cc09888aa81a7034c0bb872d18e6208c37c85bb033d080e060820b0701067e01380c9266a1bca0bbc0d304060fcc01e8177095a10b490b8823020a067c906821082ef080c1f9882307ae11649068177020a00cc8d0879d00863e9424c852d0c3505de22c81768407034c01e8823040612b42169217020a067c208935504234dc423287150ca61c8a101c823019210449aa83d708b20414101861b07ee167400d8672840703242828f2b081217fa0fdc42119dd077669f8d6904d234ba0d4c3a90dd60a3a041c2df018101a61d786e1051d00f6002803d00d2020c0d481151d3506a600280bf1aa22fd419940bf800a0d543684083807a01a40228083017e12b42168115020a067c1448187881a4dc205fc083007a01a40c394db00d2020c01e81a9022e04c406f80bf030e07740f0c125035e14c42a083cd12f107766a68f2317ea3a5a0d7c505024a25f20d6c427086e10ec1eb81dd067106a6082803c830f06b432f4083807a020c069c4270d65020e01e8069008a1b1c2dd8069007a197c411853d066e495c3464069807a020c06980d500d104be6988bf51e0d01a60348115000a19bc34e8bf5020a1892034c00500d25354a028115022e041402d8207278211ac2d5869d018218941938169019201fcac940d3810600f400280d3025e506c0278071022e037c0828131000a05ec0c381e9035204747b24187800a362c6988d6119ea049412b412f800a19bc0f4867c81a75354a028117020a04f4399867d08d616ac06081df0c49020e01e8115007a078404194d501a5020e0f0803d0106041409781e9078104be353869f17ea186a041c03d039612b42168105033e491c1ed937107e6485c1e58175022e0cfc1de80df0c6e18c494785810b2a16640bd83170106061c293812f1031061e060821302fe4a0c0fd811d064e0b2c4e789bb13a226244e68791030e0b14371931d035d07ee31d861107760b0c371805912290786154803c8353033c455403d800a00f40d486cb216643ac01e81a9000a42cc0228d4b03c242bc829879f10024db412c909083c306a401e86cb000a42cc0228175034a06a401e8d4b000a42cc06f8e95002e1b2c0ba80cf008a103412c832d20160f5c84884dd26b613dc22c83f924e6278c0ed87950e7e51220d4c03d035213220d6c1e9094506a601e81a9000a06b2068c40f00d6109c8b880d1281106b621090eb217506a601e8511008a001421090bb1a9e06a40d690b7024a506412c9092835b001485d8045035705d40d241a98842353c06780052176144406f8e99050a000479290b702ea01142068259065a074c2ac90930dfe0fe44f181030421069631a80e103a615642a783c903b904de3648506807b00f409b80670d7e5354a0283c30b7e4d640608561004e069407f83c50c2d06961e180c1280a16fc23c830b0d2d04de01e842100ce50141e186f726b2030437c81370db203fc3138327055d04dea0286f729aa1bec1e1830b018101de99891a080cf013ca468066807b001401e8077229a174c35f4077807a001403b86fd0e6604dc1fc81ff0df104de0678511026e189c08180c101fe1b6422d958d0f221e54425804324321314146809124fa1b7c37282da80ef00f402783a701be01c400281a503d201dc1f98f3701f6454a0d2c2011b1901de20688b6807b00f42e9807681c31034070418fa5960f5c4d2935b0b92278a0b7c6eb0dc2057209bc11d2676050c001839f0f89) (ReplayFast.packedGroup 6 0xbc055826f01fe02ec0b5806b28f64d54a5a83b104824c2c07380e3065a07e41e6834c8177017404180050176453476e80018002454a05dc05d0106001405d815d88423b4a05dc05d010600f4002809d017604948a4414980ba02ac041812f800a4144873405d822a00f4041802f01560524082816707520014020812f00ba3d9ca2e8edc80bb00f4041802f02920414055816707520014020812f00ba394c08e926926bd017601e826f005e02ac0ae8083029204140b383a9000a010406f8219025e517402e811b28d6083402c89a3079a1d543ac934725a60f4c2e1405d800a2fe40a087c122de468402e8f4304920dec78b412f800a341c67a811d00fe05043e180432b4243840974167800a358479a8bf5022a3aa20aec115007a020c0558105025a00140518131029200bc02080df04210526017814900d64f020a4c03d010600bc055810500d604542798149075209bc002813101462334084831b0a0a22ac0648ed88293001479a8ea9219601fc1f393c11ab9050e0678505024a414c9978148825b00141f08f67030e454a084c26f11a214c4291818a8157044c08b802f010600f4002810301563b4c76e8e530a2204742d28143008251ec279929504723adc74486531cf502ae08b8103005e020c01e8005019202ac2128109025a144422d84e51ece01a41968f6a825b10ac6c24109a52a52d41d886950ce20b32055c00501060324017803d0262028c05580bb01be22ac4be843b12fe050c02c87c112e245bc13f827500ba4d7468340bb800a020c05580c9005e13cc03b80ba81a73b4c2108edc817700148888001221502ae28285112291028e08e81251ec900be00280830e6600bc084409d8a22032422d81a8805f00f404e80c1000a020c39981050c4a00bc08a869c805f001408e83a904de032403f945d028219bc3e18043059656842d5802f08d5027608b8005010604243994083807a09bc04180d302ee02ac04e80ff036d027605180cf006a02ac0bb80d3010600f40d7852301fe04540ba87050176057428e8b0d13aa02741f086e11e5e31b4635811d14424774096415d8a46033c01a8529013a144465c8cbb01c1027658689d527de0cf404e85de817700f404180d302ee028c13780ab006a06bc07f811502ea02ec21b843b07ae05bc088c17521c2069417193d3073615d422e40bb8e0a148c0678035116a02749f7833d069a0f8429486210c6a24d2051c0ab02ee034c041803d04de03fc0db81150222148c38290eb02ce02ec4988059081a0f641eb92cb2b6a163c0518b1f0c0211d205dc427022a0444382817509aa09bc100843708760f5c233846102ba05bc05d86a509c2076c9e9923282df1efc17181a482bb1c146c7815d02de086490441118c7214ac08841b7884e0f3435183950c721c64295935709de13c422981b723f9076e27084e30c0a0faa0b7cd8f02de361a0d7c6390a560454088419d879a0e5440c41678a3a14446c340ab81a6020c0ce80cf035e536c07f8167228e02ac7b1416783b600f404180d302ee0674a6d81af1aba033c21382190c6a0804206843d07ae13dc22c80592b6a06a40b389a483bb18d40e993df251d076e11380d2835f07a40cec0d3010603440ce8d8929b618b20cec08301a6089c0688177007a536c0ce86bb0cb9067609285051ab60a8407f8d00830f04741b04151803e05420b6c0812c09034e041803d01a605b40bb80c101fe061c0ce87c122de108437e935f0c4d067628882fd0bee180a0c3c6b504b2061a0b6c0d3007a05b40bb80c11046061c28884210c4e063e08e82a0830f0ea430b8561023a06068d1879f0f42200490c922f091e05020bbc113010505b607f808281eb1afc07a856082a3071ca5980f081eb16fc329847881a70454041c03d0106034c0a8815521d6037c0cf80f5074e33cc7688eb50a220fc472893671d0e4bac3d08103243211b207ac19f27a605d40fd80cf081a0f641eb93570d2a0ca433886ff09d618d4870900b09ee03d40b686210dc227fa0b6ceb91d16199473e4155884e12b4359818682a3020c0a8815517b63b5c76886bb04b23ad20aac15101a6020c068816d02ee05542108ece82ab414c3cf880126da05520bbccef19e21aec674416d844e034a0a8c0d3007a020c06880df04de041409881511dae0e9c08b81e082a3109c09a93d302ee05441f983d702da033c1fc8bcf1d660ce40d7416da9562d8c6788ce906721414092846f145105460a880cf030214740b641819db63cac75c4177884e14c492540d1884e1acc068416d8c42076a0aac4211d6105466788f2b19d1034e041803d01a60824216871d0d2209bc256921702a201ec31880b082a31c7434885ba81a7020c36c819d01061a7c01e826f01a6037c03d817f02ed034e092882302aa15ea041c03d0192034c0b681510106063c288845b050a43ac06f8223065219c4196818127a610341ec869509d6087c05c87c50f2643840ee801f002e49cca8e8038843f363c88a83f91b1e3da400f801700764d9c3c782fb20f906060c086c4831f020c0a8816d01a600f48758d83002e2fd47ae936720e209240c79109089649ca0c7ccb104b1020e0a8816d01a6032401e86bf18e61444142862726ce1bdc041818584b21be2041c24922e61e8490c8103010505460b680d3019200f40a8817521d6))))) (q (q (q (ReplayFast.packedGroup 6 0x444c22a9152805f000402e84d9002a0004002802f00ea0174037810701fa02f40368ed91d6e394c25e8ed280db01d402e800100de041c05e80fd021a103487083d7041e52ac03640bd8d8a4e5c2ac8c670645017603a8015024d00be00a8001000a043c083815d000a000400a802f00ba10341eb94ab021a041c870820f01fa043c036c421002a00148a4910b1ebe439c818846f05a64f3a02ec00500020054017810f0cfa199c2d1810701fa1a7422a8624805f043c3158b890cde01bc08386c5010e0c8a00ac02f000200fc0008107002a01d435f80010db202f437e801f00ba1bec05f862706ce1c243ca806d08921b5a036c06d021a461c0608c630ded02fe07e800080bb005405e86fd00ea1afc00080b704ee1b5c060805d0de603f405386270dee0d9c124820b0641017605e80150dfa31cc02e40bd802a000406b810d104603f4a0294d501821be431386f706ca1bea02ed5ad0309005600a8001007f01bc10040158002041c000805d002a02fc08480fd017a030400f80d30b724dfc21084790d6a1a5c30b81c704b2032c2b083f9007d034e05f8001017a043c06940bd8002041c0008109021e02fc00a801f084202f2071c06d230d02f606086cb08f21a5c03680fd230e02f2069c4210d6a096407a40bf80ba005400080d3021e1084000810d014e16fc060801f000203f405f861681a70004086805d085a043c09b80d30002043405380b70ba2030437581d102ea03f419f83c70bf22a6c02c921481a702dc36540ab8492524202ec05d00ea04ca02ec07501560054069810101c6042406080bb0a1a14dc8fd870500ba2d3421084790ac2071c07c4109821a0002080c0750156054a07cca7b07f2167c59640e38c26188407c40d3802a00d40558277018201d498b925f017652ac29b91fb0e0a01745a1846f2b5502fe193889481771cac0b840ab802a00041379265021e03f40868107044203040ff8133015604a49f485210f3a0b2c35040ab8c7656b42ff405d8dc61bac35740158002017400a8075821e0002039c6612759017603980d6807b01d4b084001800a000402e871f299600f2051c21702d256148459364807b0004002805d1fc600f42108fd880bb0174a65805d084e000405d80a30b72462487080bf003e02ac7dc8f9f1ef618d41fc90ed1c1502ae05f800100ba028c2dc918901560fe401e90e10842109c7bb8f9b0c6a00640e38308815702ec01e800101c5028e05d80a300ba000406980ab1f1a3ee420690e11e6e3dec3328f9e8157000402e80a30176034c055803d0ba610847c58f771f6e19947cd40d39a1a3474689840d21c23cdc0698d0a81c710847db40d38ca6343a05fc001014600f414e8d18817701742008f3707ae028c01e819f044e4d5c0ba816f0c6a0442055d0e100b9028e875805c813b18d42138575080e0fac30493d509d101de116947a80bb00f400080f32bde1b9a020d355252e09ca01ec001000a00f438f8c19182e010421286b3022a347c2d3805d1f42103487083d71efa066404e4041822a00f400080051fbe305c38f8e650082347c2d3801700ee3e8409f8fbb0d8a108c9cb869508be43840f28f7d013b05447c74077800200f4002805d85521c7a020c03d00020014732871f020a13cc17881171f7601fc7d7858b05a64d547be403d822a00f421684ad242e00040aa8c090e061a3c2d88041003e18c423d8105022e0bc463180c0808312ac60487030b7500f608a8041006a037c01e842700ba04d414b840d041a18d49e9954b201602ac2dc81ac80bb0aa401ec0410002302401e4041822a0004020842701a210340e98b6916d605341eb4041826a000425586ab0d1e183c9aa841108f60f5ca558041020a0bc4169832a808311bc082813105da289201ec0010d560bcc30783f92b5a1684347810105e1000600094cb0002028c02e803d0082001431286670cde047428880cf00ee0272051c0a3271a0002051c041007a028c05d94cb000102ee002869d0c4a2fd433740a3807a010400080050146046411f947b0175028e0008487007a010408b80bf01a601aca3d917f040e099c0518425095a12cc64a40a38002010401e811701a6001409880a304e20424124850520f1034e00287110d3a189406080c9023a01fc1d481410f86010cad081d508d502ee34e866709ca1892055d3dd08364f4c9e18346808303fc0008103007a0014082805d0082532c002869d0cce03043378017010649cc04ed4c10b45020e288845b0f221e54425804324321314048835124f901767028000807b0004017d4cb01e50006002803d010600bc055805d0002027409783a90176034c0718511084232fc65e8f671b1a04749ae80cf00ee0924889829520f5038e21283a9000a36147af914d196a32dc1c680cf02821f0c165907321aa0382069c3a9025a108407140bb807a020c01780ab00ba000404e812f000a161c05d85110842063c7b340bb875200147af838d0302442a04ec00100ba02ac08c400181fe0174041800501a600f4041805d029202ec000800500820ea4017809d229a144422d828f0dca0cb48ab409d829200f4041805d0176000401780df000a01041d480ab04de08640a18059013a268a0a1c0df04de22d404ec32d079900061d4800501a6038c04e800081c700146c28143229102ee01e814900ba) (ReplayFast.packedGroup 6 0x2ec0478251004a028c25f80010da61c9411690cf020e0264327851b0752047410a816528e60e8c3098a0f0a2a0872069c113004b023c0938111004a034c1e88a00804b049c08880db004a030204ac0010c9d0096000864f042a02ec12883a902660b0c01287b10f521fd43ea8787102a45bc8b5946f048a0a0c0f5835b06ae46549b594412b16184c0e186df0566002409181930662152c40585470b520b82012c2c30752085405d82510002025407a87cd0fa61f448b7916b10261fc48ca936b2882562c1ad8357048a009409186df05660cc4405863f05c1025600d82c3042a07ac3f1878710261e8c1ad9195000e130c04a40f580360b0c1d482150176094407a861328de51cc3f787ed023a048c090880f22de1e9c1ad8357232a137c36f82b306620024012880b031a071417040f5817608540be812f0016001c0c991950a961e742a387df01e904be00d82c30752085405d8095025e00248ca879d101e130c1ad413380021a1a097c2c3254e064a093c00100e9044600084210da6035c0008111003e1292088c11101b60732088c0bb01b6030404791950f3a1f7c00083b501fa0406000872481eb00042f281eb0a35036e00080db021a193a06dc0bb011e000434381030e4a01fc08e957922ce4daa069c0010a35023e00086cc81031f7c0218091011e020400581f30692053a05fd29f01da090c8b440bb8002028c33f40ad800202b2059c0011f9e00147e840b1800200142ec90a8815b3b2c0028ec8814f04d481340a18a4a12b42129205014241b2051c001000a03d2041c0010da501ee0008d7c80970ffc1fd804b00f6044c1e18103021a10c41ce862f083e005c1b387090f2a108493980a3070501ee1fd809d07f6030403d843107fe012c9798487083e0e740648017010649cc051d4c1074101ee02583fb013a06f411b86c10e020b5c230930f25a1012e1fd83ff014602c404e8431015a107c064836d0852040c06080a7080a280406d807b0982012a058c3fb013a0ffc05183fb015a04641e894ac815b10a405680fd0c5d02b61b6809d086201fc08680c1285a07342d740a381460fec04e83fb020e381408980c1083e0db403d839d210e0bf48bf84050f8616bc3ef95d0814f144405640a381fe18ba04ec4210705012687780488103010c3ef936280f3193c366811701821b4c10c867f0c3201e42f29519062101e61128079022a037c0bf89aa80f348342ae953a80eb10843694041875e0ea4376403f800200142e980f4807b000400280f5020a01e4a46803d1f9e3d5c0278bf51d9100f6a678d7c805f000489990531f95001605185b9005e001401e837901b258142dc809d00e900f605185b9000a4dfc00080a6800b00bc002803d007e01040008081032a028cb02840d2c1e074c1eb84f70ab2113c2348113084200047a98fcb05424362040c0a32c0a12ec25c850d00eb4f4c0ee4041814646240008421214900f605180052c0a1034b0784c707ad00160178001014e043c00086a9007a170405d8004807b000425280a30442038c12f864f064a414c3ce87b7084253bc18886b0805f028c2dc8001005e10b401e870f0c6a4f7201ec0a30b7200bc9bf842d0b820004020826f00ea5814a5a840f076200f40b580d90d2a066c9ab816f034e4a540359409036e138405980be80eb0004051802f085a1c4c04092168083072c0b68074805f02c400080a301a6029c000826f01ae193c2e080410a36085c08b802e81a701d4058c03d01a101d6a0286cc8083438405192970002010406b8075020e03f425286a90d0e148439240418082028e051803f0146000408780a68147040400081270146034c00080a3187e3e242e08111026602c2088c001084e1acc69d804f020a3a0c5fa8f0e814704bc87585d3026e04fc21080190002429432981c722020444051413f800204d209bc0010a7d04d62109022825f04bc09a8137027e00640e394b9255a028a09fc5c1016200046128132826f170405884270d6600045be8132826b170409780b1039604ce0d6960e825f109c000863d009e01c40828117192a110c1bf81d7041e065409884cf11ae232c1a588c8824f04040008127014d04b602c88b0824f000428d85e50c9e0c1c08b80c10002208c08281150a861c941b286868223152c3624101884243840808001021e1ac2080d0e1020104260008e93214e3e640b18d488203000432785e50d62045c060821307020c4207cc0011af633fc6ac854d1af103d607986d281a7108483440bf884244e2055c001226a0f842a68f56814f108435840898a160ebc5104075821a029a036c3af0c42275c4ff83710a1101a689d805d2285016e28b8068800b01ec082805b022e00140989475092e233202ec0c7024a414c9978858806701ac220402f81ae02ec1e68541020a035c01981310b9e283a00ac30f09e5001601983dc800300bca658015000a017434e810700010176002801500ba19bc01780010112032c97986d1021a01b42358151039a16aa036c015000a0004017810d0182017433792f30da2022400f823d25fa036c2e383f30b561894943820b01561e3a02ece05005f00540008005005e1ccc08380fd021e3b747b3914d00ba363400f836703661c248a987950b5a0eda02ec015005e0014000873300de043c8a680fd1ece041c76e82631e62)) (q (ReplayFast.packedGroup 6 0x134000868721c2008c2e0800303ea02b2026c0011d8d00f60118251273d00ee16180591519008e01194cb0075008e01e803b004605f400180012152329c654913503ea450421386b31afa0134881866504b641aa026c001000644d401d802302fa07d48a0810f1f9e109c3598d7d1952329c01e90a908025834aa5937100d23b2201ec02302fa000c0009135007a07d48a0403b8046000c01d80010d6100fe98595cd0add00ee05180010cfe05f400181f48047013401d80830146000c000823d01761ac40238117022a041403280c10d0e1c9424a807f0bca04740518267064e03ac3dd87a100461b441d48249007d0136870803a808b00047e88d7f21be3b2c7ac945d215500fe105816480770004813803b099600b201dc0030002408a016c0030002408c0fa9028804b007c8e780c707e6559c99940138b1a120a005c077252a0f82001c0030002002c04a808e80170094a658005004a002c027807502720004854801301a244ec35c807b09fe414c3d09219245e0682009c00500020094653800b009e06aa005c003007601d4000800b0026001404a80ad00f6409c2f78bf5003e44ec7ab936720d6022c01f90a88027002c001802500023b2c6bf8013005a533c855402d8002000c03a85ef227a007c063803b205200940e3815101e241b43c785b322de05ac9958f58802701d40058003000235fc00f8ecb018e00ec81480132156071c07887910f1e010c3e7916f26563d641528092802700040018075001635fc76585ef227a04e401284bf01f5002e03a8139004a019c001802528f6004c016806b00760004005804520523b2c86f82c3009a01dc133906d0492104c14c404d800600040478045a1d60092016c001047e040c7ab80051eb1004e0128015000601d409c84bf000203a403180ad0576441400291028017000405890aa800712fc00980e900ea04e400180810049000e03a8013023a03a42f4803b0272009400084210b4a0134001804518aa42a46a4801f26be223494480ef0f3a3a4c03e832510961edc08983b329ea546c26e90430c8a16cc116821d027606eca6c817904d61b6c37a86f105ca4fbc33b949b06f20294853845909fe1312001c01300ea04742d2803b004a00049b581470f3a1edc02a80030a9a546c0058c27184a40ac7f690250c8a00b2005c07500060ea400080250076004c08e85a5028e4dac3ce87df0f6e4b0402a80610f461fd4128804d01d217a425f821528de0c0c0b28613038e099c5be8b7f005a03e2001c001004a00ec03a8013023a16940a3936b0f3a1f7c3db92c100aa01840768003001601f4a1983250f9e013407485e9027235648018529038e09e46af864507e6412c2a3931f045a04ec0dd854b02621274a708191140e09fc5024061822639cc7668d5f00c23a0a02ac01300ea04749b5879d0f6e4b04026842100023b246be8099034101360098075023a169421080e90076009425f800100d6029c128936b028e1e743d187b70fea4b0402a902722863b2408983e1015651bc026913a80ab01d4009811d014e4dac3ce87df004a51ec10387b701da002c8c1825100d603a42f48001295a01dc825826700a9029e012947b040e01d40098421023a00ec0008ff92152523c03b904280270254009803b00ea04e40128001014e108481390a900e2013c0818ec907660b0c05b83a701be083c45840b780ea04e40338024814f004c03a8139004a12fc0008f1f010301c4027837680270004009808108423d5a040c0130076020404c810300020f841f290028133483c3d187f504a201d401d80010842409c0e383028103004c04c800101021a14081801304a201d401d8025000201aca3d80ff014e0ea40c184212276409c764816b058607dc47781f111e5029e82880138132094413785e90076009400080a7016e034c00982671a7601ac08180ff20963a0c161848111dd004e13785e900ea009400080ff002616cc03b8d5902d6060c6bd40d399fe01dc78740b78132029c128807504de17a4000920f050e071c3d180c70fea0c0c05b8f2d0226393205bc00101fe3a0c0098ea0814f00ec03a802500023c047f680ff0b6601dc739816b1a5617bc8124099804a0264a65920f0f3a1f7c6af803b097e000405340998002025434281e704de00ec012800128f609040898103002a3c041348f3a812b532c012408f88424502042c2510c322852040c001084241aa03ac0250002108403a94cb1f9d01d621080250002041ca65810d21c2103407e8ec907c2409c1db83d71eae0b0c00d913b08b2057a030c6450b6608aca42403ba1c2009601d8107004a00ec9798061084200ec01286d901c6043407e86f70182566c3134061884200ec01280b725e61bea01dc0010c9e01840008075007601fc08e80ed0f761e8444b84a4807700ec0804075804a121c0934061810a04ca01dc0750206030404a8085004a02ec09980010bca094c01d94d50616146a01dc001094a05fc00f801700c21e743cf80810f2611649e2803a80eb009400092af00e9021609380250002044c24380c101fe021404780950bca007c05d800104a601843ce87b72a361c92047c001094902169578025804a03fc04780250002026404287250bca193c0898202810b023c01280bb0002035c39285e5094a044c90780850181026621080d30182) (q (ReplayFast.packedGroup 6 0x3782047c0011bbd02360008dda8117000471640898002390a042c0011bd9020e0008cdc81030004669407d8002377203dc00107fd01e600083fa80ef0004718407580022d72034c0011755019e0008bae80cb00045d3406380022ef2030c0011751017600086c080ab00041d0405380020e72028c001070501360008bba808b00041b9404380022e9201fc00106d900ee30e8312805f000400e83fb005e0414317402f800200ec20e802f01ae107c08f801d07f60ffc92b843107724ac201dc03b018200f6000801d022e0fea01dc001003a0fec92b8001005e035c20f83ff003a0fec9aa803d0b5e101421880c900360b0c03f808d0f6220540009355080a10c4161802f06da085406b841f07520d6c36d8357064a00741fd87010d8200ec1c1956106e65054208854f07ae117c0f6812a807708541d48341007e08b42d9917f0bc600ec1ef8680807b00041b68405042a0ea419381150862032400d82c300fe20441ab401d800212fc00e402f8002121c1c1802f0862009e0008115004d00be00094d5080a121c1c183c30182086c01782c308420fec08294050c5e51142d7402f8002009420f402b8002009e21083fa804b043c00083fb003b027400080f30095005600780150c260ec4266806b0889005600a806b270500560008dfb002a13746fb801d2a9a108c6dd8df30a0a11bc05494ab076100560008df7021600046fd85031be604146d5805f000237ec23795a524ae3652007c001002a003c6fc4023800237e2007c0130bd200041fd81c9001d0056009801f002a00041fd90e1000218642e0826f0bd2008c1fd8deb04ce01ac26b947b04963714120836f11fa23cc32383af1c71008e2f48619000209bc1fd8ba91756104c035947b252a38240138011005600a4011802f0c8e46fc012926d00ae24e40ac83cc805f4a542c3806b0826586c2228935082e05841e6876d06ba00b40f1402380020fec1d583a9004500b61c881b50409009e00083fb1c1201ac209805300a207040618025088a13dc0ad8dc507520a2ca94814a804b164c1ec40239c7255346e2401f80020feca658e34802b0004103801328f60fea009c00119a90016009841a8007185440b4001804a008c00285c10006000400f86b100c244cc09c801501f6429200ac0010006007c0308023000a44dc00a90d9004e35e4907879d0f6e044c0818ec709da3d4a013c0030002007c00a90d900c2008c00291370d6251ec94a8103040e08e48348f53093600b200ac01f00c2008c0028003000244dc12886190d62086407b9267007a44043f6811d22de3d4c8cc80ff002a35e200fc003005e07d40238139003e09bc013935500c9009e013802e803f000401781170766007c01386cc803f000c017804703ea008c000941b29aa07642528115020a007c34387350e4a0dac00b807f265617943ce804307e900be0128023000a000433f913d0a4a00bc855864b03f900be011800504de043c08b802f022a0414022402f80460014000802f005a045c86f82190cfe043c7e8810509123d641c0906c805f008c10b826f0002001433f8025227a32ac08a810f020a045c7e88f5921be01141c080a0804b009408a8025020e013402a84d5004600140018001226e3f2c017861904a21e8c3fa811324ce436202ac0250006000402a404d804a000c000804d00ab04540c4404d804a008c00280030002013408380551af244dc7e5947b024a081c089803d21b101560268023000a000490f80271afd013600180010d62495c2524027800643840fa4025804a041402a804d00460014000806300d6009c7ac85211afd009e02a806300de01ac06f82ed09aa04c4013805d009a008c0018001008e191c033861904a225fc9e680c719fd019e0008f1f0a423522031c02700aa009402e853109aa008c002800300c607d4023810f243a0494323813104ce111404283f308260422031c02500aa008c00280011eb2018c1f4910480c7009402680230b820aec08780b2804f01740128055009a008c00280030002506c038811724fe105c21181d703ea00b48828f590036009c094807f18c641b411080be80bb008c002805d005a438402a405d80ce05f4031802500aa008c00285c10006000403481f5228a02cc855805d075e1884a3d806b28ea24d2034c06300aa009408b807102fa008c00285c10006000408281f501663d640eb918703be41b2033c17d004a0154001864b03ea018c012805509aa0174a3d8105082651d409882ed00c6009401180050b820004b04914501660224855405d80c6013401180050b8200046bf9145016601748554063821e00960128061804600140018001008e44da012c0550006000409c8061004a019c6bc402580c20154031864d00e2013400b802480c701540308071009a018c00b864b0049018e02a806100e2049409c8023000a000c031864b027a361c386861509ce025a031c13900460014001813d1b09018601180050006000489b804d0046000c00090a50c320c7412887a3279a1fd47a992670206436202ac00300020154358403d875200f202ac05500c2018c01a8065804600142e08003000202ec03c81f480c7000c00080bb094a4d540fa406180c2000c00080bb094a53540fa406180aa01340018001002e02ec32781f52576473a02ac1390006011c05d404d8006) (ReplayFast.packedGroup 6 0x22203ec027013a01f407180d701060aa407540838106043c074408381ae4384041813901be004c07b80cb004e02740498217022e052c10782c3025a0eea041d4db01ad01f621080da80eb0ba417a82f90bfa0d62009c013003605942e9807c8027004c04b801b00fa01d421b960e80eb01d404b801b00de047403e802702f209bcaa580830c420ebc805806f24a2045c1e6407587e6006c094807500fa109c05580b386720f5a055c3f30036402c03e40978026025c00d807d084e582421f4097881a006a009c013004e025a046c4d9011902960af810902d60e1c0454099804e01240af810907c20c340424097884205e2046c01d011901ce039935b251e0f6a046c10f00f2009c7068171009218d406d4081a1c2023a03fc04902e100c64c885910afa108c1f7803107d6264c2c78997131a190432386350c9601fc071849f019a22b203fc07f001a022203fc07f1336217c271898f0e821d344cc837d131501fe2f88739130a53844c54015802a009c044407d80fa01240bb404b8a9e1a5432386350c82438401b853b00fe1064040941700960462040c07b059901fe20d8379096a4a3a03ec02702f101ee089804f1d49018e210808a80ab108404440538842059a023c0ed0057009c00680a6804f009ca6580f301ad009ea6580018bd2008425f8000804300340288079273201e40068051004202540178053020a043c08b8115028602ec06080f5077e432409d4021805e436a006c049004e0124006803f0c3201f404a801504ee03042108079094e130409d804729ee018a006c0490056012403e8095045e005402980f5002e041408b814300fe4c5c92f855d00f6015422c81a308ee0084006407d809200542108079022a00e6029810f017603d4063811701820b0c0be817b0b82037c01c88b080c704140a1404d80e2013c081837680931084001c003002a0124870812480930124a6d8047016a01248708003081a048c0678139002a037c090812f0272041408b8141024e08641d4923b00fa109429291eb087e0f34afb4049800643840464003816a0054023813900920134040816503a6536c30c854b01be026403180830006045c0954063a9b606442988647065a27cc28280aa809b04e400a804d02c61034a6d80cf07ae037c0a8845900c6184c96980b30f6a04140a3406383a610341eb854b29b6045c0a8817d03160cbc15a881709162712026c04d081a536c08b83d701de034c22c8006809b18640df81c70272005406780c5081a536c1eb80df08b20134212842300c655241fc8137000e045c06440638a0a1474052404d881a0f5c06780b70a0a147402680a500c6066404b40b7881a0f5c22f81d30a9e0a5caa483f901ba4f4c0c48133016e49dc86840dd881a074c06e83e9019a26542c18300819b10ec06640dda5a61494066c593131d03160678619027200543238531081a074ca6d832d24960f5c06f842313be2654a55859713d90126023817d016a003c0118101081a074c30c8217038e033c1eb80c501f2191c0668a75009224fa066c32d0c8e0fe409a83010afe160c53e8995092246ac53c40c5875e0a2c3f99219281d02d603895e10552005402780470272037ca0d820f00e2003c0468101027e056c0c782c31f6204d41fc840d137d00569aa8015095d02be168813c802b04e40178587015a01ac01a840f07ae0f642a58421001e536c266845f2782045c154844508fa0054323858f28ea148c05a812301de01dc00180d28137103c1ec84250b2600ca024c03503a615642f4813904de12742cb859316662ae4127824d0092277c06780cd018a02bc56a81b101364c42057c69b056219e2056d47b005d02463e392728097106c91f85bd0b2210ca01cc02f01ea02ec03d809500a2037c10d8374803700bc029400981ea050c03f80c1005e014c06380ad02624ac408f87b922d61eb43e083052a6e0ea41a88343069e00fc1178a1112e2283402591ac800f0b0c00d8215038e031c0038091031a1c2400487950071001e06387d30faa1c243cb95a1000e03c2025c173015e134c06e831f24450006000804a83230004205418f80020ada0c5c0010ba90626000957e830f00045da418580022ec20c1c001176506060008bb682ff00045d64179800233620bbc00119b505c60008e3482df00046d8416d80021c020b5c0011c3105a60008dfc82cf00046e44165800233320b1c0011bed05860008da482bf00046d0415d80022e320adc0011b3905660008d9e82a700046c84151800236520a7c001171d05360008e1a829700047074149800236d20a3c0011b55050e000862e828300046d4413f8002382209dc0010b5d04de0008d96826b000470b413380022e7a097c0011ba104ae0008cce825300045af41278002374a092c0011991048e0008dd8824300046c9411d8002331a088c0011b8504260008db28203000471440f9800238e207bc0011b4503d6000843081df00046cd40ed800238f2075c0011bfd03a60008dca81c7000471740db800238da06bc0010851034e0008e068193000470140bf8002371205dc001083d02de0008de4816700046fd40b18002371a056c001083902ae0008cd68153000471940a7800238ea052c0011c7d028e0008df2814300046df409d8002390204cc0011989025e0008dee812b000420240938002)))) (q (q (ReplayFast.packedGroup 5 0x59c56f80410bd62b341cb8ae480571084013809c804b108405340218006067c000401d8842057a00cc027000201fc06d4009800604040138062800700040048003084e583c2068019003a010c03280b2803b0004206960f044e0f5c000842708be118c263841b0b6e16d40c4801d2b5a1acc009401d82fe019c33b401980060004b078533084e43840048227029e05740ac813701de054c09082bf00260ce41d84003800200642008423003a002425f80270056000c1eb829721c207bc8f5818302d2023c044845f03ca00ec0424019821e0024010801902a602c405080132b5a044200cc021021e037c009801d001200042068025005e12fc01595ad003100be0c7800902b203bc23783f90b35009600e800103a600042aa80248043007400080211c0a0096024816a8043007425f802500420062012c001296a00742aa804902bd008600e8009097e000402f80270056000c082850508de007ead28108803b043c004800100fa03a407b80ed02160534071846f0a0a56940828148803756b400940198002009c001808a8013000421280090d660012004c1550003007403c81150002023405d801b01ea031c0178005085a007403c84ad242e04ec0798051007a00240ba80c107b6084c00f810502864b6c193802123ba557c00c40218182000404680bb003603d4063802f000a03cc028801d00f2206406f804525061b8c4e8401f8002023401e80c1005e0014216801d00f212b490b813b017604140a192db064e007c01f819d0aa1007e0178001000a03cc028801d00f2469401c8094803301644d04009805e0004002801d00f201740b692468003002400080d6801300940048095003a01e40798115003a01e4028802f0071002600e8079022e041408a80090175003e00780da800b001c03e8021000e01f4002802700fd001600c8425011a001c03e80130a4a12b4a6d9381065a438420680df25a6074c01b800307ae152c2c98075000a05a412e808f23a6071c0184019800e006406a801e8033012403e400d8a5601da003c02700fa003400380fd02120004083815f00de004c02683e1003205a404c921d011e071c01384bf017a029200cc001001a009ca0d9189011e566c0424007804e01f40068013009a0f840008167000e057c02781690116033c17e87c30f8a1f3c3c990e103a6023c2a58019038e0bac63c400780fa004c026807d001a009c0b383e1000212fc009808b000e05a4038941b01f63ec4047802b02d60a34aee936c800f116c0038080809b00340138113021a040c0af8109011600340138167018e000425f845b06ce1ed43d6802b009a1f140b480b9065a) (ReplayFast.packedGroup 4 0x26c20d84590652012c02b809f03f2040c06181570a82046c0a287c31096108426280890dca002a006c00100120014b078009000a00040ba8027011a037c31a8013002a14ac00d845926b610340108f3700a600042958017018e003402a801d02d205ac048940e803b1b8402d89e307f2028a006c0010a560234006808b0dc2009200dc001001214ac013808d01be001431a8013002a006c063801d001a022c37085d3004b01b40b1401d802a004c0008009011a037c00d80c709ee116c111401b8012009c0468052802b03bc00a80131c0a007200ac009011a054c0ae814f0006000401a80cf000a037c00a813707f2009c0af81752c1e0cb420680730d16058200ac009006a00140ae80030002101c04392b68013000c00a8019000600540ad80090002006c1138134803702a400090eb0035005600a8027003a002400f8013004a0004210822702d500960cb8024803f43ac0004015808e001c21080151c0a057a00ac02b0842002427c8001000e0ec400194b50d2a11a4228810b0ce206e4013806b015a05ac23790e1015e00542a2824102ce040c00f4015804e0004003810b02d60ec4a5580af02d243840478187030a01ac00194b50d2a11a422380e70016505c161820f0e0e2b6c56e8ae30ad21b9437486df002a1e3429a86471132)) (q (ReplayFast.packedGroup 3 0xc0008107009e10840c1818102d2059c87080e1081a19b400390eb000a01ac2c395b707c203fc03d95b502d6004401481cf075204242de80d900ae147c0538131005a047c2378a1e800f108400090e1011e000c0c0818301c2041c0b380630026001c12c817502d60afc05340058226000e001800b0002002419680f9001a0014100960f09ee023406f8101081a02fc0ad8013018e0184013825900e205c409a802307f21884aa4400d8016000c01a801f001d002e0068009011a000401390eb001603a402481668017003405680010826002421280330c9600dca04852b09ee01ac8758027011a000c0cd83d707b2) (q (ReplayFast.packedGroup 1 0x39400180ff000a000c0008009020e02fc00c80d10026001c054850502de047ca0c850d0269002600194db0001001e00280030002536c080400580c6) (ReplayFast.packedGroup 0 0x2532c0018001000a002403480610032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33291 : (runProg 6 (evenMask 217) (s33291,get4 s33291 0) p33291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h71 h78 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7514,(R u1 Z3 1)⟩,⟨(R Z1092 u69 69),Z5054,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u98 Z1845 98),Z6304,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2840,(R Z7117 u71 71),Z2840,Z2840⟩⟩,⟨⟨Z429,Z3835,Z7635,Z429⟩,⟨Z1219,Z5417,Z1219,Z1219⟩,⟨(R Z2220 u108 108),Z6590,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z7219,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4824 u8 8),(R Z7776 u108 108),(R u78 Z704 78)⟩,⟨Z1394,Z5715,Z1394,Z1394⟩,⟨Z2440,Z6773,Z2440,Z2440⟩,⟨Z3206,(R Z7313 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z888,Z4935,Z888,Z888⟩,⟨(R u27 Z1558 27),Z6006,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2676 116),Z6869,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3321,Z7411,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z7545,(R u1 Z92 1)⟩,⟨(R u70 Z1124 70),Z5261,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6366,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2874,(R Z7147 u71 71),Z2874,Z2874⟩⟩,⟨⟨Z501,Z3880,Z7665,Z501⟩,⟨Z1242,Z5469,Z1242,Z1242⟩,⟨Z2241,(R Z6630 u108 108),Z2241,Z2241⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7241 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z729,(R Z4844 u8 8),Z7803,Z729⟩,⟨(R u91 Z1430 91),Z5762,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2458,Z6792,Z2458,Z2458⟩,⟨Z3258,Z7337,Z3258,Z3258⟩⟩,⟨⟨(R Z930 u66 66),Z4954,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1597 91),(R Z6138 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2693 116),(R Z7050 u71 71),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3386,Z7432,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3719,Z7570,(R Z166 u8 8)⟩,⟨Z1143,Z5326,Z1143,Z1143⟩,⟨(R Z2060 u102 102),Z6426,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u116 Z2897 116),(R Z7170 u71 71),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z560,(R Z4749 u8 8),Z7697,Z560⟩,⟨Z1321,Z5569,Z1321,Z1321⟩,⟨Z2341,Z6708,Z2341,Z2341⟩,⟨(R u57 Z3106 57),Z7269,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4866 u8 8),(R Z7830 u108 108),(R (R Z798 u8 8) u14 14)⟩,⟨Z1500,Z5820,Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z6816,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,Z7367,Z3276,Z3276⟩⟩,⟨⟨Z989,Z4983,Z989,Z989⟩,⟨Z1648,Z6172,Z1648,Z1648⟩,⟨Z2753,(R Z7074 u71 71),Z2753,Z2753⟩,⟨Z3469,Z7462,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3787,Z7606,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1183,Z5360,Z1183,Z1183⟩,⟨(R u98 Z2152 98),Z6486,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2933 121),Z7197,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4788 u8 8),(R Z7717 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),Z5629,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,Z6750,Z2411,Z2411⟩,⟨Z3172,Z7293,Z3172,Z3172⟩⟩,⟨⟨(R u78 Z819 78),(R Z4896 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1533,Z5962,Z1533,Z1533⟩,⟨Z2585,Z6837,Z2585,Z2585⟩,⟨Z3303,Z7387,Z3303,Z3303⟩⟩,⟨⟨(R u116 Z1034 116),Z5018,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6236,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2802 u102 102),(R Z7093 u71 71),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3521,Z7482,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,Z7519,(R u1 Z10 1)⟩,⟨Z1096,Z5206,Z1096,Z1096⟩,⟨Z1851,Z6318,Z1851,Z1851⟩,⟨Z2853,(R Z7122 u71 71),Z2853,Z2853⟩⟩,⟨⟨Z459,Z3859,Z7640,Z459⟩,⟨(R Z1225 u8 8),Z5424,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2226,(R Z6603 u108 108),Z2226,Z2226⟩,⟨(R u121 Z2974 121),Z7225,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4828 u8 8),Z7784,(R u78 Z709 78)⟩,⟨(R u27 Z1399 27),Z5734,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,Z6778,Z2444,Z2444⟩,⟨Z3210,Z7319,Z3210,Z3210⟩⟩,⟨⟨Z898,Z4940,Z898,Z898⟩,⟨(R u27 Z1565 27),Z6022,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2681 116),Z6875,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3337,(R Z7416 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R Z7550 u108 108),(R u65 Z116 65)⟩,⟨(R u70 Z1129 70),Z5285,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u101 Z1995 101),Z6378,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2884 u52 52),(R (R Z7152 u71 71) u108 108),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3884,(R Z7670 u108 108),(R u27 Z518 27)⟩,⟨Z1247,Z5492,Z1247,Z1247⟩,⟨Z2247,(R Z6644 u108 108),Z2247,Z2247⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7246,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,(R Z4848 u8 8),Z7809,Z739⟩,⟨Z1461,Z5770,Z1461,Z1461⟩,⟨Z2465,Z6798,Z2465,Z2465⟩,⟨Z3263,Z7342,Z3263,Z3263⟩⟩,⟨⟨(R Z935 u66 66),Z4960,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1620,(R Z6146 u71 71),Z1620,Z1620⟩,⟨(R u116 Z2698 116),(R Z7054 u71 71),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3412,Z7438,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z184,Z3742,Z7580,Z184⟩,⟨Z1151,Z5339,Z1151,Z1151⟩,⟨(R u57 Z2067 57),Z6450,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 Z2903 116),Z7179,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z578,(R Z4771 u8 8),Z7702,Z578⟩,⟨Z1329,Z5591,Z1329,Z1329⟩,⟨(R u78 Z2362 78),(R Z6734 u71 71),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z3136 121),(R Z7275 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4876 u8 8),Z7835,(R Z802 u8 8)⟩,⟨Z1505,Z5837,Z1505,Z1505⟩,⟨(R Z2537 u97 97),(R Z6822 u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3281,Z7371,Z3281,Z3281⟩⟩,⟨⟨(R Z1011 u52 52),Z4992,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1654,Z6186,Z1654,Z1654⟩,⟨Z2768,(R Z7079 u71 71),Z2768,Z2768⟩,⟨Z3473,Z7467,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u70 Z391 70),Z3811,(R Z7612 u108 108),(R u70 Z391 70)⟩,⟨(R Z1198 u71 71),Z5364,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R Z2166 u108 108),(R Z6508 u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2938 121),Z7202,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,(R Z4798 u8 8),Z7722,Z618⟩,⟨(R u91 Z1381 91),Z5636,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2420,Z6755,Z2420,Z2420⟩,⟨Z3177,Z7298,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z836 1),(R Z4900 u8 8),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1537,Z5970,Z1537,Z1537⟩,⟨Z2606,Z6853,Z2606,Z2606⟩,⟨Z3307,Z7396,Z3307,Z3307⟩⟩,⟨⟨Z1047,Z5029,Z1047,Z1047⟩,⟨Z1811,Z6246,Z1811,Z1811⟩,⟨Z2806,(R (R Z7100 u71 71) u108 108),Z2806,Z2806⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,Z7533,(R u65 Z26 65)⟩,⟨Z1102,Z5220,Z1102,Z1102⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6328,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2857,(R Z7127 u71 71),Z2857,Z2857⟩⟩,⟨⟨(R Z482 u14 14),Z3863,Z7654,(R Z482 u14 14)⟩,⟨Z1232,Z5436,Z1232,Z1232⟩,⟨Z2231,Z6610,Z2231,Z2231⟩,⟨(R u121 Z2978 121),Z7230,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4834 u8 8),Z7789,(R u78 Z713 78)⟩,⟨(R u27 Z1404 27),Z5747,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2448,Z6782,Z2448,Z2448⟩,⟨Z3234,Z7326,Z3234,Z3234⟩⟩,⟨⟨Z906,Z4946,Z906,Z906⟩,⟨(R u91 Z1580 91),(R Z6106 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2685 116),(R Z7038 u71 71),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3352,Z7422,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7555,(R u65 Z130 65)⟩,⟨Z1134,Z5294,Z1134,Z1134⟩,⟨Z2011,Z6392,Z2011,Z2011⟩,⟨Z2889,(R (R Z7157 u71 71) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z544 91),(R Z4738 u8 8),Z7675,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5532,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),Z6662,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3073 u52 52),Z7259,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4852 u8 8),Z7816,(R Z772 u71 71)⟩,⟨Z1473,Z5778,Z1473,Z1473⟩,⟨Z2475,Z6804,Z2475,Z2475⟩,⟨Z3267,Z7348,Z3267,Z3267⟩⟩,⟨⟨(R u27 Z954 27),Z4966,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,(R Z6157 u71 71),Z1628,Z1628⟩,⟨(R u101 Z2734 101),(R Z7062 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3418,Z7443,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3753,Z7585,(R Z189 u66 66)⟩,⟨Z1158,Z5345,Z1158,Z1158⟩,⟨(R u121 Z2100 121),Z6464,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),Z7185,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z584,(R Z4777 u8 8),Z7706,Z584⟩,⟨Z1354,Z5606,Z1354,Z1354⟩,⟨(R u78 Z2374 78),(R Z6740 u71 71),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z3143 121),Z7280,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4884 u8 8),Z7842,(R u78 Z806 78)⟩,⟨Z1513,Z5851,Z1513,Z1513⟩,⟨(R u116 Z2571 116),Z6827,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3292,Z7376,Z3292,Z3292⟩⟩,⟨⟨Z1018,Z5000,Z1018,Z1018⟩,⟨Z1658,Z6202,Z1658,Z1658⟩,⟨Z2783,(R Z7083 u71 71),Z2783,Z2783⟩,⟨Z3491,(R Z7472 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 Z395 70),Z3823,Z7620,(R u70 Z395 70)⟩,⟨Z1202,Z5372,Z1202,Z1202⟩,⟨Z2179,Z6522,Z2179,Z2179⟩,⟨(R u121 Z2942 121),Z7207,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R Z4814 u8 8),Z7731,(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1385 91),Z5661,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,Z6759,Z2432,Z2432⟩,⟨Z3186,Z7302,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),Z4922,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u78 Z1542 78),Z5982,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u116 Z2621 116),Z6857,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3311,Z7402,Z3311,Z3311⟩⟩,⟨⟨(R (R Z1067 u5 5) u53 53),Z5037,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z1815 u97 97),Z6264,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2824,(R Z7107 u71 71),Z2824,Z2824⟩,⟨Z3547,Z7498,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,Z7540,(R u1 Z38 1)⟩,⟨Z1110,Z5235,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z6344,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2863,(R Z7142 u71 71),Z2863,Z2863⟩⟩,⟨⟨(R u78 Z491 78),Z3873,(R Z7660 u108 108),(R u78 Z491 78)⟩,⟨Z1237,Z5447,Z1237,Z1237⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨(R u121 Z2982 121),Z7235,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4838 u8 8),(R Z7798 u108 108),(R u78 Z720 78)⟩,⟨(R u91 Z1424 91),Z5751,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2452,Z6787,Z2452,Z2452⟩,⟨Z3245,Z7332,Z3245,Z3245⟩⟩,⟨⟨Z918,Z4950,Z918,Z918⟩,⟨(R u91 Z1590 91),(R Z6122 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2689 116),(R Z7045 u71 71),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3359,(R Z7427 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3691,Z7560,(R Z162 u8 8)⟩,⟨(R u70 Z1138 70),Z5316,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2056,Z6414,Z2056,Z2056⟩,⟨Z2893,(R Z7162 u71 71),Z2893,Z2893⟩⟩,⟨⟨(R u91 Z554 91),(R Z4742 u8 8),Z7681,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5547,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6670,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3077 u52 52),Z7264,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z777,(R Z4857 u8 8),(R Z7822 u108 108),Z777⟩,⟨Z1494,Z5787,Z1494,Z1494⟩,⟨(R Z2483 u108 108),Z6810,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3271,Z7362,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z977 91),Z4978,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1632,(R Z6162 u71 71),Z1632,Z1632⟩,⟨(R u101 Z2742 101),(R Z7069 u71 71),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3445,Z7458,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z3758,Z7599,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1173,Z5352,Z1173,Z1173⟩,⟨Z2117,Z6472,Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z7193,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z605,(R Z4783 u8 8),(R Z7712 u108 108),Z605⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨Z2401,(R Z6745 u71 71),Z2401,Z2401⟩,⟨Z3155,Z7285,Z3155,Z3155⟩⟩,⟨⟨(R u78 Z815 78),(R Z4888 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1524 u14 14),Z5871,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z6832 u108 108),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3299,(R Z7381 u108 108),Z3299,Z3299⟩⟩,⟨⟨(R u116 Z1028 116),Z5010,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6221,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2792,(R (R Z7088 u71 71) u108 108),Z2792,Z2792⟩,⟨Z3512,Z7477,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z399,Z3828,Z7625,Z399⟩,⟨Z1208,Z5393,Z1208,Z1208⟩,⟨Z2209,Z6532,Z2209,Z2209⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z654 78),(R Z4819 u8 8),Z7771,(R u78 Z654 78)⟩,⟨(R u91 Z1390 91),Z5709,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2436,Z6766,Z2436,Z2436⟩,⟨Z3199,Z7308,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z875 65),Z4926,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u78 Z1546 78),Z5998,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,(R Z6863 u108 108),Z2639,Z2639⟩,⟨Z3315,Z7406,Z3315,Z3315⟩⟩,⟨⟨Z1077,Z5041,Z1077,Z1077⟩,⟨Z1827,Z6286,Z1827,Z1827⟩,⟨(R Z2831 u39 39),(R Z7112 u71 71),(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3566,(R Z7505 u108 108),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7515 u108 108),(R u1 Z5 1)⟩,⟨(R Z1093 u69 69),Z5196,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6306,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2841,(R Z7119 u71 71),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z3841,(R Z7636 u108 108),(R u65 Z447 65)⟩,⟨(R Z1222 u8 8),Z5419,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2221 u108 108),Z6594,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),(R Z7220 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4825 u8 8),(R Z7779 u108 108),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u27 Z1395 27),Z5716,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2441,Z6774,Z2441,Z2441⟩,⟨Z3207,Z7314,Z3207,Z3207⟩⟩,⟨⟨Z894,Z4937,Z894,Z894⟩,⟨(R u27 Z1559 27),Z6008,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2677 116),Z6871,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3323,Z7412,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R Z7546 u108 108),(R u1 Z99 1)⟩,⟨Z1125,Z5264,Z1125,Z1125⟩,⟨(R u101 Z1985 101),Z6370,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2875,(R Z7149 u71 71),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z504 78),Z3881,Z7666,(R u78 Z504 78)⟩,⟨Z1243,Z5472,Z1243,Z1243⟩,⟨Z2242,(R Z6631 u108 108),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7242,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z732,(R Z4845 u8 8),Z7805,Z732⟩,⟨Z1446,Z5764,Z1446,Z1446⟩,⟨Z2461,Z6794,Z2461,Z2461⟩,⟨Z3259,Z7338,Z3259,Z3259⟩⟩,⟨⟨(R Z932 u66 66),Z4955,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1598 91),(R Z6140 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2694 116),(R Z7051 u71 71),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3388,Z7433,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3725,(R Z7571 u108 108),(R Z167 u8 8)⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨(R Z2061 u102 102),Z6438,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u116 Z2898 116),(R Z7171 u71 71),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z565,(R Z4750 u8 8),(R Z7698 u108 108),Z565⟩,⟨Z1324,Z5570,Z1324,Z1324⟩,⟨(R u38 Z2346 38),Z6710,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u57 Z3112 57),Z7270,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4867 u8 8),(R Z7831 u108 108),(R (R Z799 u8 8) u14 14)⟩,⟨Z1501,Z5821,Z1501,Z1501⟩,⟨(R u121 Z2516 121),Z6818,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,Z7368,Z3277,Z3277⟩⟩,⟨⟨Z990,Z4984,Z990,Z990⟩,⟨Z1649,Z6174,Z1649,Z1649⟩,⟨Z2764,(R (R Z7075 u71 71) u108 108),Z2764,Z2764⟩,⟨Z3470,Z7463,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3789,Z7607,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1195 u71 71),Z5361,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u98 Z2160 98),Z6490,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2934 121),Z7199,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4792 u8 8),Z7718,(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),Z5630,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,Z6751,Z2414,Z2414⟩,⟨Z3173,Z7294,Z3173,Z3173⟩⟩,⟨⟨Z820,(R Z4897 u8 8),Z820,Z820⟩,⟨(R u78 Z1534 78),Z5964,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u98 Z2586 98),Z6838,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3304,Z7389,Z3304,Z3304⟩⟩,⟨⟨(R u116 Z1035 116),Z5019,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6238,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2803 u102 102),(R Z7094 u71 71),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3522,Z7486,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7521,(R u1 Z15 1)⟩,⟨Z1097,Z5208,Z1097,Z1097⟩,⟨(R u116 Z1854 116),Z6320,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2854,(R Z7123 u71 71),Z2854,Z2854⟩⟩,⟨⟨Z462,Z3860,Z7642,Z462⟩,⟨(R Z1227 u8 8),Z5431,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2228,(R Z6604 u108 108),Z2228,Z2228⟩,⟨(R u121 Z2975 121),Z7226,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4830 u8 8),Z7785,(R u78 Z710 78)⟩,⟨(R u27 Z1400 27),Z5735,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,Z6779,Z2445,Z2445⟩,⟨Z3211,Z7320,Z3211,Z3211⟩⟩,⟨⟨Z901,Z4941,Z901,Z901⟩,⟨(R u27 Z1566 27),Z6026,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2682 116),Z6876,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3339,Z7417,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z7551 u108 108),(R u65 Z117 65)⟩,⟨Z1130,Z5287,Z1130,Z1130⟩,⟨(R u101 Z1996 101),Z6380,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u116 Z2886 116),(R (R Z7153 u71 71) u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4734 u8 8),(R Z7671 u108 108),(R u27 Z528 27)⟩,⟨Z1249,Z5510,Z1249,Z1249⟩,⟨Z2249,(R Z6646 u108 108),Z2249,Z2249⟩,⟨Z3052,Z7247,Z3052,Z3052⟩⟩,⟨⟨Z742,(R Z4849 u8 8),Z7810,Z742⟩,⟨Z1467,Z5771,Z1467,Z1467⟩,⟨Z2469,(R Z6799 u108 108),Z2469,Z2469⟩,⟨Z3264,Z7345,Z3264,Z3264⟩⟩,⟨⟨Z936,Z4962,Z936,Z936⟩,⟨Z1621,(R Z6148 u71 71),Z1621,Z1621⟩,⟨(R u116 Z2699 116),(R Z7056 u71 71),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3413,Z7439,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z185,Z3743,(R Z7581 u108 108),Z185⟩,⟨Z1152,Z5340,Z1152,Z1152⟩,⟨(R u57 Z2080 57),Z6452,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u116 Z2904 116),Z7180,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z580,(R Z4772 u8 8),Z7703,Z580⟩,⟨Z1330,Z5596,Z1330,Z1330⟩,⟨Z2367,(R Z6735 u71 71),Z2367,Z2367⟩,⟨(R u121 Z3137 121),(R Z7276 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4878 u8 8),Z7836,(R (R Z803 u8 8) u14 14)⟩,⟨Z1507,Z5847,Z1507,Z1507⟩,⟨Z2541,Z6823,Z2541,Z2541⟩,⟨Z3282,Z7372,Z3282,Z3282⟩⟩,⟨⟨(R Z1013 u52 52),Z4995,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1655,Z6188,Z1655,Z1655⟩,⟨Z2771,(R Z7080 u71 71),Z2771,Z2771⟩,⟨Z3475,(R Z7468 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u70 Z392 70),Z3817,(R Z7615 u108 108),(R u70 Z392 70)⟩,⟨(R Z1199 u71 71),Z5366,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2170,Z6510,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7203,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z4799 u8 8),Z7724,(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1382 91),Z5647,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2429,Z6756,Z2429,Z2429⟩,⟨Z3178,Z7299,Z3178,Z3178⟩⟩,⟨⟨(R u1 Z840 1),(R Z4901 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u78 Z1538 78),Z5972,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2616 u52 52),Z6854,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3308,Z7397,Z3308,Z3308⟩⟩,⟨⟨(R Z1063 u5 5),Z5032,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z1812 u97 97),Z6248,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2811,(R Z7101 u71 71),Z2811,Z2811⟩,⟨Z3543,Z7493,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,Z7536,(R u65 Z31 65)⟩,⟨Z1104,Z5228,Z1104,Z1104⟩,⟨(R u116 Z1863 116),Z6338,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2859,(R Z7137 u71 71),Z2859,Z2859⟩⟩,⟨⟨Z483,Z3864,Z7657,Z483⟩,⟨Z1233,Z5439,Z1233,Z1233⟩,⟨Z2232,Z6612,Z2232,Z2232⟩,⟨(R u121 Z2979 121),(R Z7231 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4835 u8 8),Z7794,(R u78 (R u70 Z714 70) 78)⟩,⟨(R u91 Z1421 91),Z5748,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,Z6784,Z2449,Z2449⟩,⟨Z3239,Z7327,Z3239,Z3239⟩⟩,⟨⟨Z908,Z4947,Z908,Z908⟩,⟨(R u91 Z1584 91),(R Z6110 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2686 116),(R Z7039 u71 71),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3353,Z7423,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3658,Z7556,(R Z139 u71 71)⟩,⟨(R u70 Z1135 70),Z5313,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R (R Z2036 u8 8) u39 39),Z6394,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u116 Z2890 116),(R Z7158 u71 71),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4739 u8 8),Z7676,(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5535,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),Z6664,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u52 52),Z7260,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z773,(R Z4854 u8 8),(R Z7818 u108 108),Z773⟩,⟨Z1481,Z5783,Z1481,Z1481⟩,⟨Z2476,Z6806,Z2476,Z2476⟩,⟨Z3268,Z7350,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z964 91),Z4968,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1629,(R Z6158 u71 71),Z1629,Z1629⟩,⟨(R u101 Z2736 101),(R Z7065 u71 71),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3437,Z7453,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3754,Z7587,(R Z190 u66 66)⟩,⟨Z1164,Z5346,Z1164,Z1164⟩,⟨(R u121 Z2102 121),(R Z6466 u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),Z7186,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z588,(R Z4780 u8 8),Z7707,Z588⟩,⟨Z1355,Z5609,Z1355,Z1355⟩,⟨(R Z2376 u102 102),(R (R Z6741 u71 71) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3144 121),Z7281,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4885 u8 8),Z7846,(R u78 Z807 78)⟩,⟨Z1515,Z5852,Z1515,Z1515⟩,⟨(R u116 Z2578 116),Z6828,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3293,(R Z7377 u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u116 Z1022 116),Z5002,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1752 98),Z6204,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2784,(R Z7084 u71 71),Z2784,Z2784⟩,⟨Z3493,(R Z7473 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z396,Z3824,Z7621,Z396⟩,⟨Z1203,Z5374,Z1203,Z1203⟩,⟨Z2193,Z6524,Z2193,Z2193⟩,⟨(R u121 Z2943 121),(R Z7208 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4815 u8 8),Z7732,(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1387 91),Z5670,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2433,Z6761,Z2433,Z2433⟩,⟨Z3187,Z7304,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z862 65),Z4923,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u78 Z1543 78),Z5986,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u116 Z2623 116),Z6858,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3312,Z7403,Z3312,Z3312⟩⟩,⟨⟨(R (R Z1068 u5 5) u53 53),Z5038,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7109 u71 71),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,⟨Z3548,Z7500,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3614,Z7541,(R u1 Z43 1)⟩,⟨Z1113,Z5239,Z1113,Z1113⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6350,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2867,(R Z7143 u71 71),Z2867,Z2867⟩⟩,⟨⟨Z495,Z3874,Z7661,Z495⟩,⟨Z1238,Z5452,Z1238,Z1238⟩,⟨Z2238,Z6624,Z2238,Z2238⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7236,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,(R Z4839 u8 8),(R Z7800 u108 108),Z724⟩,⟨(R u91 Z1426 91),Z5752,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2453,Z6788,Z2453,Z2453⟩,⟨Z3246,Z7334,Z3246,Z3246⟩⟩,⟨⟨Z920,Z4951,Z920,Z920⟩,⟨(R u91 Z1591 91),(R Z6126 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2690 116),(R (R Z7046 u71 71) u108 108),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3382,Z7428,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3694,Z7564,(R Z163 u8 8)⟩,⟨Z1139,Z5320,Z1139,Z1139⟩,⟨Z2057,Z6418,Z2057,Z2057⟩,⟨Z2894,(R Z7164 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z555 91),(R Z4744 u8 8),Z7685,(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5550,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z6672,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 Z3096 116),(R Z7265 u108 108),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z783,(R Z4858 u8 8),(R Z7824 u108 108),Z783⟩,⟨Z1495,Z5788,Z1495,Z1495⟩,⟨(R Z2484 u108 108),(R Z6811 u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3273,(R Z7363 u108 108),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z979 91),Z4979,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,(R Z6166 u71 71),Z1640,Z1640⟩,⟨(R u101 Z2745 101),(R Z7070 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3446,Z7459,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),Z3760,Z7602,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨Z1175,Z5353,Z1175,Z1175⟩,⟨Z2130,Z6474,Z2130,Z2130⟩,⟨(R u121 Z2930 121),Z7194,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z608,(R Z4785 u8 8),(R Z7713 u108 108),Z608⟩,⟨(R u27 Z1363 27),Z5625,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6746 u71 71),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3158,Z7286,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z816 78),(R Z4891 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1526 u14 14),Z5872,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u116 Z2582 116),Z6833,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3300,Z7383,Z3300,Z3300⟩⟩,⟨⟨(R u116 Z1030 116),Z5013,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6222,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2794,(R Z7089 u71 71),Z2794,Z2794⟩,⟨Z3515,Z7478,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3829,Z7630,(R Z404 u71 71)⟩,⟨Z1210,Z5401,Z1210,Z1210⟩,⟨Z2214,Z6570,Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z7213,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4821 u8 8),Z7773,(R Z670 u69 69)⟩,⟨(R u91 Z1391 91),Z5710,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2437,Z6768,Z2437,Z2437⟩,⟨Z3202,Z7309,Z3202,Z3202⟩⟩,⟨⟨Z878,Z4927,Z878,Z878⟩,⟨Z1548,Z6000,Z1548,Z1548⟩,⟨Z2646,(R Z6864 u108 108),Z2646,Z2646⟩,⟨Z3316,Z7408,Z3316,Z3316⟩⟩,⟨⟨Z1079,Z5044,Z1079,Z1079⟩,⟨Z1836,Z6294,Z1836,Z1836⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z7113 u71 71),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩,⟨Z3568,Z7506,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7516,(R u1 Z6 1)⟩,⟨(R Z1094 u69 69),Z5197,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u98 Z1848 98),Z6314,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2843,(R Z7120 u71 71),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z450 65),Z3854,Z7637,(R u65 Z450 65)⟩,⟨Z1223,Z5420,Z1223,Z1223⟩,⟨Z2222,Z6598,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7221,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),(R Z4826 u8 8),(R Z7780 u108 108),(R u78 (R u70 Z706 70) 78)⟩,⟨(R u27 Z1396 27),Z5725,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2442,Z6776,Z2442,Z2442⟩,⟨Z3208,Z7317,Z3208,Z3208⟩⟩,⟨⟨Z896,Z4938,Z896,Z896⟩,⟨(R u27 Z1560 27),Z6018,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2679 116),Z6872,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3325,Z7414,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z7547 u108 108),(R u1 Z100 1)⟩,⟨(R u70 Z1127 70),Z5269,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u101 Z1986 101),(R Z6374 u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2879,(R Z7150 u71 71),Z2879,Z2879⟩⟩,⟨⟨(R Z509 u66 66),Z3882,(R Z7667 u108 108),(R Z509 u66 66)⟩,⟨Z1244,Z5481,Z1244,Z1244⟩,⟨Z2243,(R Z6632 u108 108),Z2243,Z2243⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7243,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,(R Z4846 u8 8),Z7806,Z733⟩,⟨Z1447,Z5765,Z1447,Z1447⟩,⟨Z2463,Z6795,Z2463,Z2463⟩,⟨Z3260,Z7340,Z3260,Z3260⟩⟩,⟨⟨(R Z933 u66 66),Z4956,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1606,(R (R Z6142 u71 71) u108 108),Z1606,Z1606⟩,⟨(R u116 Z2695 116),(R Z7052 u71 71),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z172,Z3727,Z7572,Z172⟩,⟨Z1149,Z5333,Z1149,Z1149⟩,⟨(R Z2063 u102 102),Z6440,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨Z2899,Z7175,Z2899,Z2899⟩⟩,⟨⟨Z570,(R Z4769 u8 8),Z7699,Z570⟩,⟨Z1325,Z5571,Z1325,Z1325⟩,⟨(R (R Z2352 u14 14) u45 45),(R Z6731 u71 71),(R (R Z2352 u14 14) u45 45),(R (R Z2352 u14 14) u45 45)⟩,⟨(R u57 Z3118 57),Z7271,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z800 u14 14),(R Z4872 u8 8),(R Z7832 u108 108),(R Z800 u14 14)⟩,⟨Z1502,Z5829,Z1502,Z1502⟩,⟨(R u121 Z2523 121),Z6820,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3279,Z7369,Z3279,Z3279⟩⟩,⟨⟨Z1000,Z4987,Z1000,Z1000⟩,⟨Z1650,Z6176,Z1650,Z1650⟩,⟨Z2766,(R Z7076 u71 71),Z2766,Z2766⟩,⟨Z3471,Z7465,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3792,Z7609,(R (R Z326 u5 5) u39 39)⟩,⟨Z1196,Z5362,Z1196,Z1196⟩,⟨(R u98 Z2161 98),Z6502,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2936 121),Z7200,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4795 u8 8),Z7720,(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z5631,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2416,Z6752,Z2416,Z2416⟩,⟨Z3174,Z7295,Z3174,Z3174⟩⟩,⟨⟨Z830,(R Z4898 u8 8),Z830,Z830⟩,⟨Z1535,Z5966,Z1535,Z1535⟩,⟨(R u98 Z2587 98),Z6848,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3305,Z7390,Z3305,Z3305⟩⟩,⟨⟨Z1036,Z5020,Z1036,Z1036⟩,⟨Z1799,Z6240,Z1799,Z1799⟩,⟨(R Z2804 u102 102),(R Z7098 u71 71),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3524,Z7487,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3598,Z7531,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1099,Z5210,Z1099,Z1099⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6322 u108 108),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2855,(R Z7125 u71 71),Z2855,Z2855⟩⟩,⟨⟨(R Z480 u14 14),Z3861,Z7652,(R Z480 u14 14)⟩,⟨Z1228,Z5432,Z1228,Z1228⟩,⟨Z2229,Z6606,Z2229,Z2229⟩,⟨(R u121 Z2976 121),Z7227,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z4831 u8 8),Z7786,(R u78 (R u70 Z711 70) 78)⟩,⟨(R u27 Z1401 27),Z5736,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2446,Z6780,Z2446,Z2446⟩,⟨Z3219,Z7324,Z3219,Z3219⟩⟩,⟨⟨Z904,Z4942,Z904,Z904⟩,⟨(R u27 Z1571 27),(R Z6102 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2683 116),Z6881,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3341,Z7420,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7552,(R u65 Z118 65)⟩,⟨(R u70 Z1131 70),Z5288,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u101 Z1998 101),Z6384,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,(R (R Z7155 u71 71) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u27 Z531 27),(R Z4735 u8 8),(R Z7672 u108 108),(R u27 Z531 27)⟩,⟨Z1252,Z5513,Z1252,Z1252⟩,⟨(R u101 Z2304 101),(R Z6652 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3064,Z7257,Z3064,Z3064⟩⟩,⟨⟨Z760,(R Z4850 u8 8),Z7811,Z760⟩,⟨Z1469,Z5772,Z1469,Z1469⟩,⟨Z2470,Z6800,Z2470,Z2470⟩,⟨Z3265,(R Z7346 u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z941 27),Z4963,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,(R Z6150 u71 71),Z1622,Z1622⟩,⟨(R u101 Z2729 101),(R Z7060 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3415,Z7441,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z186,Z3745,Z7582,Z186⟩,⟨Z1155,Z5341,Z1155,Z1155⟩,⟨(R u121 Z2093 121),Z6458,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2905,(R Z7181 u108 108),Z2905,Z2905⟩⟩,⟨⟨Z582,(R Z4773 u8 8),Z7704,Z582⟩,⟨Z1331,Z5600,Z1331,Z1331⟩,⟨(R u78 Z2368 78),(R Z6736 u71 71),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z3138 121),(R Z7277 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4879 u8 8),Z7840,(R u78 Z804 78)⟩,⟨Z1509,Z5848,Z1509,Z1509⟩,⟨(R u116 Z2568 116),Z6824,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3283,Z7374,Z3283,Z3283⟩⟩,⟨⟨(R Z1014 u52 52),Z4997,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1656,Z6190,Z1656,Z1656⟩,⟨(R Z2775 u53 53),(R Z7081 u71 71),(R Z2775 u53 53),(R Z2775 u53 53)⟩,⟨Z3488,(R Z7469 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z393 70),Z3818,(R Z7616 u108 108),(R u70 Z393 70)⟩,⟨(R Z1200 u71 71),Z5370,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2172,Z6512,Z2172,Z2172⟩,⟨(R u121 Z2940 121),Z7204,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R Z4802 u8 8),Z7726,(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1383 91),Z5648,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2430,(R Z6757 u108 108),Z2430,Z2430⟩,⟨Z3180,(R Z7300 u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u1 Z842 1),(R Z4902 u8 8),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1539,Z5974,Z1539,Z1539⟩,⟨(R Z2618 u52 52),Z6855,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3309,Z7399,Z3309,Z3309⟩⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z5033,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z1813 u97 97),Z6250,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2813,(R Z7104 u71 71),Z2813,Z2813⟩,⟨Z3545,(R Z7494 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3603,Z7537,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1106,Z5231,Z1106,Z1106⟩,⟨(R u101 Z1895 101),Z6340,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2861,(R (R Z7138 u71 71) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R Z484 u14 14),Z3866,Z7658,(R Z484 u14 14)⟩,⟨Z1234,Z5441,Z1234,Z1234⟩,⟨Z2233,Z6618,Z2233,Z2233⟩,⟨(R u121 Z2980 121),Z7232,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4836 u8 8),Z7795,(R u78 (R u70 Z715 70) 78)⟩,⟨(R u91 Z1422 91),Z5749,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,Z6785,Z2450,Z2450⟩,⟨Z3240,Z7329,Z3240,Z3240⟩⟩,⟨⟨Z909,Z4948,Z909,Z909⟩,⟨(R u91 Z1585 91),(R Z6114 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2687 116),(R Z7041 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3355,Z7425,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7558,Z141⟩,⟨Z1136,Z5314,Z1136,Z1136⟩,⟨Z2054,Z6398,Z2054,Z2054⟩,⟨(R u116 Z2891 116),(R Z7160 u71 71),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4740 u8 8),Z7677,(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5540,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6666,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3075,Z7262,Z3075,Z3075⟩⟩,⟨⟨(R Z774 u71 71),(R Z4855 u8 8),(R Z7820 u108 108),(R Z774 u71 71)⟩,⟨Z1487,Z5784,Z1487,Z1487⟩,⟨Z2481,Z6807,Z2481,Z2481⟩,⟨Z3269,Z7351,Z3269,Z3269⟩⟩,⟨⟨(R u91 Z967 91),Z4972,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1630,(R Z6159 u71 71),Z1630,Z1630⟩,⟨(R u101 Z2738 101),(R Z7066 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3441,(R Z7454 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3756,Z7597,(R Z191 u66 66)⟩,⟨Z1167,Z5349,Z1167,Z1167⟩,⟨(R u121 Z2106 121),(R Z6468 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2926 57),Z7188,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z590,(R Z4781 u8 8),Z7709,Z590⟩,⟨Z1356,Z5613,Z1356,Z1356⟩,⟨Z2382,(R Z6742 u71 71),Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7282,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z808,(R Z4886 u8 8),Z7847,Z808⟩,⟨Z1518,Z5869,Z1518,Z1518⟩,⟨(R u116 (R u98 Z2579 98) 116),Z6830,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3294,(R Z7378 u108 108),Z3294,Z3294⟩⟩,⟨⟨(R u116 Z1025 116),Z5005,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6206 u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2786,(R Z7086 u71 71),Z2786,Z2786⟩,⟨Z3495,Z7474,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z397,Z3825,Z7622,Z397⟩,⟨Z1205,Z5378,Z1205,Z1205⟩,⟨Z2196,Z6526,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7209,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z647 78),(R Z4816 u8 8),(R Z7769 u108 108),(R u78 Z647 78)⟩,⟨(R u91 Z1388 91),Z5671,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,Z6762,Z2434,Z2434⟩,⟨Z3195,Z7305,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z866 65),Z4924,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5988,Z1544,Z1544⟩,⟨(R u116 Z2626 116),Z6860,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3313,(R Z7404 u108 108),Z3313,Z3313⟩⟩,⟨⟨Z1070,Z5039,Z1070,Z1070⟩,⟨Z1823,Z6274,Z1823,Z1823⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7110 u71 71),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,⟨Z3550,Z7503,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3615,Z7543,Z88⟩,⟨Z1117,Z5243,Z1117,Z1117⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6354,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2868,(R (R Z7145 u71 71) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z497 78),Z3875,Z7662,(R u78 Z497 78)⟩,⟨Z1239,Z5457,Z1239,Z1239⟩,⟨Z2239,Z6626,Z2239,Z2239⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7237,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z726,(R Z4842 u8 8),(R Z7801 u108 108),Z726⟩,⟨(R u91 Z1427 91),Z5760,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2454,Z6790,Z2454,Z2454⟩,⟨Z3247,Z7335,Z3247,Z3247⟩⟩,⟨⟨Z922,Z4952,Z922,Z922⟩,⟨(R u91 Z1592 91),(R Z6134 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2691 116),(R Z7047 u71 71),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3384,Z7429,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3696,Z7565,(R Z164 u8 8)⟩,⟨(R u70 Z1140 70),Z5324,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2058 u102 102),Z6419,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2895,(R Z7165 u71 71),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z557 91),(R Z4746 u8 8),Z7686,(R u91 Z557 91)⟩,⟨Z1307,Z5562,Z1307,Z1307⟩,⟨Z2325,Z6702,Z2325,Z2325⟩,⟨(R Z3101 u108 108),Z7266,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z787,(R Z4861 u8 8),(R Z7825 u108 108),Z787⟩,⟨Z1496,Z5818,Z1496,Z1496⟩,⟨(R Z2486 u108 108),Z6812,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3274,Z7364,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z980 91),Z4980,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,(R Z6168 u71 71),Z1641,Z1641⟩,⟨(R u101 Z2746 101),(R Z7071 u71 71),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3447,Z7460,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3762,Z7603,(R (R Z321 u5 5) u8 8)⟩,⟨Z1176,Z5356,Z1176,Z1176⟩,⟨Z2133,Z6482,Z2133,Z2133⟩,⟨(R u121 Z2931 121),(R Z7195 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z612,(R Z4786 u8 8),(R Z7715 u108 108),Z612⟩,⟨(R u27 Z1365 27),Z5627,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6747 u71 71),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3167,Z7290,Z3167,Z3167⟩⟩,⟨⟨(R u78 Z817 78),(R Z4892 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1531,(R Z5958 u71 71),Z1531,Z1531⟩,⟨(R u116 (R u98 Z2583 98) 116),Z6834,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3301,Z7385,Z3301,Z3301⟩⟩,⟨⟨(R u116 Z1031 116),Z5014,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,⟨Z2797,(R Z7090 u71 71),Z2797,Z2797⟩,⟨Z3517,Z7480,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z406,Z3830,Z7631,Z406⟩,⟨Z1212,Z5412,Z1212,Z1212⟩,⟨(R Z2217 u108 108),Z6572,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),Z7214,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4822 u8 8),Z7774,(R u78 (R u70 Z699 70) 78)⟩,⟨(R u91 Z1392 91),Z5713,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,Z6771,Z2438,Z2438⟩,⟨Z3204,Z7311,Z3204,Z3204⟩⟩,⟨⟨Z883,Z4930,Z883,Z883⟩,⟨Z1553,(R Z6002 u108 108),Z1553,Z1553⟩,⟨(R u116 Z2674 116),(R Z6866 u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3317,Z7409,Z3317,Z3317⟩⟩,⟨⟨(R Z1089 u69 69),Z5051,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z1841 u34 34) u52 52),Z6298,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2834,(R Z7115 u71 71),Z2834,Z2834⟩,⟨Z3570,Z7509,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7517,(R u1 Z9 1)⟩,⟨Z1095,Z5204,Z1095,Z1095⟩,⟨(R u116 Z1850 116),Z6316,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2847,(R (R Z7121 u71 71) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z455,Z3858,Z7638,Z455⟩,⟨(R Z1224 u8 8),Z5421,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2224,(R Z6602 u108 108),Z2224,Z2224⟩,⟨(R u121 Z2973 121),Z7224,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4827 u8 8),Z7782,(R u78 (R u70 Z708 70) 78)⟩,⟨(R u27 Z1398 27),Z5729,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,Z6777,Z2443,Z2443⟩,⟨Z3209,Z7318,Z3209,Z3209⟩⟩,⟨⟨Z897,Z4939,Z897,Z897⟩,⟨(R u27 Z1564 27),Z6020,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2680 116),Z6873,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3326,Z7415,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R Z7549 u108 108),(R u1 Z101 1)⟩,⟨Z1128,Z5276,Z1128,Z1128⟩,⟨(R u101 Z1987 101),(R Z6376 u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2881 u52 52),(R Z7151 u71 71),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z512,Z3883,(R Z7668 u108 108),Z512⟩,⟨Z1246,Z5490,Z1246,Z1246⟩,⟨Z2245,(R Z6642 u108 108),Z2245,Z2245⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7245,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z735,(R Z4847 u8 8),Z7807,Z735⟩,⟨Z1455,Z5767,Z1455,Z1455⟩,⟨Z2464,Z6797,Z2464,Z2464⟩,⟨Z3262,Z7341,Z3262,Z3262⟩⟩,⟨⟨(R Z934 u66 66),Z4959,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1617,(R (R Z6144 u71 71) u108 108),Z1617,Z1617⟩,⟨(R u116 Z2696 116),(R Z7053 u71 71),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3403,(R Z7437 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z175,Z3729,Z7577,Z175⟩,⟨Z1150,Z5338,Z1150,Z1150⟩,⟨Z2064,Z6442,Z2064,Z2064⟩,⟨(R u116 Z2902 116),Z7176,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z576,(R Z4770 u8 8),Z7700,Z576⟩,⟨Z1328,Z5587,Z1328,Z1328⟩,⟨Z2356,(R Z6733 u71 71),Z2356,Z2356⟩,⟨(R u121 Z3132 121),(R Z7272 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4874 u8 8),Z7834,(R (R Z801 u8 8) u14 14)⟩,⟨Z1504,Z5832,Z1504,Z1504⟩,⟨(R u121 Z2529 121),Z6821,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,(R Z7370 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z1001,Z4991,Z1001,Z1001⟩,⟨Z1653,Z6182,Z1653,Z1653⟩,⟨(R u38 Z2767 38),(R Z7077 u71 71),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3472,Z7466,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u70 Z390 70),Z3810,Z7610,(R u70 Z390 70)⟩,⟨(R Z1197 u71 71),Z5363,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u98 Z2163 98),Z6504,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2937 121),Z7201,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4797 u8 8),Z7721,(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),Z5634,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,Z6753,Z2418,Z2418⟩,⟨Z3176,Z7296,Z3176,Z3176⟩⟩,⟨⟨(R u1 Z833 1),(R Z4899 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u78 Z1536 78),Z5968,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,⟨Z3306,Z7395,Z3306,Z3306⟩⟩,⟨⟨Z1042,Z5022,Z1042,Z1042⟩,⟨Z1809,Z6242,Z1809,Z1809⟩,⟨(R Z2805 u102 102),(R Z7099 u71 71),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3525,Z7488,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3599,(R Z7532 u108 108),(R u65 Z25 65)⟩,⟨Z1100,Z5211,Z1100,Z1100⟩,⟨(R u98 Z1857 98),Z6326,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2856,(R Z7126 u71 71),Z2856,Z2856⟩⟩,⟨⟨(R Z481 u14 14),Z3862,(R Z7653 u108 108),(R Z481 u14 14)⟩,⟨Z1229,Z5433,Z1229,Z1229⟩,⟨Z2230,Z6608,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z7229,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4833 u8 8),Z7788,(R u78 (R u70 Z712 70) 78)⟩,⟨(R u27 Z1403 27),Z5737,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2447,Z6781,Z2447,Z2447⟩,⟨Z3233,(R Z7325 u108 108),Z3233,Z3233⟩⟩,⟨⟨Z905,Z4945,Z905,Z905⟩,⟨(R u27 Z1572 27),(R Z6104 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2684 116),Z6882,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3351,Z7421,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,Z7554,(R u65 Z129 65)⟩,⟨(R u70 Z1133 70),Z5291,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2009 u71 71),Z6390,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2888,(R (R Z7156 u71 71) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z541 91),(R Z4737 u8 8),Z7673,(R u91 Z541 91)⟩,⟨Z1254,Z5519,Z1254,Z1254⟩,⟨(R u101 Z2307 101),Z6654,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3071,(R Z7258 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z771 u71 71),(R Z4851 u8 8),Z7815,(R Z771 u71 71)⟩,⟨Z1470,Z5773,Z1470,Z1470⟩,⟨Z2471,Z6803,Z2471,Z2471⟩,⟨Z3266,Z7347,Z3266,Z3266⟩⟩,⟨⟨(R u27 Z945 27),Z4964,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1626,(R Z6152 u71 71),Z1626,Z1626⟩,⟨(R u101 Z2732 101),(R (R Z7061 u71 71) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3417,Z7442,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3752,Z7583,(R Z188 u66 66)⟩,⟨Z1157,Z5342,Z1157,Z1157⟩,⟨(R u121 Z2096 121),Z6462,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2909,Z7182,Z2909,Z2909⟩⟩,⟨⟨Z583,(R Z4774 u8 8),(R Z7705 u108 108),Z583⟩,⟨Z1345,Z5601,Z1345,Z1345⟩,⟨(R u78 Z2371 78),(R Z6737 u71 71),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z3142 121),Z7278,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4881 u8 8),Z7841,(R u78 Z805 78)⟩,⟨Z1511,Z5850,Z1511,Z1511⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6826,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3291,Z7375,Z3291,Z3291⟩⟩,⟨⟨(R Z1015 u52 52),Z4999,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1657,Z6200,Z1657,Z1657⟩,⟨Z2781,(R Z7082 u71 71),Z2781,Z2781⟩,⟨Z3489,(R Z7471 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z394 70),Z3820,Z7618,(R u70 Z394 70)⟩,⟨Z1201,Z5371,Z1201,Z1201⟩,⟨Z2175,Z6521,Z2175,Z2175⟩,⟨(R u121 Z2941 121),Z7206,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),(R Z4813 u8 8),Z7730,(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1384 91),Z5656,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,Z6758,Z2431,Z2431⟩,⟨Z3181,Z7301,Z3181,Z3181⟩⟩,⟨⟨(R u1 Z849 1),(R Z4903 u8 8),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u78 Z1540 78),Z5978,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2619 u52 52),(R Z6856 u108 108),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3310,Z7400,Z3310,Z3310⟩⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z5036,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z1814 u97 97),Z6262,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2815,(R Z7106 u71 71),Z2815,Z2815⟩,⟨Z3546,Z7495,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3604,(R Z7539 u108 108),(R u1 Z37 1)⟩,⟨Z1108,Z5234,Z1108,Z1108⟩,⟨(R u101 Z1896 101),Z6342,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2862,(R Z7139 u71 71),Z2862,Z2862⟩⟩,⟨⟨(R Z485 u14 14),Z3868,Z7659,(R Z485 u14 14)⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨Z2234,Z6620,Z2234,Z2234⟩,⟨(R u121 Z2981 121),Z7233,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4837 u8 8),(R Z7797 u108 108),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u91 Z1423 91),Z5750,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R Z6786 u108 108),Z2451,Z2451⟩,⟨Z3241,Z7330,Z3241,Z3241⟩⟩,⟨⟨Z911,Z4949,Z911,Z911⟩,⟨(R u91 Z1586 91),(R Z6118 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2688 116),(R Z7044 u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3357,Z7426,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,Z3690,Z7559,Z161⟩,⟨(R u70 Z1137 70),Z5315,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2055,Z6402,Z2055,Z2055⟩,⟨(R u116 Z2892 116),(R Z7161 u71 71),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4741 u8 8),Z7679,(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5544,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6668,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u52 52),Z7263,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4856 u8 8),(R Z7821 u108 108),(R Z775 u71 71)⟩,⟨Z1493,Z5785,Z1493,Z1493⟩,⟨(R Z2482 u108 108),Z6809,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3270,Z7352,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z970 91),Z4977,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1631,(R Z6160 u71 71),Z1631,Z1631⟩,⟨(R u101 Z2740 101),(R Z7068 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3443,Z7455,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3757,(R Z7598 u108 108),(R Z193 u66 66)⟩,⟨Z1170,Z5350,Z1170,Z1170⟩,⟨(R Z2112 u97 97),Z6470,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2927 57),Z7190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z596,(R Z4782 u8 8),Z7710,Z596⟩,⟨Z1357,Z5615,Z1357,Z1357⟩,⟨Z2392,(R Z6743 u71 71),Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7284,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4887 u8 8),Z7852,(R u78 Z814 78)⟩,⟨(R Z1521 u14 14),Z5870,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u116 Z2580 116),Z6831,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3296,(R Z7380 u108 108),Z3296,Z3296⟩⟩,⟨⟨Z1027,Z5008,Z1027,Z1027⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6210,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2790,(R Z7087 u71 71),Z2790,Z2790⟩,⟨Z3510,Z7476,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z398,Z3826,Z7624,Z398⟩,⟨Z1206,Z5381,Z1206,Z1206⟩,⟨Z2207,Z6530,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7210,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z650 78),(R Z4818 u8 8),Z7770,(R u78 Z650 78)⟩,⟨(R u91 Z1389 91),Z5691,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,Z6764,Z2435,Z2435⟩,⟨Z3198,Z7306,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z868 65),Z4925,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u78 Z1545 78),Z5996,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u116 Z2630 116),Z6861,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3314,Z7405,Z3314,Z3314⟩⟩,⟨⟨Z1072,Z5040,Z1072,Z1072⟩,⟨Z1825,Z6282,Z1825,Z1825⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7111 u71 71) u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,⟨Z3564,Z7504,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3616,Z7544,(R u1 Z89 1)⟩,⟨Z1122,Z5260,Z1122,Z1122⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6358,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2869,(R Z7146 u71 71),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z498 78),Z3879,Z7664,(R u78 Z498 78)⟩,⟨Z1240,Z5462,Z1240,Z1240⟩,⟨Z2240,(R Z6629 u108 108),Z2240,Z2240⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7240,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z728,(R Z4843 u8 8),(R Z7802 u108 108),Z728⟩,⟨(R u91 Z1428 91),Z5761,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,Z6791,Z2455,Z2455⟩,⟨Z3251,(R Z7336 u108 108),Z3251,Z3251⟩⟩,⟨⟨Z924,Z4953,Z924,Z924⟩,⟨(R u91 Z1596 91),(R Z6136 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2692 116),(R Z7048 u71 71),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3385,Z7431,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z165,Z3716,Z7569,Z165⟩,⟨(R u70 Z1141 70),Z5325,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2059 u102 102),(R Z6422 u108 108),(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u116 Z2896 116),(R Z7166 u71 71),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4747 u8 8),Z7687,(R u91 Z558 91)⟩,⟨Z1318,Z5568,Z1318,Z1318⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨Z3105,Z7267,Z3105,Z3105⟩⟩,⟨⟨Z796,(R Z4864 u8 8),(R Z7826 u108 108),Z796⟩,⟨Z1498,Z5819,Z1498,Z1498⟩,⟨(R Z2487 u108 108),Z6815,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3275,Z7365,Z3275,Z3275⟩⟩,⟨⟨(R u91 Z982 91),Z4981,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,Z6170,Z1642,Z1642⟩,⟨Z2748,(R Z7073 u71 71),Z2748,Z2748⟩,⟨Z3449,(R Z7461 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3763,(R Z7605 u108 108),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1178,Z5357,Z1178,Z1178⟩,⟨(R u98 Z2148 98),Z6484,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2932 121),Z7196,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4787 u8 8),(R Z7716 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1372 27),Z5628,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2409,Z6749,Z2409,Z2409⟩,⟨Z3168,Z7291,Z3168,Z3168⟩⟩,⟨⟨(R u78 Z818 78),(R Z4895 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u78 Z1532 78),(R Z5960 u71 71),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u98 Z2584 98),Z6836,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3302,Z7386,Z3302,Z3302⟩⟩,⟨⟨(R u116 Z1033 116),Z5017,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1773,Z6234,Z1773,Z1773⟩,⟨(R Z2800 u102 102),(R Z7092 u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3519,Z7481,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3833,Z7634,(R u1 Z411 1)⟩,⟨Z1216,Z5415,Z1216,Z1216⟩,⟨(R Z2219 u108 108),Z6578,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),Z7215,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4823 u8 8),Z7775,(R u78 (R u70 Z702 70) 78)⟩,⟨(R u91 Z1393 91),Z5714,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,(R Z6772 u108 108),Z2439,Z2439⟩,⟨Z3205,Z7312,Z3205,Z3205⟩⟩,⟨⟨Z885,Z4933,Z885,Z885⟩,⟨(R u27 Z1554 27),(R Z6004 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2675 116),(R Z6867 u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3319,Z7410,Z3319,Z3319⟩⟩,⟨⟨(R Z1091 u69 69),Z5052,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R Z1842 u34 34) u52 52),Z6302,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2837,(R Z7116 u71 71),Z2837,Z2837⟩,⟨Z3572,Z7511,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33291 ok33291)
