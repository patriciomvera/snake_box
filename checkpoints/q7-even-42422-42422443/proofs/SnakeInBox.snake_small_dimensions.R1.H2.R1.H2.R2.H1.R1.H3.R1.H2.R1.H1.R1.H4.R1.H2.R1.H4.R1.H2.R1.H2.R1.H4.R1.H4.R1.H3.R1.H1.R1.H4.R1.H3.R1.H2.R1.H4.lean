import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s19400 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035935128356700206) (lf 286725) (lf 286725)) (node (lf 9076653869361316282518) (lf 7305631310497920057364) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332690034775) (lf 141304224768221)) (node (node (lf 10403094675) (lf 1135024766928781398) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 7248412720) (lf 17114325151) (lf 17114325151)) (lf 61029942616135) (lf 3227907)) (node (node (lf 121506840682645) (lf 9372062987713613070400) (lf 121506840682645) (lf 121506840682645)) (lf 1925325) (lf 68726792478821) (lf 3293515)) (node (node (lf 11745435815) (lf 1044916484389896204) (lf 11745435815) (lf 11745435815)) (lf 14967038151) (lf 2007157) (lf 3359103))) (node (node (node (lf 565253) (lf 1144021519816441908) (lf 565253) (lf 565253)) (node (lf 12953526425) (lf 8191345242015231868948) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161129118) (lf 141304358887615)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1044942872938086468) (lf 1614019) (lf 1614019)) (lf 57731273498665) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 9150666049822886068324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7315496973) (lf 110621361578709332567638062) (lf 3539287)) (node (node (lf 15570641062) (lf 108856349163532) (lf 15570641062) (lf 15570641062)) (lf 16711852233) (lf 16980549845) (lf 878288799225069596))) (node (node (node (lf 9740205152083657146372) (lf 1026927930309902400) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 2072763) (lf 1044923081459892256) (lf 2072763) (lf 2072763)) (lf 17248821469) (lf 70927023808577)) (node (node (lf 828750302635278484) (lf 9372026939125384740892) (lf 828750302635278484) (lf 828750302635278484)) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3506485)) (node (node (lf 6509830169) (lf 1112496870032703508) (lf 6509830169) (lf 6509830169)) (lf 7583965257) (lf 62129856946225) (lf 3408231)) (node (node (lf 4362477615) (lf 7248412684) (lf 4362477615) (lf 4362477615)) (lf 6376087579) (lf 113643749955258445950943288) (lf 1144021518205829148))) (node (node (node (lf 270351) (lf 1144024264971190283) (lf 270351) (lf 270351)) (node (lf 4362592287) (lf 107757508788260) (lf 4362592287) (lf 4362592287)) (lf 59930430971973) (lf 141304358969585)) (node (node (lf 51129505521691) (lf 9150666016837537234984) (lf 51129505521691) (lf 51129505521691)) (lf 7047028807) (lf 128108474212521) (lf 3440961)) (node (node (lf 1008911880453079192) (lf 135805256138832) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 121510330785989) (lf 140753663541480) (lf 3539315)) (node (node (lf 12416622741) (lf 1071934784022118414) (lf 12416622741) (lf 12416622741)) (lf 105180088500219139439820828) (lf 8389615707) (lf 900827139132686376)))) (node (node (node (node (lf 1106053) (lf 1144021519413788718) (lf 1106053) (lf 1106053)) (node (lf 3825639449) (lf 990873288056274964) (lf 3825639449) (lf 3825639449)) (lf 69825364418591) (lf 17249050869)) (node (node (lf 29139004497941) (lf 1080987063388209163) (lf 29139004497941) (lf 29139004497941)) (node (lf 11806492703664705503264) (lf 130849266565168) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 108203214782563847118569510) (lf 3547567)) (node (node (lf 1302559) (lf 9150593976835685220424) (lf 1302559) (lf 1302559)) (lf 1794243) (lf 13429788193594314408036) (lf 3244369)) (node (node (lf 11745419399) (lf 84667764260876) (lf 11745419399) (lf 11745419399)) (lf 15101255893) (lf 8121131061) (lf 107215269134347))) (node (node (node (lf 2483200005) (lf 963877535123947578) (lf 2483200005) (lf 2483200005)) (node (lf 16711622809) (lf 1044916484659019796) (lf 16711622809) (lf 16711622809)) (lf 70925010329693) (lf 9445881521099734106334)) (node (node (lf 10671562903) (lf 1144046259834699888) (lf 10671562903) (lf 10671562903)) (node (lf 55531042054213) (lf 8781650087062056714310) (lf 55531042054213) (lf 55531042054213)) (lf 66527500754985) (lf 3326235)) (node (node (lf 1318945) (lf 9372081032898448162936) (lf 1318945) (lf 1318945)) (lf 6376005711) (lf 140203907735727) (lf 3293533)) (node (node (lf 128655344124066) (lf 127550328537100) (lf 128655344124066) (lf 128655344124066)) (lf 16711950489) (lf 16443416757) (lf 878304192388087836))) (node (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 16980123829) (lf 882793495143153696) (lf 16980123829) (lf 16980123829)) (lf 1153045214564941984) (lf 70926889590897)) (node (node (lf 50031738740763) (lf 8855301938875533361192) (lf 50031738740763) (lf 50031738740763)) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3424567)) (node (node (lf 106113677910173) (lf 107764152565808) (lf 106113677910173) (lf 106113677910173)) (lf 14295916691) (lf 62129856716849) (lf 3309929)) (node (node (lf 7583703081) (lf 130849266565132) (lf 7583703081) (lf 7583703081)) (lf 14832853147) (lf 141303956283625) (lf 1008913529518686238))) (node (node (node (lf 5436088335) (lf 1008922877850550356) (lf 5436088335) (lf 5436088335)) (node (lf 8523341883) (lf 127550328799268) (lf 8523341883) (lf 8523341883)) (lf 107598678076773038304280612) (lf 141304358772929)) (node (node (lf 18143888187405) (lf 9371846805035894243374) (lf 18143888187405) (lf 18143888187405)) (lf 7047094345) (lf 136904835670185) (lf 3195205)) (node (node (lf 1859747) (lf 135805658841168) (lf 1859747) (lf 1859747)) (lf 16443416773) (lf 17181843688) (lf 3424633)) (node (node (lf 516135) (lf 891790796914212878) (lf 516135) (lf 516135)) (lf 123709890928797) (lf 16980599019) (lf 1026927928699289640)))) (node (node (node (node (lf 1335431) (lf 954870335466537012) (lf 1335431) (lf 1335431)) (node (lf 8120705081) (lf 8117450179329202356244) (lf 8120705081) (lf 8120705081)) (lf 105785658228184424395685918) (lf 2089087)) (node (node (lf 117110136316053) (lf 1144037463741677664) (lf 117110136316053) (lf 117110136316053)) (node (lf 141300197744801) (lf 891820485607211076) (lf 141300197744801) (lf 141300197744801)) (lf 9076870068535266394310) (lf 3260685)) (node (node (lf 122606352326811) (lf 9371972920119112007752) (lf 122606352326811) (lf 122606352326811)) (lf 5436448837) (lf 13429788193594314358860) (lf 3391829)) (node (node (lf 7046766631) (lf 891800691847462924) (lf 7046766631) (lf 7046766631)) (lf 16711950551) (lf 7852564565) (lf 900827138058944536))) (node (node (node (lf 581639) (lf 1080971125435793466) (lf 581639) (lf 581639)) (node (lf 11585104751532957909018) (lf 8117288053041151606810) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 70925010313249) (lf 9408965512754617893054)) (node (node (lf 7895918115861830975622) (lf 9371846792941266337816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125908377215173) (lf 1153043558988234832) (lf 125908377215173) (lf 125908377215173)) (lf 62129454227497) (lf 3178789)) (node (node (lf 35736342749209) (lf 16576282636) (lf 35736342749209) (lf 35736342749209)) (lf 7449862223) (lf 9372026984762366017742) (lf 3318163)) (node (node (lf 11745419407) (lf 107757508788236) (lf 11745419407) (lf 11745419407)) (lf 1117015867253227672) (lf 974951) (lf 1008913529384468508))) (node (node (node (lf 113260302033030) (lf 1008916274136809483) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482909) (lf 1153009474127659040) (lf 1482909) (lf 1482909)) (lf 15504023779) (lf 70926889525313)) (node (node (lf 837756402579759250) (lf 9371846801737359360040) (lf 837756402579759250) (lf 837756402579759250)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3359035)) (node (node (lf 123708011454623) (lf 130853897093168) (lf 123708011454623) (lf 123708011454623)) (lf 46734814781461) (lf 70926084186193) (lf 3211631)) (node (node (lf 1482931) (lf 720654008926339086) (lf 1482931) (lf 1482931)) (lf 1810525) (lf 17249018089) (lf 1116999920575774750))) (node (node (node (lf 663565) (lf 1117009268907638868) (lf 663565) (lf 663565)) (node (lf 12953575611) (lf 1044942872669356080) (lf 12953575611) (lf 12953575611)) (lf 1099005867797004484) (lf 141303956250817)) (node (node (lf 10477894764999764770828) (lf 9371846811632964010042) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 15638012101) (lf 1925227) (lf 3162439)) (node (node (lf 10773348927599102173218) (lf 78070694395916) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 121510330671253) (lf 2056437) (lf 3187075)) (node (node (lf 1564857) (lf 1071934784022380558) (lf 1564857) (lf 1564857)) (lf 139103053652125) (lf 17114816731) (lf 1135014319756378152)))) (node (node (node (node (lf 873787397950718084) (lf 1035935128759353396) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416622761) (lf 8117459186528457113620) (lf 12416622761) (lf 12416622761)) (lf 140202699579551) (lf 115457138711704186634747966)) (node (node (lf 7822230220957885309074) (lf 1135032463510175844) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1153027620231119008) (lf 1071964470836330564) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1908841) (lf 3408153)) (node (node (lf 122606218076303) (lf 9372081006510169096264) (lf 122606218076303) (lf 122606218076303)) (lf 7315497029) (lf 69826572574767) (lf 3408215)) (node (node (lf 7046832169) (lf 107756703219724) (lf 7046832169) (lf 7046832169)) (lf 16711868569) (lf 16712114405) (lf 1080971123154092056))) (node (node (node (lf 335897) (lf 900827140743299136) (lf 335897) (lf 335897)) (node (lf 1581243) (lf 8117459189826991996954) (lf 1581243) (lf 1581243)) (lf 123710025212065) (lf 70927023841377)) (node (node (lf 10805780631) (lf 9297915703657241051164) (lf 10805780631) (lf 10805780631)) (lf 8412634141899923931268) (lf 66528037642313) (lf 3375413)) (node (node (lf 35736342732825) (lf 12013371404) (lf 35736342732825) (lf 35736342732825)) (lf 16040845519) (lf 1974385) (lf 3514795)) (node (node (lf 131404458745999) (lf 990900775847247884) (lf 131404458745999) (lf 131404458745999)) (lf 1794139) (lf 2023655) (lf 1080949679992627228))) (node (node (node (lf 122893) (lf 1080973869248479243) (lf 122893) (lf 122893)) (node (lf 1135012671697354908) (lf 5369102372) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 57731139264581) (lf 70926620958785)) (node (node (lf 981886983952621714) (lf 8855446054063609479208) (lf 981886983952621714) (lf 981886983952621714)) (lf 57729259987013) (lf 132506789388489) (lf 3522875)) (node (node (lf 123708011454617) (lf 135802840252484) (lf 123708011454617) (lf 123708011454617)) (lf 12544308438262509879364) (lf 70926084153393) (lf 3441009)) (node (node (lf 1482805) (lf 882783596853985294) (lf 1482805) (lf 1482805)) (lf 53332555767837) (lf 9445854497302812360888) (lf 878297596123529256))) (node (node (node (lf 663585) (lf 1026938375871692886) (lf 663585) (lf 663585)) (node (lf 12819325103) (lf 108858899480624) (lf 12819325103) (lf 12819325103)) (lf 134155788370116) (lf 9482770506747171569856)) (node (node (lf 10805813403) (lf 9150666030031676768320) (lf 10805813403) (lf 10805813403)) (lf 99740291233317385855844362) (lf 16040943843) (lf 3162443)) (node (node (lf 3154452519) (lf 81367081844748) (lf 3154452519) (lf 3154452519)) (lf 12618104422856248672278) (lf 2056419) (lf 3416479)) (node (node (lf 1564851) (lf 693635711844433940) (lf 1564851) (lf 1564851)) (lf 9298167940976811278492) (lf 70926889607277) (lf 954870335063883822))))) (node (node (node (node (node (lf 286731) (lf 1080971124630487086) (lf 286731) (lf 286731)) (node (lf 1515577) (lf 720657309608706068) (lf 1515577) (lf 1515577)) (lf 69825498701911) (lf 17249050875)) (node (node (lf 14161240211) (lf 1144031966183538774) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 130849266335792) (lf 1581121) (lf 1581121)) (lf 108203214782563847118798918) (lf 3318163)) (node (node (lf 14832378013) (lf 9372081002112122585152) (lf 14832378013) (lf 14832378013)) (lf 1695939) (lf 68727060930661) (lf 3342667)) (node (node (lf 15503532199) (lf 720660604922314764) (lf 15503532199) (lf 15503532199)) (lf 14967038103) (lf 8389599349) (lf 3383707))) (node (node (node (lf 1409392645) (lf 878307492936286266) (lf 1409392645) (lf 1409392645)) (node (lf 16711688377) (lf 8560280123490093989908) (lf 16711688377) (lf 16711688377)) (lf 9371954918370892693662) (lf 141304358756543)) (node (node (lf 2080579607) (lf 1144040762276560998) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 999907975236288582) (lf 1630403) (lf 1630403)) (lf 66528037642343) (lf 3195163)) (node (node (lf 8191210140627843104910) (lf 9298276037806919712880) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14832738501) (lf 110621361578709332299202606) (lf 3178845)) (node (node (lf 127555698237606) (lf 5369102348) (lf 127555698237606) (lf 127555698237606)) (lf 16711852185) (lf 16980549813) (lf 878294296783290396))) (node (node (node (lf 106507) (lf 1035935129564659776) (lf 106507) (lf 106507)) (node (lf 16980074653) (lf 882793493264105504) (lf 16980074653) (lf 16980074653)) (lf 15101304993) (lf 70927023743073)) (node (node (lf 1269787) (lf 8855193846986918133790) (lf 1269787) (lf 1269787)) (lf 56630687899719) (lf 108807751488355205353373736) (lf 3522869)) (node (node (lf 53330676293657) (lf 98416223453204) (lf 53330676293657) (lf 53330676293657)) (lf 7584096337) (lf 62129856913489) (lf 3424615)) (node (node (lf 7583703087) (lf 130849266335756) (lf 7583703087) (lf 7583703087)) (lf 14967087323) (lf 13872528070710259515448) (lf 878297595452440606))) (node (node (node (lf 401423) (lf 1144024264971190339) (lf 401423) (lf 401423)) (node (lf 8523358271) (lf 990899676335603748) (lf 8523358271) (lf 8523358271)) (lf 59930430971941) (lf 141304358969537)) (node (node (lf 15944730714125) (lf 9298239969427482083368) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874309) (lf 136905372803273) (lf 3522881)) (node (node (lf 1008911880453062808) (lf 12013371472) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14832804037) (lf 16175186152) (lf 3252619)) (node (node (lf 16443154581) (lf 882783597659455502) (lf 16443154581) (lf 16443154581)) (lf 105181121531399715726917660) (lf 8389615675) (lf 954870334661230632)))) (node (node (node (node (lf 1204357) (lf 878304193998700596) (lf 1204357) (lf 1204357)) (node (lf 8120639541) (lf 81369229557780) (lf 8120639541) (lf 8120639541)) (lf 105785658228184424664186958) (lf 17249050845)) (node (node (lf 46731190542357) (lf 1080987068958376032) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788228421268019740704) (lf 891820483728162884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 128108608643271) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 9371954905720602493000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1925315) (lf 13429734148749317144652) (lf 3260753)) (node (node (lf 15503581351) (lf 990876586591076364) (lf 15503581351) (lf 15503581351)) (lf 16711868629) (lf 8389566565) (lf 878287699444989976))) (node (node (node (lf 4630683653) (lf 1008913531397734458) (lf 4630683653) (lf 4630683653)) (node (lf 9150449853405299277976) (lf 720660605996105754) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 70925010329681) (lf 9445881521099734106302)) (node (node (lf 14429659287) (lf 1135043458626453624) (lf 14429659287) (lf 14429659287)) (node (lf 97926090784102505085681668) (lf 999920069864292432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731273269289) (lf 3490077)) (node (node (lf 18144022470681) (lf 3422945292) (lf 18144022470681) (lf 18144022470681)) (lf 7449747535) (lf 140203773485231) (lf 3162463)) (node (node (lf 1433647) (lf 7248150540) (lf 1433647) (lf 1433647)) (lf 16711753881) (lf 9298276040562678857908) (lf 878307490923020316))) (node (node (node (lf 3154370575) (lf 1144021520621748288) (lf 3154370575) (lf 3154370575)) (node (lf 1581213) (lf 8117459193125526880288) (lf 1581213) (lf 1581213)) (lf 6913040483) (lf 70926889590881)) (node (node (lf 85232590831888008332066826) (lf 8412616109902717845544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3473719)) (node (node (lf 123705863954589) (lf 135802839924784) (lf 123705863954589) (lf 123705863954589)) (lf 14430134419) (lf 70926084186217) (lf 3178861)) (node (node (lf 7583834161) (lf 7231790287708884205582) (lf 7583834161) (lf 7583834161)) (lf 16846151899) (lf 17249018101) (lf 1026927928028200990))) (node (node (node (lf 5436219407) (lf 1026937276360065108) (lf 5436219407) (lf 5436219407)) (node (lf 4228243487) (lf 891820483057057840) (lf 4228243487) (lf 4228243487)) (lf 107598678058756990325784612) (lf 141304224751857)) (node (node (lf 51129505521685) (lf 9298239972726016966702) (lf 51129505521685) (lf 51129505521685)) (lf 13490512069) (lf 9150666052579048063176) (lf 3227973)) (node (node (lf 55528894275619) (lf 130853897093228) (lf 55528894275619) (lf 55528894275619)) (lf 14295802005) (lf 958547) (lf 3449251)) (node (node (lf 319511) (lf 990869989521752078) (lf 319511) (lf 319511)) (lf 139103322218701) (lf 16980599003) (lf 1035935127954047016)))) (node (node (node (node (lf 1597575) (lf 963877534721294388) (lf 1597575) (lf 1597575)) (node (lf 8120639529) (lf 8560172037099036901396) (lf 8120639529) (lf 8120639529)) (lf 140202833862871) (lf 70927023726687)) (node (node (lf 117110136348821) (lf 1035953271707844708) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526433) (lf 999906875724660804) (lf 12953526433) (lf 12953526433)) (lf 9076870068535266394278) (lf 3293453)) (node (node (lf 88521357582479) (lf 9371981927318366765128) (lf 88521357582479) (lf 88521357582479)) (lf 6241787981) (lf 1957999) (lf 3490133)) (node (node (lf 3288670245) (lf 87966299193356) (lf 3288670245) (lf 3288670245)) (lf 15101255833) (lf 7852564533) (lf 954870333587488792))) (node (node (node (lf 10134610055) (lf 1116999922454822970) (lf 10134610055) (lf 10134610055)) (node (lf 1532059) (lf 882790193923653658) (lf 1532059) (lf 1532059)) (lf 12987084341976450695248) (lf 2105473)) (node (node (lf 1253401) (lf 7822176177757792567324) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 130849266565200) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738633) (lf 3227941)) (node (node (lf 53328528793625) (lf 135802839924748) (lf 53328528793625) (lf 53328528793625)) (lf 14966972615) (lf 8855513644349823500462) (lf 3342687)) (node (node (lf 12819226767) (lf 990899676335603724) (lf 12819226767) (lf 12819226767)) (lf 1117010369560772760) (lf 974935) (lf 1026927927893983260))) (node (node (node (lf 113261375774854) (lf 1008916280780783688) (lf 113261375774854) (lf 113261375774854)) (node (lf 2072757) (lf 9445777888822361391136) (lf 2072757) (lf 2072757)) (lf 15504007331) (lf 70926889394241)) (node (node (lf 981871590655615122) (lf 8265096200508301541416) (lf 981871590655615122) (lf 981871590655615122)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3391803)) (node (node (lf 106113677893785) (lf 107764152664132) (lf 106113677893785) (lf 106113677893785)) (lf 51132995510293) (lf 70926084186161) (lf 3260783)) (node (node (lf 1532083) (lf 720654011073822734) (lf 1532083) (lf 1532083)) (lf 68725987057755) (lf 141303956185273) (lf 1135014319085289502))) (node (node (node (lf 3288604685) (lf 1135023667417153620) (lf 3288604685) (lf 3288604685)) (node (lf 12953575599) (lf 107759387836464) (lf 12953575599) (lf 12953575599)) (lf 134155989721314) (lf 141303956119745)) (node (node (lf 10478164982626875818004) (lf 8265042170506912530496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 127556839325892) (lf 7449976939) (lf 3211591)) (node (node (lf 10773348921001831055364) (lf 78072573444108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 9003002017000365523092) (lf 2007267) (lf 3219847)) (node (node (lf 1515687) (lf 5903651739295679725588) (lf 1515687) (lf 1515687)) (lf 9298167940976811344076) (lf 17114816699) (lf 1144021519011135528)))) (node (node (node (node (lf 106501) (lf 1080971125033140276) (lf 106501) (lf 106501)) (node (lf 12416622745) (lf 8560181044298291658772) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161194702) (lf 115457138711704186634616894)) (node (node (lf 7822230218758660702340) (lf 1144039662764933220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1597507) (lf 8560280149878373056580) (lf 1597507) (lf 1597507)) (lf 62129454243941) (lf 3424537)) (node (node (lf 122606218043535) (lf 9372026969911710318676) (lf 122606218043535) (lf 122606218043535)) (lf 5167947789) (lf 69826438291503) (lf 3424599)) (node (node (lf 89464347826477860678582308) (lf 5369004044) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15101239497) (lf 16712114389) (lf 1116999920173121560))) (node (node (node (lf 598041) (lf 954870336271843392) (lf 598041) (lf 598041)) (node (lf 12953542813) (lf 882793492458536992) (lf 12953542813) (lf 12953542813)) (lf 17248821471) (lf 70927023841345)) (node (node (lf 101715631349909) (lf 9297942725255005323292) (lf 101715631349909) (lf 101715631349909)) (lf 8412670170696942895236) (lf 66528037642281) (lf 3391797)) (node (node (lf 4362346525) (lf 98415820537870) (lf 4362346525) (lf 4362346525)) (lf 14966972559) (lf 62129856946281) (lf 3457381)) (node (node (lf 1071961176664227982) (lf 120952453726220) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6376104027) (lf 2023639) (lf 1080971123422527516))) (node (node (node (lf 2214715405) (lf 1080973874818842696) (lf 2214715405) (lf 2214715405)) (node (lf 1564735) (lf 7248150564) (lf 1564735) (lf 1564735)) (lf 57731139264549) (lf 70926084087873)) (node (node (lf 1286173) (lf 9298167911833444024360) (lf 1286173) (lf 1286173)) (lf 4899528773) (lf 132506789388457) (lf 3350935)) (node (node (lf 864779649745649816) (lf 135802974240838) (lf 864779649745649816) (lf 864779649745649816)) (lf 12544308438262509879316) (lf 70926083956785) (lf 3482023)) (node (node (lf 11363716797751741530148) (lf 78070694674446) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 68725987057693) (lf 2056315) (lf 878300894658461736))) (node (node (node (lf 663601) (lf 1035945575126450262) (lf 663601) (lf 663601)) (node (lf 17114325179) (lf 120952453726256) (lf 17114325179) (lf 17114325179)) (lf 134155989721284) (lf 9482770504547611443392)) (node (node (lf 121506840682651) (lf 9298239982621621616704) (lf 121506840682651) (lf 121506840682651)) (lf 1695949) (lf 16846282987) (lf 3195211)) (node (node (lf 6912548903) (lf 882786895388639244) (lf 6912548903) (lf 6912548903)) (lf 12618104419007622332438) (lf 2056403) (lf 3441021)) (node (node (lf 1564839) (lf 8117261028144852451348) (lf 1564839) (lf 1564839)) (lf 9298154428528259072156) (lf 70926889558109) (lf 963877534318641198))))) (node (node (node (node (node (lf 286739) (lf 1116999921649516590) (lf 286739) (lf 286739)) (node (lf 4362543157) (lf 8117288049742616723476) (lf 4362543157) (lf 4362543157)) (lf 53332690001951) (lf 16980599005)) (node (node (lf 7748434236364146507923) (lf 1026943873429831776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806208975238511067168) (lf 140746078945328) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 108203214782563847118798886) (lf 3326211)) (node (node (lf 14832345237) (lf 9371900862525073948744) (lf 14832345237) (lf 14832345237)) (lf 1794255) (lf 68726792429645) (lf 3178833)) (node (node (lf 11745419427) (lf 84665616777228) (lf 11745419427) (lf 11745419427)) (lf 14430036119) (lf 8121131109) (lf 3441023))) (node (node (node (lf 2483134469) (lf 900827140340645946) (lf 2483134469) (lf 2483134469)) (node (lf 12416524441) (lf 990873289130475540) (lf 12416524441) (lf 12416524441)) (lf 1843297) (lf 140204578824415)) (node (node (lf 5838675991) (lf 1117024662070427760) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 1044943972181082182) (lf 1728707) (lf 1728707)) (lf 62129454243881) (lf 3244315)) (node (node (lf 8191210140627843072142) (lf 9372063014101892137072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1695823) (lf 140203907735783) (lf 3195229)) (node (node (lf 15570763945) (lf 120952453464076) (lf 15570763945) (lf 15570763945)) (lf 16711950537) (lf 16443547861) (lf 878297595318222876))) (node (node (node (lf 221195) (lf 1080971125838446656) (lf 221195) (lf 221195)) (node (lf 1581237) (lf 8117450185926272122912) (lf 1581237) (lf 1581237)) (lf 141302345474209) (lf 70927023743041)) (node (node (lf 32437673631771) (lf 9371846796239801221150) (lf 32437673631771) (lf 32437673631771)) (lf 56629748359175) (lf 132506789404901) (lf 3359031)) (node (node (lf 6510092321) (lf 882803943590625306) (lf 6510092321) (lf 6510092321)) (lf 101553901350691461298487368) (lf 70926084202577) (lf 3457383)) (node (node (lf 4362477609) (lf 140746078945292) (lf 4362477609) (lf 4362477609)) (lf 14832853203) (lf 13872496543863466164280) (lf 878307491057238046))) (node (node (node (lf 663567) (lf 1144024269602144328) (lf 663567) (lf 663567)) (node (lf 4228341807) (lf 999906875724562468) (lf 4228341807) (lf 4228341807)) (lf 57731139018789) (lf 141304358904033)) (node (node (lf 51129237069845) (lf 9372026945722454507560) (lf 51129237069845) (lf 51129237069845)) (lf 5436416069) (lf 136905372803241) (lf 3547567)) (node (node (lf 1335331) (lf 16576774224) (lf 1335331) (lf 1335331)) (lf 16443482325) (lf 17181843694) (lf 3375481)) (node (node (lf 1098979476296319124) (lf 8117450176030667472910) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 139103053766813) (lf 8523833403) (lf 963877533915988008)))) (node (node (node (node (lf 1597573) (lf 878307492533633076) (lf 1597573) (lf 1597573)) (node (lf 4362543145) (lf 990873288056373268) (lf 4362543145) (lf 4362543145)) (lf 105784551419033653416149022) (lf 16980549853)) (node (node (lf 46732801155093) (lf 1117015865977405536) (lf 46732801155093) (lf 46732801155093)) (node (lf 11806492703664302850080) (lf 8117459212916736180292) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 131407277777095) (lf 3227913)) (node (node (lf 86441664369572614550765582) (lf 8855464086054305038408) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1925339) (lf 13429788193594314408012) (lf 3293521)) (node (node (lf 8486285992611741450374) (lf 87964151709708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430150809) (lf 8389566549) (lf 878300893584719896))) (node (node (node (lf 4630814725) (lf 1026927929907249210) (lf 4630814725) (lf 4630814725)) (node (lf 1531963) (lf 7305631313796454940698) (lf 1531963) (lf 1531963)) (lf 70925010329633) (lf 9445881521099733975230)) (node (node (lf 14429642899) (lf 1144050657881211000) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 1153042459476590672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642341) (lf 3359007)) (node (node (lf 2214846493) (lf 12012879884) (lf 2214846493) (lf 2214846493)) (lf 6375989319) (lf 140203773452463) (lf 3211615)) (node (node (lf 26941189316623) (lf 130849266073612) (lf 26941189316623) (lf 26941189316623)) (lf 1117015867253227720) (lf 991351) (lf 900827138327379996))) (node (node (node (lf 113811198828687) (lf 954873085252239432) (lf 113811198828687) (lf 113811198828687)) (node (lf 2072769) (lf 990879885126402080) (lf 2072769) (lf 2072769)) (lf 7181475939) (lf 70926889590849)) (node (node (lf 85232590957988797898440714) (lf 8855337967672552390696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 8486466157489772093634) (lf 132506789404873) (lf 3506487)) (node (node (lf 106113677910169) (lf 12013142064) (lf 106113677910169) (lf 106113677910169)) (lf 1744981) (lf 62129722695761) (lf 3244397)) (node (node (lf 434227) (lf 693632411162066958) (lf 434227) (lf 434227)) (lf 14967070875) (lf 16712114409) (lf 1035935127282958366))) (node (node (node (lf 270349) (lf 1035944475614822484) (lf 270349) (lf 270349)) (node (lf 8523341871) (lf 107757508788272) (lf 8523341871) (lf 8523341871)) (lf 128108474425541) (lf 141304224751809)) (node (node (lf 51129505521677) (lf 9371846808334429126708) (lf 51129505521677) (lf 51129505521677)) (lf 128106595147973) (lf 9150634525732254580904) (lf 3293509)) (node (node (lf 55528894308389) (lf 78068546912268) (lf 55528894308389) (lf 55528894308389)) (lf 16443416725) (lf 1007699) (lf 3506553)) (node (node (lf 93696104730989123072213014) (lf 1044913185855504398) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139103322218653) (lf 16980598971) (lf 1080971124227833896)))) (node (node (node (node (lf 1597587) (lf 1008913530995081268) (lf 1597587) (lf 1597587)) (node (lf 8120639513) (lf 882786898073387028) (lf 8120639513) (lf 8120639513)) (lf 123710025162911) (lf 70927023726655)) (node (node (lf 6641530511650192507012) (lf 1080989267981631588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17248559265) (lf 1044942872669454404) (lf 17248559265) (lf 17248559265)) (lf 9076843046387410583718) (lf 3326221)) (node (node (lf 105014166282383) (lf 9150666034429723279432) (lf 105014166282383) (lf 105014166282383)) (lf 7315529805) (lf 69826572574823) (lf 3539285)) (node (node (lf 57727649128485) (lf 990879885126008844) (lf 57727649128485) (lf 57727649128485)) (lf 16711868617) (lf 7852433461) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 1135014320964337722) (lf 11208351879) (lf 11208351879)) (node (lf 16845856923) (lf 84667764441114) (lf 16845856923) (lf 16845856923)) (lf 12987084341976450695200) (lf 70927023841401)) (node (node (lf 10330428900450345598996) (lf 8264898035527627112476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8412670172896167502018) (lf 140746079174736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500738601) (lf 3309861)) (node (node (lf 4362346527) (lf 12013142028) (lf 4362346527) (lf 4362346527)) (lf 16040714439) (lf 9372026984762365821102) (lf 3375457)) (node (node (lf 16040452239) (lf 1044942872669356044) (lf 16040452239) (lf 16040452239)) (lf 1117015867253129368) (lf 2040055) (lf 1035935127148740636))) (node (node (node (lf 113261375897743) (lf 1026930679290298440) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980025501) (lf 1071944679627259936) (lf 16980025501) (lf 16980025501)) (lf 8634112179769926238370) (lf 70926621089889)) (node (node (lf 981886983952629915) (lf 8855392010868080934952) (lf 981886983952629915) (lf 981886983952629915)) (lf 1646665) (lf 128108608430249) (lf 3440955)) (node (node (lf 123705863938201) (lf 135802840023108) (lf 123705863938201) (lf 123705863938201)) (lf 64327672045589) (lf 62129722499121) (lf 3285391)) (node (node (lf 1466531) (lf 8560009904213916385294) (lf 1466531) (lf 1466531)) (lf 68725718605853) (lf 17249018041) (lf 1144001175226662923))) (node (node (node (lf 5436219405) (lf 1144030866671910996) (lf 5436219405) (lf 5436219405)) (node (lf 12953575583) (lf 1071964470836232240) (lf 12953575583) (lf 12953575583)) (lf 127558718603460) (lf 141303419248833)) (node (node (lf 10478164982626875817996) (lf 9371846814931498893376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 876621) (lf 7315742819) (lf 3227975)) (node (node (lf 10773348927599102173188) (lf 693635708220506124) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1761367) (lf 2007251) (lf 3375485)) (node (node (lf 1515671) (lf 7231817312605183361044) (lf 1515671) (lf 1515671)) (lf 8265136760400524181660) (lf 9372081034554964132026) (lf 878307492130979886)))) (node (node (node (node (lf 172037) (lf 1116999922052169780) (lf 172037) (lf 172037)) (node (lf 16711622837) (lf 990873288056635412) (lf 16711622837) (lf 16711622837)) (lf 8265145767599913156766) (lf 141304358985967)) (node (node (lf 7822230220957683957892) (lf 1080990367493259366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 565315) (lf 990899677409542212) (lf 565315) (lf 565315)) (lf 66527500755045) (lf 3490073)) (node (node (lf 122608365592719) (lf 9150621006130030886998) (lf 122608365592719) (lf 122608365592719)) (lf 7315628109) (lf 110621361578709332567834702) (lf 3473751)) (node (node (lf 12349415590) (lf 127550328438796) (lf 12349415590) (lf 12349415590)) (lf 16711950549) (lf 16712114357) (lf 1135014318682636312))) (node (node (node (lf 598057) (lf 963877535526600768) (lf 598057) (lf 598057)) (node (lf 16980123835) (lf 87968178274336) (lf 16980123835) (lf 16980123835)) (lf 15101321377) (lf 70927023808625)) (node (node (lf 10805780629) (lf 9298023790048298139676) (lf 10805780629) (lf 10805780629)) (lf 8412670172895966150788) (lf 62129453998121) (lf 3424565)) (node (node (lf 6509830173) (lf 98415820800014) (lf 6509830173) (lf 6509830173)) (lf 16040714383) (lf 70926084202605) (lf 3539301)) (node (node (lf 35737416622121) (lf 122052099571724) (lf 35737416622121) (lf 35737416622121)) (lf 6241869851) (lf 2039929) (lf 1116999920441557020))) (node (node (node (lf 3288457229) (lf 1117002671837872200) (lf 3288457229) (lf 3288457229)) (node (lf 4362592315) (lf 130849266073636) (lf 4362592315) (lf 4362592315)) (lf 59930162520133) (lf 141304359002353)) (node (node (lf 18143888236565) (lf 8855464068462118993960) (lf 18143888236565) (lf 18143888236565)) (lf 57729796874311) (lf 136904835899593) (lf 3375425)) (node (node (lf 1008894837821505688) (lf 122057803939920) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14832804051) (lf 111225898279995991730552880) (lf 3359091)) (node (node (lf 11363716797751741530132) (lf 1044913185855242254) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 68725718556749) (lf 8523849851) (lf 878304193193394216))) (node (node (node (lf 5436219425) (lf 1080981571400237142) (lf 5436219425) (lf 5436219425)) (node (lf 12819226783) (lf 122052099571760) (lf 12819226783) (lf 12819226783)) (lf 1892455) (lf 9482761497348356702400)) (node (node (lf 14832345243) (lf 9372026958916594040896) (lf 14832345243) (lf 14832345243)) (lf 1679555) (lf 1958123) (lf 3244363)) (node (node (lf 6912532515) (lf 81369229328396) (lf 6912532515) (lf 6912532515)) (lf 12618104422856248573974) (lf 1859795) (lf 3506557)) (node (node (lf 1564823) (lf 8559982885914686996500) (lf 1564823) (lf 1564823)) (lf 9298167940976408625308) (lf 70926889492573) (lf 1008913530592428078))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320159031342) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825639465) (lf 882786895388770324) (lf 3825639465) (lf 3825639465)) (lf 69825498701855) (lf 141304224719069)) (node (node (lf 1220629) (lf 1035951072684589152) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705568800) (lf 1071984262045827120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 108203214755541699262988326) (lf 3514795)) (node (node (lf 990879889489084564) (lf 9371909869724328706120) (lf 990879889489084564) (lf 990879889489084564)) (lf 1925327) (lf 110016824881924623630630988) (lf 3211601)) (node (node (lf 15503515811) (lf 882790193923571724) (lf 15503515811) (lf 15503515811)) (lf 9076798001593970114710) (lf 8121131093) (lf 3539327))) (node (node (node (lf 4630618117) (lf 954870335869190202) (lf 4630618117) (lf 4630618117)) (node (lf 16711622825) (lf 9445723839029763080212) (lf 16711622825) (lf 16711622825)) (lf 53332690051153) (lf 140204578693311)) (node (node (lf 5838725143) (lf 1135039060579942512) (lf 5838725143) (lf 5838725143)) (node (lf 1859779) (lf 1071965570347958342) (lf 1859779) (lf 1859779)) (lf 66527500755017) (lf 3277083)) (node (node (lf 8191210140077751713934) (lf 9372081028500401651824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5436465223) (lf 132507192058031) (lf 3277149)) (node (node (lf 1532079) (lf 122052099309580) (lf 1532079) (lf 1532079)) (lf 15101141145) (lf 16443547829) (lf 878300893853155356))) (node (node (node (lf 9887797112474035109892) (lf 1116999922857476160) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953493661) (lf 8560172043696106668064) (lf 12953493661) (lf 12953493661)) (lf 17248821409) (lf 70927023611969)) (node (node (lf 32437673615379) (lf 8855274917277769089064) (lf 32437673615379) (lf 32437673615379)) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3408183)) (node (node (lf 88521357631641) (lf 98417028497440) (lf 88521357631641) (lf 88521357631641)) (lf 5839167571) (lf 70926084202545) (lf 3539303)) (node (node (lf 62126769446953) (lf 1071978764487606284) (lf 62126769446953) (lf 62126769446953)) (lf 16846135515) (lf 13872528070710259417144) (lf 954870333990141982))) (node (node (node (lf 3288604687) (lf 963886881576763476) (lf 3288604687) (lf 3288604687)) (node (lf 4228341791) (lf 107759387836452) (lf 4228341791) (lf 4228341791)) (lf 59930162274341) (lf 141304358904001)) (node (node (lf 51129237069837) (lf 9150422825756193669166) (lf 51129237069837) (lf 51129237069837)) (lf 7047028805) (lf 132506789159081) (lf 3178821)) (node (node (lf 1368227) (lf 130853897093200) (lf 1368227) (lf 1368227)) (lf 14832803989) (lf 140753663541480) (lf 3408249)) (node (node (lf 516153) (lf 8560172033800502018062) (lf 516153) (lf 516153)) (lf 139103322218709) (lf 17114833147) (lf 1008913530189774888)))) (node (node (node (node (lf 1204359) (lf 900827139937992756) (lf 1204359) (lf 1204359)) (node (lf 4362543129) (lf 7305793440084505690132) (lf 4362543129) (lf 4362543129)) (lf 105785658228184424664121374) (lf 1153060609606975708)) (node (node (lf 46732801187861) (lf 1135030264486920288) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575585) (lf 8560181070686570725444) (lf 12953575585) (lf 12953575585)) (lf 131407277777063) (lf 3178765)) (node (node (lf 88521357615247) (lf 9150611991234194735176) (lf 88521357615247) (lf 88521357615247)) (lf 1053962173398220994) (lf 13429788191944845590604) (lf 3375445)) (node (node (lf 1384489) (lf 882793492458504204) (lf 1384489) (lf 1384489)) (lf 15101255881) (lf 8389566517) (lf 878307490654584856))) (node (node (node (lf 13221666949) (lf 1035935129162006586) (lf 13221666949) (lf 13221666949)) (node (lf 1414197357364863026) (lf 720660608143589402) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 70925010313297) (lf 9445881518900173848766)) (node (node (lf 14429708439) (lf 1144052856904466556) (lf 14429708439) (lf 14429708439)) (node (lf 97926681115943859833552900) (lf 1071978764487606352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129454227529) (lf 3490079)) (node (node (lf 35736342749213) (lf 7986348044) (lf 35736342749213) (lf 35736342749213)) (lf 7449731143) (lf 140203773255855) (lf 3277151)) (node (node (lf 61026184060967) (lf 140746078683148) (lf 61026184060967) (lf 61026184060967)) (lf 1008923978503880856) (lf 1040503) (lf 954870333855924252))) (node (node (node (lf 95668115988614) (lf 963880284506996808) (lf 95668115988614) (lf 95668115988614)) (node (lf 16980123805) (lf 1044923081460154400) (lf 16980123805) (lf 16980123805)) (lf 6778806307) (lf 70926889525345)) (node (node (lf 85232590957989897410068490) (lf 9150485872852442087464) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3522871)) (node (node (lf 123705863954585) (lf 16576544816) (lf 123705863954585) (lf 123705863954585)) (lf 51132995624981) (lf 62129722695729) (lf 3309933)) (node (node (lf 483379) (lf 7231817309306648477710) (lf 483379) (lf 483379)) (lf 16846119067) (lf 16712114361) (lf 1080971123556745246))) (node (node (node (lf 401421) (lf 1080980471888609364) (lf 401421) (lf 401421)) (node (lf 8523341855) (lf 990899676335603760) (lf 8523341855) (lf 8523341855)) (lf 134705812644037) (lf 141303956250849)) (node (node (lf 51129237020685) (lf 9372026952319524274228) (lf 51129237020685) (lf 51129237020685)) (lf 15638012103) (lf 9150666052578913616040) (lf 3342661)) (node (node (lf 55528894275589) (lf 882783596853706764) (lf 55528894275589) (lf 55528894275589)) (lf 134705007206597) (lf 111830139851395718072385586) (lf 3539321)) (node (node (lf 1515699) (lf 78072573984782) (lf 1515699) (lf 1515699)) (lf 139103053717661) (lf 17114816747) (lf 1116999921246863400)))) (node (node (node (node (lf 1597603) (lf 1026927929504596020) (lf 1597603) (lf 1597603)) (node (lf 12953526453) (lf 891794095449096212) (lf 12953526453) (lf 12953526453)) (lf 140202833862815) (lf 115457138711704186634747998)) (node (node (lf 7822122132367603810436) (lf 1117018065000661092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 141300197695649) (lf 107759387934788) (lf 141300197695649) (lf 141300197695649)) (lf 9076870067985174806694) (lf 3375385)) (node (node (lf 122606352326799) (lf 9372026963314640552008) (lf 122606352326799) (lf 122606352326799)) (lf 6241755205) (lf 62129856897071) (lf 3359063)) (node (node (lf 7046766629) (lf 3221520396) (lf 7046766629) (lf 7046766629)) (lf 14430052505) (lf 16980582645) (lf 1026927927625547800))) (node (node (node (lf 13355835527) (lf 1144021520219095098) (lf 13355835527) (lf 13355835527)) (node (lf 12953542837) (lf 8117450182627737239578) (lf 12953542837) (lf 12953542837)) (lf 12987084341976450596896) (lf 70927023841393)) (node (node (lf 88520954929301) (lf 8855193845887406506012) (lf 88520954929301) (lf 88520954929301)) (node (lf 7822338331541218279556) (lf 9445777922907221852254) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 57731139051561) (lf 3457321)) (node (node (lf 53330676293663) (lf 16576544780) (lf 53330676293663) (lf 53330676293663)) (lf 13893165199) (lf 9372022478413690945710) (lf 3490145)) (node (node (lf 131403384938639) (lf 108857020432396) (lf 131403384938639) (lf 131403384938639)) (lf 1117015867118911640) (lf 2089207) (lf 1080949679992307723))) (node (node (node (lf 927837191354310790) (lf 1035937878545055816) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2072733) (lf 107756703318052) (lf 2072733) (lf 2072733)) (lf 1876069) (lf 70926621089857)) (node (node (lf 981886983818403986) (lf 9298113868637915480104) (lf 981886983818403986) (lf 981886983818403986)) (lf 44535120453701) (lf 136905372803301) (lf 3506491)) (node (node (lf 123708011454621) (lf 1112516664463523908) (lf 123708011454621) (lf 123708011454621)) (lf 64327135043605) (lf 70926084153425) (lf 3309935)) (node (node (lf 1466515) (lf 882783596853886990) (lf 1466515) (lf 1466515)) (lf 68725987057749) (lf 16712016057) (lf 1144021518340046878))) (node (node (node (lf 401441) (lf 1008923977362178134) (lf 401441) (lf 401441)) (node (lf 17114341567) (lf 108857020432432) (lf 17114341567) (lf 17114341567)) (lf 1099005867797004484) (lf 9482770506747171700928)) (node (node (lf 88521223397525) (lf 8855446067257749012544) (lf 88521223397525) (lf 88521223397525)) (lf 876635) (lf 8255283307) (lf 3293511)) (node (node (lf 1368103) (lf 720657306387382284) (lf 1368103) (lf 1368103)) (lf 52232641470535) (lf 2007219) (lf 3391869)) (node (node (lf 2023609) (lf 7305604288900155785236) (lf 2023609) (lf 2023609)) (lf 9298167940976811344028) (lf 2072701) (lf 900827139535339566)))) (node (node (node (node (lf 303109) (lf 1135014320561684532) (lf 303109) (lf 303109)) (node (lf 12953526441) (lf 1153002877057892372) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161194654) (lf 141304358887647)) (node (node (lf 7822230220957885309060) (lf 1117019164512288870) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 581699) (lf 8560289157077627813956) (lf 581699) (lf 581699)) (lf 57731273498697) (lf 3522841)) (node (node (lf 8191075032088930599054) (lf 9298240000213807661152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 6241755149) (lf 110620845065368920025317422) (lf 3490135)) (node (node (lf 127555698237606) (lf 107756703318028) (lf 127555698237606) (lf 127555698237606)) (lf 15101239449) (lf 16980549861) (lf 1144021517937393688))) (node (node (node (lf 4899282969) (lf 1008913531800387648) (lf 4899282969) (lf 4899282969)) (node (lf 1532061) (lf 87966299324448) (lf 1532061) (lf 1532061)) (lf 141302345490593) (lf 70927023808609)) (node (node (lf 12416458905) (lf 9371846795140289593372) (lf 12416458905) (lf 12416458905)) (lf 1630279) (lf 66527500509225) (lf 3473717)) (node (node (lf 4362346521) (lf 882803943187972116) (lf 4362346521) (lf 4362346521)) (lf 6510223433) (lf 62129856946257) (lf 3359079)) (node (node (lf 3288719401) (lf 127550328799244) (lf 3288719401) (lf 3288719401)) (lf 6376087635) (lf 13872528070710259515496) (lf 1135014318951071772))) (node (node (node (lf 5435940877) (lf 1135017070347386952) (lf 5435940877) (lf 5435940877)) (node (lf 4362592303) (lf 891820483057057828) (lf 4362592303) (lf 4362592303)) (lf 59930162520101) (lf 141304359002337)) (node (node (lf 18143888236557) (lf 9150611973642008690728) (lf 18143888236557) (lf 18143888236557)) (lf 5436416071) (lf 136904835899561) (lf 3408193)) (node (node (lf 1008911880453079196) (lf 135804584968272) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14295916741) (lf 141303419363561) (lf 3391859)) (node (node (lf 93091568007182266614972436) (lf 78072573722638) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 68725718556701) (lf 8389615723) (lf 878307491728326696))) (node (node (node (lf 1812111379) (lf 1117010368419266646) (lf 1812111379) (lf 1812111379)) (node (lf 17114325167) (lf 127550328799280) (lf 17114325167) (lf 17114325167)) (lf 57731273482279) (lf 3162371)) (node (node (lf 10805813397) (lf 9298276011418640646208) (lf 10805813397) (lf 10805813397)) (lf 1794253) (lf 1925347) (lf 3260747)) (node (node (lf 6912598055) (lf 990873288056143884) (lf 6912598055) (lf 6912598055)) (lf 14430134471) (lf 9224480056518695862450) (lf 3539325)) (node (node (lf 2023615) (lf 7231844334202947633172) (lf 2023615) (lf 2023615)) (lf 1826911) (lf 14020102025499227619420) (lf 1026927929101942830))))))
set_option maxRecDepth 524288 in
private def p19400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e2d98ac48b8716b42e145c78b5a171a2e0c5ad0b8117162d685c486f716cc1bd461b8b5e186a30bc5af0c2d18662d7861885970a7c16540cf808a033a066c04501990b2614f82c88197011406541db839a076a0efc1cd03bd0b1e14f82c6808f010c023475b81ee2ce2372c6e515451cee19e8b4a8e730cec5b046e5864e2aa236dc335165d1b6637286d88d3f1b9434f46c78ed61b1a003c6db000d1aa636d86a88df31dcc37c471f8e721c7a389c7390e251aae39c86aa8e571d6c39d47018ef21d7a37fc7790eed1b4e3bc86d28d5b1e0c35646818ec61a0237ac7630de91b2e3b886ca8cff1dc433f46fd8ee21caa2b7c7610add0be637f82f88df71bf417c46f98df60be2366c70105f11b2e37c82f883db1b340f646c98d9607b2363c6c903d91a1636381ec800f1a1400346818d02001a33fc67f000d2bc62dc8b14899f16e42674add8b6e2b7256bc22716152b562638af0957b16e456b4abb85ce2b52169c2a305a50b3615182cc8c5316dc31446318b6e18c2315c5b70c5517662da85d8856f0a8415b462f8b6e18ba042c1d7010912562dc8494923b16e455e44978b72125a248c5b909211d562dc8aba892716e424942cf85460b3a22ac2a708a90ad615082b4857b0a8415e42bb85420aea15cc2a105710e1e2dd8386836f0cf40db437185420dc2335c66b16091d4e2d6891c8e5f1d4c3aa872e963b010c071807f163a011a5b5c443167d2abe1e38aae96d30a8c1758370967f0c8c59f475785f60c141fa47318e621d5a5b3c46d08de15fa290c6130a412cb619d83c308722cb25b2c4f30a41142e56c850a959f07b42b78acf0d8d06de01a81b700a52abe1e2857e95472a8c196832f155d1b3e0f686e50d9d2d562e883b68d471dcc3514b4b836a2d5227fc4ff169517262e4867c96c30f3408c8b6096c720fc425863f108d2d865a880d29673043c59c4b5f845a2cda5aec5f10c5928a6514835315412d6e0d982008c4318840dc8534958306d456047438ed61d0a5acc06f13792d5e03789ba8ebf1d7c2b74b5589fa14d25a9c0d916a3003c0284aa7836a13f45534725836a0152357c7390d5d0f861f087250e0d1c6e3b5871a969f13ec27c857e954f06a400880568ba70a4410085d30cf92a8e5548aa706622a8a554c32b06522aa25a6c015061d2d2e0b481a8966b10fc59a4b49854e15fa5a3c4fd061d2d1621483e2968707640ba4b418522058234ac6db0d292cfe1b183f4967b06d402947258ee61c9259dc3c308412ce604089d0966f13f40d442b385e2175c1db82b309d51a9e3aa86a6966b187c21046038c0618242bf4b33817a0dac04b472988461ca2148c291052e0802598c1d703aa0062563cac70a192cbe24682ed05a12cb608b841c86e300bc1918371056d044e089811504012cae0bd8ab88e9f0c840118047158e142a211c7310e9d107e2118305083d2bbe2db827b15dd18b62db862c8e071c0c17c468d8ec61a32594c59b164f13945904b2584ee199c14c4231839e03141184b23839e08c23c0c7830f012c862da82270bb12c7e0fe82988dd31dcc3744b1d81962c6e350868e96331a5436d86ee8d7b1dac35e4b17811a0772368c7830da127d607389f493cf279c02f8a94899f133c58ac18309292c4e36f8284962327fc4bd80df13e92c3e053834706f5048e09181dc961b16dc209862d03fa0e1a3aec75d03b92c2e2da84df0bb12c262ad85530a8e2aca574c5b515d12c1e1ae857e95ef16b41058af6960b16d4113859709ca1762581c4e515e92c0613f853295fb16b42c38ac50b8a1c5e57e87168d87097c14246898d121b0a0eec1cd03b92bfe2db85e70c511c463bc8710932326444c782d713251b160f685c50d8a2bf63c187648d6f1d6c35b4afb8dc21da63b5876895f31a1c3b64af78b8a076c091c6bb0ecd047e08f81fd0245260e07289828dc71a24371469b8ed61a6a38ec71d0e8b1d6c3a24af18b6a166457881f30bb12bd62da859d043a17623aecaf301691a2e345875d0add2bce35d869895e3114424a447b83da11ec14246bb8ef21aea577c5f30c592bb634586c503d91cfe3c1873e95d702d4564c1ed15921a5a574c5970bb127ce07689f295cf179c2bf46dd8dba0a12058c0b104011a7607380df14091a1e343869c95cb074c2db85f30afd07960e881e494df29cc2fe8a6e95c70994570c5e3045d25b64b6805900ca018c4d14adf8f061c5a56ec5e70c55274e22180bd0202058a4e8c3c901a511ee56486dc88eb11d42b9847a9247248c492c9d300f62742491c07700f2276a47cc8f9124618ec4924adb8102034a4b8c5a508e11d261c082ce8d071a0c3a4496d92e201ec038896c92e3276c037897095b31d34375c7630dd50df62d9837c85a30a8c16841a5843e08940b041a1834207cc0d24ad7831611442494ad5853a0c64230802105592b4e1f186910e4f1d543934ad1853a0c64233802d05591bb62cf857e8d6b1bb439886b4959f1de43af46f18ee21bc2566c5410a152b2e0f686b915931e0c3624ac38502179c56146a18ee21a82563c74f0e621a4a359c7630d651cde39c8736845f073c1174ac5868e0de2561c5b7082e197c3164ac1867a015a55fc5b70a5a2af60c584969577060c24940ab870e02ac1db491d8b6216cc48e48e784ba097c4734ab9889612122dfc5ad0b7d) (ReplayFast.packedGroup 6 0x2e1e0178b86962b0c7c58a4af781ca2bda3a4c4a10e91142e18c850b05592b5e2cc8ad697ef09cc0dd4bf58a82147a206c3bb08192c062d384708eab2c0429844c988a213243aa4bf3864e0b7c164411182220f3407c80d297e31da436a4bef87022cb2553c037154d1dd634587750bfd2e2601b8b8896930a945a44333806e0cca5f6c29f07760cb43654beb882e18b25c7c2e1171d03de1e680f697070f2407d8b6a8d6b1ad41564ac587762e0a36cc2e11589186613485e5045e1b6430c452f87061072295c52b0a5e0c3a5f4c5e30bfd2f9e2c981dc976b10145da4be5811e0f645d64be382fe145c3b04be1842617025e7c269179d2f7e1d1809497bb029405a4bdb8da21ae25ecc58f03b92f5e2f18b2297ab09fc317461b8bba186a2e1c5830b852f4e30583f897a3179430d4bcf8bca101c30d4bcd8642011a5e5c6eb0df52f26306857e978f29cc03d8a96978b01f45244523806e1c34291873105ee14721fbc31307ed2f0e19782c895730cbc55c82c88a470cdc38687050e621bf4207840b02120dd402b82d3035611f42914bc182961e0a5a6c1cf04ce1b3a1e7c17b0896121a11ac3cf046a2d32155c02105ca0aaa59bc2f106c62cda3c3c44b08c213dc3c38760859300c416445078bee141a5dfc05102c200cc01a8290977b2b6c0b04bbb95962e925dcc10f0f052ede08b878286670a8c1758332973f08245cf4bb5814e1d7a30bc5dd0c2d2c762e88b1c81670dd405983b097671dbc2e24bb181560eb25d7c4b30b892eb61a3835a959f112c5674b8d806e0cdc16742cd866a0b325a6cb4d01ad19fe018867e966f0c8c15a4b318c1a11c258dc3e70b42183a534c417050218ba4f1c5ad042a028c363460786320c444e040cd80fe008c0668b1b008d172630385c882d3182c0b449df880a2dea25cc0a9024d05a646e89e30972277c18682950cfa19e42af85b70a4a0d94557847502d1278e1b188dc8a2301bc284c07114fd0bd628482f50a2112e60e98577097206d44f1893d00c625324f1c07b00ca24ea4efc9df07462372467c2e9119d2376081860b05fd06560ca88dc93bf040c5984973936201ac4b744b989720c3418285b90b6e14da490c921135625cc03589c092432484540805f13bd248603a805d13dd2456557860706ca0bfa487c365155d2436344856e91bf1e0439a48cf85ce0b8454548cb80ba278a257c4af119513fe2c48b8c897b16e42db853089732cdc27f81d5155d12be25c88cf097a12bc46f48cf8972238425b8920897312e425f84b311b9232e46588cf121a12d448a48cf896212ec48748cb919a233c25688ca882313cc19586ca87fb04241ba841087ef0eec19486f885ff0fdc17f83fc8d331a645344ac786422b1c0234bab81f6274259ac3bd16692cc614a8162933b1a3c02342ab86220aaa0f0c1e101290b1e01882c68d3301c44ce45eb8466035a2dfc5850b7d15ae29384938316124a1bcc0a5041202d434b869915be1aec1bc856b03b9061600c8b31030a08022f4c5e90bd60c3a136c26d0c3106e624e8760822b06e408a805497530a84191830e8cbf179c32f860e974f16242e24b75806e2dd25d2c58d041e2c5a56ec65d04fe14a456e4ba38a4a18ba5d0c261050d2e7e04680b48b87193410885c315f60a1a5a2c3bb16892e3e14f8b8e973b109c1a244c189821a0c37b4b9b850218c25ccc42f0a8a0d125cbc6cb0e96143235bc6b70d7d2e5607d83c907e92b6e05f80b9040103de07b811115b52e4e19d811700a12e3e56284f3171d2e4637a870896570ef437c470380fe1c0a582c11716551cb627e872c8d9b2c1436646b58d6a05ca08dc11b00a1108e21186cc855f00b423382ae971f1bd437d4b8786d62e1a5c6c20b0b812e2e37e8722954f0bbc5534b8985460bbc19943178be609ec315402b80560c5a5c3c2eb056d2e1634a8046959b13cc5664b8386621b2a5adc1b116b50da60d5805285730adc15c846d06d12e061e080ca96ff11041f94b7d806600d41004ac5865e2b125bdc34706f20d6c388871882d305a422a4aa7866a2a9a5bcc0950b52025a5bbc36701312d0e1a682a916860262396c1b50351027e37c872c8133027c005809896e702fc0b14b33805e2cca18bc31716e52dd619b8052967b0cf459e4b7386a60aaa5b8c5d1088e19f25b7c67d0cf62db62f3863096c309ec2f9863096ab0144019820096570cec210470387821c0c35480ca86d30d7c1b4857e8ed7157c3b5861f16552d2e05e8b39888e2d5259ac07f01ca032a392c31d0bfa154c28842cd891a0b32239c33d0e4908b62d2847282cb059411681a8800f001c3814b2f85de0b42595c30d0a612c7622383b48f0f1c043a046d98db21e1a58ac0ef0046011a040c0f701012c3e2cc84c708a211ca585c6e30add2c16398851e95ef0ef403f80cc958b12041644ab98a3e1dce39886f686e30bb41b840bb87821dca05bc0b701760802554c337006e015a040c081012d2a9e24682d0954700dc36d4783866e00dc0284779845a1dde19e8aa68e9f010c3a740ab8b7602aa3b9c02316391dc62c48af68c430cf4310476b86722cd23b1c5b3161d1d262d88b2a8d3b038c34e433386661d223b0c5b11571121e2d88486891316c424444838b62120a242c5b109090aae14e82aa855f0a7415742ad853a0ab21bcc5b306f1)) (q (ReplayFast.packedGroup 6 0x14ec3a743b18c0a2f221abc35701d2037c4fb4357945a038c500418984a2026a0c2c1850312080219cc69f0169059e0b381a886372bec14643198e3a2ed2010c1d10041016602c8922855f10ac1a242ad8d762c4a0f0c5fd03c10a7608083f0847b110c19c41e18a7a14320bec1630c160bfc1d1867c81ab0d94583402d821e057a013c0e306322672002c41102fa0d5c1d88a81000a0c6c0138043053a035450580bd005a2a9c5c48a8314fa13cc52c81e10d1e1ac4373804715a20abc01e80db16850786562831914f61d6c51a402d806e2d7c5db8783021e2cf40168a3481ab10440be833706ae0ec454080050636009c021829d03c203540238b150a1503565c48a7d154e2a0c1988a8109e61a3c56283190d9629ec51a83b9021e03ec55481a701a9078619b8a7f16be118418d8027055a1bbc28f8b8482fb10441ab83b11502001418d802700862964233823d1416301c56886ef0d2a011c06d81e1150605f4279850f0bee0f541f88a7a83c3036c05e894f129a0cf459e8115036e003c00481e116a908f6603831b004e2b4458c86ef14f61a542218047163229ec06d851f01c60bec1828a3507f2043c06a823d02bd147e58c850b81c629ec4e88a3488230d5c1d8800500da28fa148c29116dd10062e884470cf50fc6221836705fd0f9607785fd158d0f8e1968aa4876301bc00243698b3e11e2192c32b06490d5e038800486a311f428f433982060bfa067c5e70c622e6c13f8aa88043085c1004005800a00845a8860713820ce44d189c3019e262408787831809033e2a0890f180a00dc19b8b89137a0da40674339804200144878aa718090c661988aa482fb0c6414e8a59150629dc5688c110dcd00b618c829d14fa2964541833102f9001601089a3138200144e184f30a8200b44cd40cf866200dc279829d008a0f0455286cd0dce11f455d8b2f137d00160da802116a2181c4e089a3167a004419c89bd067a0154084810f13120f044cd8ad10326142c37380050d42033a19cc02b16a10c96279851e862319e41f142f58e520bd2155c1090ef105f602283c109e6216207bc4471681032e2dd85b7083d00ae0da8bf880430b9403d89ab16a200844d2802b064a0cac1938329135a26844d380370a5900ae4968931062200ac29c854d0aa214fc4d489af135a111c2e8833d0196269c21383bb022a06dc56d8b5503ea0a5c2e9816102c619ec2fb810901b618441f18b8b081d032e2e88447022e187c19c841f0cf6123c60e402b862200ac5ce8bcb0e0d00ae49689310622269c19d8117087a032c4d6802b0ed626bc5c9803317f200d41488161017e2d6a015c29d0e0e1c1437484110056261407b89788197269c21e8117067624b4498831100662edc08a81b716aa268456d83b102c20d14148842f135d00864d5892d1262110c06580210a7215342a8853f135226bc4d6833d022a06dc5aa8adb03ea0a5c2e981630b920fc430083e516922d1a065c327065226845f789a6804326ac188829d183e269c01089ad09e6032c4d08037066e2dd44e881ab130a01141e08aa50d9a1b9c23e8abb165e26a2065c9ab004226b42798c1f134e110c188829d01960d140be86e70de22a94163898508061014200810f01f60f245fe86cb16c21f520becc1f134e0c4422184f301960d1421589af05560d3446e40cb86220a7438387050dd22a941558985069a03ec3ab89d08043008451889a080430cf428989ab183e269c2218021125e24b4495893106220a7401889d1022a06dc4c28adb16aa01141e081f507620d1421589af0522274c0b0816312f2042406d807f01961a9435386eb0dea1a0417c82ab055a2fcc0be835106ae1e1a1d8c7070e0a1ba437882ab15760b1c1a689a906ea175c1d84c1f965a0dd41c089a1058e1bcc5e5c6e915a2265a42ccbcb15a1214642c8851088e1592296c381022e10f420f82d30a5a015a234c72b08d130761c18290965f0cdc5974c1b802230660d48239047e058a60bc4d905e52e761948b9c9757043c5d546798bee19e256cc181033d143e18c82ad15b2143a60ac4f315893046279832f0d951be6279832f0df12d466088b50982709dc3174411808a1042286c4f30a19304603d80791319303e38087410e911c0e19e85b70b7206d427e853688230ef4208417382e60d1235ac0450e05142e23386b4805b00b4233850a981b02a41004c0b8a9a14fc5434c09883219e25ffc33717fd2d4e19d811916a52d7e1738a7e819f2d7c0674b9789e615045cb4c0785b629da602c2db136d05ce208870480071acc00181729807174433c4c0188821a725a8c99300ee268a552c04516a128c60da8b7493e70b9417382db1549243e17389be8c1b1a741fa860d155d1a761fc890f05fd046e34e811b01d203bc518411b8d3a27cc4fd40338066046a5ffc5b90b7600dc1694bfd821e035258cc02b16322c522a1c32b0a860d125fdc32f058d2d461e086ca83af075c0e980d693a303ec0878b5113a12fe619d811700a92d560898b5497cb16ec05782008a430cc429046b5805a1ad215cc2f105712e662ca8be4819b038c0664411862a10423b5c32b17310ce619c876a975f16145d74169888a05a23b8c1cd0ee12f8e24d8be297a309a45e843cf89420f3a303c31b0c0d237622288dc855f0c641574ba784162e9a08ac33d0229) (ReplayFast.packedGroup 6 0x15cc2cc84b115b22342258c91111da05b434c84b10942245c2b58912845308a41d48ae91216194c48c4a4584ba2b820b9c32b02e52906052892c947b171424c85688ef72b8c478455d8c6619cc336890b1232163c1258239117e23c41ed8be90ef61af45ec8a2b011222c41d18904851708441458afb02e9108628b8be30842157217fc36305fd03ce5eb80f30d561b5a4fdc5b303da1c7c1be498b93f6038c4c540f581e6038c07a410b818a042a51ccb7d00ad263e1048bd8930f023c045878c81bb2c44071898f01ba261a516c5b1145928be0448bd8945b05fc4ca494981462d323eacba715f202d20c3c531031614d200cc187092a0a9c00c4735953a1f54531406980d21cd21dac3af16520ed2493c1811291240e1e385e907f51a7630989268c1b02f41b58902847b0d8c11e448b888a2f4a240c6130662104624084110a59038e03880e300de28d21aec69d0c1a0d741d8445596ce2cda186c323078a0f1c5b382b506de0c141868aaf0916115400882d086c32abc1b08b4f175128ae04781dc8313062404b4a0184e606a2000c1d90001048e105812293db0b6c41c49eb874a20e2357c17f0a361d82085c2671646042c2efc6af0dad11362c585df089a15ba17ac31d0bfa0bd442c49dd8bc608c24eac21f13a706040ce48b592e622d403c89a287c30c4c1f08344938f28ac03d8a2e93672bcc58b4953844617624a6c587068e1c024a4c27d181924f62c781da925b077c5798b9e8eff167410e81e48267028c0998b9e8adb16340ee86c10d121c4c3bf835b0ada17fa0ebc1d712a5240e1788b388d53147435489028e6705440284439867610e408b8b3a8c63128439941d780f625220e9c51303a6253403281d683a701ec03181d3127915ee2bd892d00e225322bdc57b00ea18c22bdc06f1269106620c8281015e18b42bd8386932b09ac0518aec93072fc42e2497b854a0a8417e83f906e525de2fa8b4892eb136c14c81fb033d248e13982988cc7084c25f85c481bf292c06f89b88ba709dc316405980b2248a08dc2770cc60a62074c0e9131e174c4bd40e1823603844c5897f01ba26524aac64f155925464dd82e5136500d619d80349267261c4d980e512f5236e002896c919f233c4a840e181c2260c4bb40e181d603844ba48d781ca261245cc6750ad103b61a5876481d303b450880e9148903b607680ef13fd22d60368972869301bc1a448b392aa01d4499474380e226921a4c07114f502b61a480ad07b60f5c459434991ae236c1ec88b8815b1d0c45a4085815a02141a483ac935f26a40cb8996933b25fc4c9ca1d00ea283201ac03500a1186e0ac8675053108c6133823084df101c137861a8f671ecc00c498d8f5a00624b9c96300de01c451f4963931a01ec4c940698f022f42033c00500d2258c033806b149d258e4f6807d13a901a652089dd00d229fa469c06300f627aa3a1c8d307be236a242c7430909248e491806500c2264a4a8c9f3151e0b7c54a493b854211c2010c2730b72062c010493988ae24ec49c49478616005c0d4493b896a12b43f649398fde2294258889692530f7c1ed8868919724a44b98075119524a64cf8a6d00be2762487c8ff14ea14fc53648ff8aaa150454c48fd863a0c844d9434b8da20d2a0b9c31502e523e61ba8b1c90b317f45a241758b0a12b42e04171830206ea000c175000205c23eac46708c62a6a3adc75b148d1e1e10a8bdc8ef315c42bc84788ed702a420b81208eb71d6c51e846514911d6e230846314751d662698af08e9f12dc399c16d0d3110360fd81f103390f5659a83d508190c063998a8485730c0415c473380e226ba210c7430eb10a360c08420851309fc5b641e7851a079c144472f8cc21b2a091c589024613fa394c6410c8a2382229c51d11f2114c47e41998326066434c4297888e0a5a28ec6110a391a8610786a087c70a7c1f1471d8aaa302a383c3131739077e2ca81de869709a41a546f7806e2cba34ac69512c5148e19885228deb17bc18746ef8c3a14c2040c02f017a0dac04046eb867a06dc08a8b54852f0a5c5b943258a7e0c92374c4f306622fd2373c29f182113ee3518b34857313ec15c442389e6108c56646d981de2b4c58a45598ab229ca366c05d13951b2e294827f0c551ade0d382588d63279402e89b28d53114c47c867988a619e228ec6a911f2114c28e46a98c7a191431b88fe8cf3194449444538cae1904229451d8c7a18d447d44538c9a249a210c27d17c90fc6397851c8203274c080867904920fc208cc1190841061e0c3845309291a960518b4d17651a860988ba083bf082404681de8d3f16c42258c0e8bcb0e2c1d082ce8697179411740ad869602b4042461f8c3e254a34ac071127119ee01b833705a119e608080bd16ed18c603d892c83af25440e9893a83ab03ec0eb41d383aa074c396461f80f601e44a34607879a2d4a302c58f17d1075e1e481d681bf037c51c45d381d626ca2e4c6b703b5155e017836b05e20aea208c4110ded0fde18983f70e0e2e7218dc2110636171a296c0310db1130626082c88a3f00c41978b8e83c30c740f0450f890214ec170819708c613045e143d58d521cca014c46307a90096012897b00522662012c0250046281a019c33b0065143619583311379142e1958329138d0abe2ab82ae88231cc428e43d589e6))) (q (q (ReplayFast.packedGroup 6 0x24e60068015012a0e7c04e4933854e0a8c49e45598ab2152c2a88a948ab31564550474f8fe2217c44c874f103d173e49c85ce91a30a9c15181f3043e125446843dd87ba24ca563cac715a2224431a888e95a318fc32588ae958f22ac456863911191cce00983030e652b162d083728a4f0a9c151852712392aee41f82c3072220f255bca6b05be29b2556c839155a13743a34ab1955a1d1c26e885a955b136426b886295571d7442f4aa5953a22bc323888e953b194c31d88909533194c32c88aa950b289c4558659111d294e161883c949f22b431d88aa949715b4513864d0c7629a44564a498ada212442386350c96212c534883e92971fd40e58802916722cc4a54955948e25543f84a478fda087c4224a278c9a194c44649f58f3619343c749df919e20e24aac6490fdd24f62928490924f0a9c151884315e21f7a48cc2a70546224c57887e8922f0bcc42f466d8fe218ec3f944ad913e12b4449431986160a9c18182a30631176633685d91149244e2db85e71691244615082a305e5242e423849d1081241e102893c8957023450344a9895212ac42e490580e2267a47ac85d10be18d443248f184521fd2476c8c50fe123a62cc847691af0bcc3f048d1914a22742ecc4a90fd907be0f785770bb122fe45f88a0918b1f7c32687ee917f227c326884291630b0c547486390722174326885e90c30c2417e83a307520fca3a3c747114e229432688448cab1954446888f0c92222a3bec7bf0f7619243de46558efa229c32a88aa8efb193c32588a48eeb1dd4322865711591dee3bd86450ca222ba3bdc8a90c76229a3bac84b0c7a211a3aec03f0f391d1e3a388490c92211a3a3c6570ca222aa369c6d30c9219443de8157108d1b4e3df88ab02ae195c42446a1843e248a202c309080919b625184a50fdd18160c184968b9f22543f484bb112d15b6180856b80de01ec4e2455d96b628e2258cae117b6263a22dc1f5163d03964c4897d01ca26ea226c5510a8a2a22202c01501a608fc06c42af86520aba1f7ca27085628821eec0e313ea28421d7c06f14f50de6336895286b716d41d6431983f612543aa42bf844a249a156c0e311ae269214ec08d131d092610f8b24848f28ac09782ac8453201c326880482330f3419d8118826f161c2e2413381460984576409f844604cc114809f124623a204fc13711620a7404f822912a604cc09b88b10446064456b84d3122e0a6448889130472091413a85b102fe2f8c47888ed118a1d1c1048948845308a409b88b1041215720a4c2090112163c3ae41338266091c4768149025204dc458824912160f6c18c424984120e741c88905120e16540608af31455091e0a482491232091c45f83db07be242c1ce8904829304dc458809f052a052448b8b27053b00e44684149852a04dc458829d02ae052448588c506860afc12388ed011a24141c58907083e10145558ab107de193c48c42bf853a055c4858343057e03fc50e42bf82060a7604f829512a60a741a1890b073a24141c88907117e04dc458808b057e0c661268918853b22fc04f829512a604dc458829d12160e741c88443120a241c0458a1d01320afc1248918857f04dc458858d175a1c3c39f803911a2137c269891112262f8c4ea88e8853b22fc14a813711620a7412689190c9e287c0448228853b0a541268919053a255209bc137029a23140a988bf0752242c1cc83a3120e24141228bb511da1c643888b98826f04dc114c24511d904de11488d1040e04dc1d4890b07460e6448289070b2a0774360871317322eb445f83d7049e2462114c229013e064448b83a91216088c4a983a315ae134c1cc89051222244c483829904e609d447488c506322f8a114c1370cda24642c786330752242c1cc83a3120e24141a383d706b61c4c3be8605047223c209bc3a3026d06463388b26826f24140478133849622fa060c0a5173d027e2cd89050b2e172c060809f026623d204fc59d11da030445882090b36241404685cb0b9a07342cc89110b2e24640c88ba50d721b043448adf0e26027c1c8890b07ae194c2b640c18b9617342ce88ed0b3624141d483991216241c06088c5176a1c8437182bf11ea08141308229026e0a1a15fc59b120a167447680c1118a165c48c85cb0b9a0ea448583d70732241c2c0856b13be023c45f8bb50e321b4c25882bf11d103062e585cf018223d413a814d053103062cd890501820e6448383470b66165c48c85cb0b9a0ea448583d70b3a23b40e68599122216041028229127a28ac45f823f028e23c42f181450eea116c52940c181520e64483859712320ea448583d70b9e167447685810d821c4c5cc8bad117e021c0a380c0857f08ec3bd41338b9a12c4474859d11da07342cc891112321634458808d0412077435c86c10d122b7c34387130266027c1c8890b07ae15b43278569122d027e458858d069a21844318907075e16cc1a380a50ebe0dec5d68425089a0cb41dd840f07ba027a099cadf0b3a23b410485cd039a15cc51681331226242c1c889070b661d8c4ca82bf02ee12520c8caf511da08240e6856b021209840988a47120a166c1ce838b1642242c483841f11a216cc20283791232194c3508ab70dc20644363437986f2022412b88be948f2bd447682090b2a26cc5cf456b8146029c4588399120d12c657a822312a6) (ReplayFast.packedGroup 6 0x194c0b580c9178e14140308a9d07e620540128499094212dc49983a110ad01862b682a1178e05bc28280c70c76001c1a583a501fa203c432816d004a12ac4eb8499020601843ad40fd8ada0a845e3816f0a0a031c31d8007069612dc012818f104100962c582a105360a8c0b68a5f120e041407e86bf140e28cc01289990e56011403f804708d61a3c227867e81931944150881b02da040c064416b82de162c063856d0ca6194400383d1069605ac40d888b07220fa443e886f068e0d6438a8689174a0ea43cc416b82de162c063856d0ca6001c1e8834b05422f1c2fc816b0fb61f9c0e683e907221f8c3f285b3068e0d6438787150d161a2422f890682df031c003834b01ba15b415382a1001a005415182c502de134c3d08899102e1fa43288653112a221426783e9074a0e4444983a910d6215443c879701361e9a269c2a10e8e23b426988990c9a225a269c4db08e90b1615382a107da2c4c1b488850cb2225a0b7c0c70ada05bc44c864d0ca6225c44283a5007a21520b7c0c7000e0d2c06e856d06120bf415382a108f21e842d2874707e605bc527818f8956040c02c416f8ada031c3d0818f0696193411440c781ba15b415382a1018e11e423a87a10b3e2ab43a384db007a1f7a063c0dd1082031c36c884882cf18fc42540c7818e001c1a580dd0ada05bc42386350c96212c41f82c502ce1f7a162c34b0616005c11f82c1835212ac0c4c27f0a5205c20b7c0dd018e001c1a581670fbe05ae272856882cf0a8408186b1019328ec4cc807314ad031e1a580dd0ada0a84151884504ae21243a385031522299c06480dd0ada211415080c70ab1001e1a5816701ba001c12b8848800f03742b682a1000e11d442087350bfa2f1a003c2a10ada283c40c80dd000e1e8442080c701931ac43ef40c789ca134c2748845108620e43278aba800f0a842b68a0f103217dc06e8789054e0a6c15188470e8e18d45e3884b0bfa062426784e709b6210c41c884105860b0416285010a0a20f420c8251047e10143e2880d104628dc0b7816b018e0324003418981ba15b4423864b107e18d442585f70e8e23143588841155a13140c488428d6305b4128880c83130b5406e82a1054a0a8c23e82c309da20f43bc8b0c82cf0d2c0c48251047e059c150856d14de15b415085f701ba1d1c5e385fd0c9a293c51384ab0d61059e150856d141e20643298651054e0a8c3d081671116225440d839110fa05b43f683a513ca216c57889ca941f299c2fe8a6293cb0e94269885b13970b0c44e481985420a8c54885fd1519059e3d0856d0ca60a841518bc70bfa2a34531816713961cd426584e3103205b43f387eb0fc20b0c1c887e49033205440c880f05860e4440949cb85460a8454688850fd2272c26584e311262154161839110f1272e15081971535059e185822709ca067c56c816683131b640c489cb0695273e53487d2939715b44558641115e2a6444780dd0e8e004c1818229083a09fc294818114d225be02881ba883b0c2c00b823f035108a62b688ab0c8222bc54c888f01ba1d1c20e879d02aa12ac57c822911fa1f4c14088b18152105c09244ab80260c0c02880530a5229a220ec0390fe106261a586d904a215b4150800d002a0a8c40f841d09562c8459384d309d2229c450885f0cb6223c1d4839d07221e740c4887311021e9e04682c3141d12ae3d088990542003400a859b10e61e9c3ce84ab0312023450a84630b9a284a3d3c2a705420a8c2e683ab07322bc442f88811142127c458441d903e1e8444c82a10fe205b453187a70ada0c2415083030752223c1cc84290862299451d814708391e9e25583a1155512ae3ce82a1001a0054439818909551e8615382a10f411e9644783a915551e862cc84788db3095c1a5c0dd0ada1eac58386d90f7a0d2c32986470f7e1f042cb85e70c1d0d2e1a587a70db21ef43d8865f87520054006839d012e1dfa1a5c7b10db21ef458380dd0f560a8400682a5002a076410287a10f1602543d287bf0b2e0dcc307865f0f5e17b43e08595162e1ea41a586b88f4b076436c87bd160e03743d5856d054e0a8415285f70c761f0412c8bc715ca17f42cd8a11011a1eba3d0c6d907521ef236ccb0701ba1eac2b68309054200340098303002a193432c86410cae1efc3d887c10f76197c56e8ac3178e16842d180570f4a034c3d0809d0db123f609a804b12491b6615088fd009625bc4e789e513960ef436c4b0781ba1eac2b682a7054a2c1c58a87bd0c821f0458cc5b716212c5606e87ab160e2c4e15382a50b6a2c462bd83b08c3f187c1d84b078ada0c2417e83f90f7e0fec326839d0f792ba645288a90c6a229a550c0a30fab02343ea40dd81ba2ba42b68309002a2c1c122824b0472093406b8a01154125ee184859b12f52a861508aa106120bf415083f907ba1efc32787b0927f24fc1d84b0781ba2ba41848015048a092c11c824d01ae28043dd830905fa0a841ee8aa107f128062b6800d002a025404e81590746195206ecae90ada0c24150800d002a092c1228239049a035c5008299044608843be809501b92806185801714012bee062812b138d2be6294856495e708e44a34ae984720c2c00b81a9054215940da88ca95c714a40d44ad38f7e1ef432587b095a3105c5774aa18e66232a54ac2a1127224f61ee844301b9)) (q (ReplayFast.packedGroup 6 0x49c2b680e902ce02843bd8b030cda2bd427188af0c8e1e92093c56d01d2059c0938a9c82cf03a406e856d1096212431c8127107d03a6050800701b603742b6830905fa0a9c15082a5002a0a8c0b380e91092063c2ce8af515ca035c4118127107e0fe432783db103228dc42280c509c6132c3e2883910861064529418f8142001c06d800d002a063c114cbdf0139063e06e816701d2203442480a1000e036c15382a1054a044412c8ae50b3620ec1ef818e82cf02842cb845e81d3028400380db06120bf4006801502ce08a41d183fb013a03a2114c00701b602840b3800d002a0254074811186120bf41fc839d07f503a600382a1022203a20b3c0a1000e036c2b6830905fa0a9c150800d054a00542ce8af515ca035c09383f902de2c0c26584e304520f7404b838b02ce0a6e3ce885f04f700fc3f84229800e036c18482fd07f202842b682a105460e8c1cc8167110221cc42f888f11420b0c1ec8a8c82df05bc453865b111d05be32886531115059e329881910ee214c1618886824f028400380db0cbd028600380db01ba15b418482a1002a09ec16080d702ce0d9c0b78833039e09741148747150a22ac5e389330bfa22fc2d8846b010e12ac09d80f3018a1f441408a69082e12e4093852913ea0284478820f02fe070423d422986ce001c160816f1066059c00a80db0612035c2b682a104522b0c3e880c5128a244c28085a3053505be1b3816702de0b141ac81d106ef168c489416f86ce15b43268167002a001c06d83090582035c13d80dd0e8e2a1449988bf06ee127444c816f15290dde1b3827b0ada03743a38a8502ce0a844da84ab13cd0d9e0b38015000e036c18482c101ae09ec06e856d054e0a841518847104616b40e783670e8e21245e389330b0617e42fe864b117e20fc2d587c514920a0420c84170a2614a441e862d11e215c40bf84711082242c2258761151e2a7c3a083770e010d9e06e884702ce09ec2bd89130b3e168c420844f096a127449342c5800e036c006801504a60d9a0b3c015000e036c18482c101ae03742b682a10762211c4258635109217ac162816707b90b1606e83b10bd62034423856d109618d442480c9000e036c006801507ce027416245eb8ada03741d88847109618d41298848876315b413d84a10bd619042bd85ed054e0a8415283b1166216e44ab889b093a228a2f6c25302ce0d622f5c56d094203740648007058215ec28082530537036c15082a50536168449c83728a03001c06d82a705420034152801504a60f9c1d8881d013a21c40478940819303245b142c1848209ec06e856d0ad21d1a13dc0dd0ada0a8400982c10a02211c42486350c96212c41f85eb04f617cc568862b1582232a2f5c00701b60374280856d05822124423864b107e18d442584b705421d1c5e385fd0bf20c2c00b85ab0f8a2b8c52445ab9046036c18482fd054203141188a370dae0fec35580f5025615661cf878e8a03001c06d856d05822a1425084b7152a001c06d856d05822a1425084b701ba1d1c57c84a1150a11ac4a381e3854e0a940f18ae4896f0c2400a80d715a2034a250ca4f0c9a190445742c189320b04129844e88d70a8449e444f800e036c0068015089e0d9e04e836702cd117e2db85e70af62d220b3c00701b6003400a809d0b4203742b6860f1272179c0648167107d113e00380dd05420a941ac880d041616241628ba70ece1aec5158ac510750b162b680dd000e15ec227884b0c7e20fc1f3883b011e0b12227c5b700c10d662b682a705420a9432083590b420dcc1f380c90b6e179c2bd80d486b30d642274111800e036c184801507da035c0888aee889f001c15083dd000e036c18480150bd50fb615083dc86b3001c15382a5058a2c641a5c875011e2082162c2a705420a9416242c1800e036c06e856d054e0a8400682a5002a211c11482c107ce21c4129881d013a023c162c941127d0b062b6800701ba211c11480db05420a9416085a106e6094c49c42c1800e0b042f682530537036c0068015013a0a6a160c00701b6003400a860f0b460274120829b8542036c184801501ae0f72114c0db06120bf4150800d002a032444685b70bce15ec5a485a10b460fd404e8871103a0f640c7c08f142105be15382a1160103f615382a10b32135c23840c781fa196c3228890804b00fc3f64007800e09441a54007818e001c1a580dd0ada0a9c152816f08ae00940c78747150a0fa42d58229115620745278ae509560a8408181db118a05b451d899900b6275a0edc30b002e076a114c02502de115c0c7834b000e15b40638a8507d216ac06e874706160a9c00b82a50c9a19044578ae5058208a20edc1890351071e32d86591149063e2b680c7004a0d2c00383ed019216dc15382a5162105ae13d81a88193032444886411119032632c864711590096064802481fb22a4323888a819316d4003834b054e0a8415281030c3d018615382a5076100960b78457018e009440f82050b26018442f80c90fe21d3c0b684b701fa132c450844b08d61cf4082c68903b503f615087f102da229c0e38a568193164c0638205000e0f441a580c907d221cc1c88881068e0d6438a868910c22c5c3ce40c98ada0c2417e888f07e6196c2cd8b27114d0186003830905fa0e841d283f2804b05bc0638007069615b418482fd0542) (q (ReplayFast.packedGroup 6 0x5bc271885306960e8c01f8794825f1f9c57a8933102a18c4443411f84be15b43298007054e0a8c56b8b0309ca2c842678885102a166c44381cd040a21a42d8817f0552214c1d5812f0f2902d604880b5023d04be5d280a31595049601f8796823f015c2b68651054e0a943bd88030f9e0e741c8825f10de21f42d9811f112a2b5c2cc87ed07522b941068179037a1e644188131039e04cc36e411f8ada194400382a901bf0e9442d40b58122015c0038017001a004c00a83a5083a1eb407e87b305520e743d740a18f960aa43e340578ada19343de8057047e20ca02bc0a10ada0a0c32685e3016a27d402b820504a2207202bc56d023e2a140e782830942037c3e8826100260c0c02b827f17aa104c43f80a7045e1b54363817712dd015e54281550fa20a0c009830300ad047e54281550fa21284141874700260c0c294805791e2015c47e40b58bc6073c141856d0c9a2a1425080df01421f441308747041e04c405180b50d8e043602485250a5222fc0bf88f0809305dc2b682a70546125c45f817f11e209fc5ea83ff0376012408685df045d037e2b68747054e0a8c2d885b3117e21fc2928497082607ec31740b58ada193405087d104c21b5457040a18ada128454282830e8e193415182810296292c568841708322e8c294883310fe22fc3a988f111ce073c0bf80a10f36083c05286c70daa2f5c06180a98956047a050c56d05061d1c54284a1082e0a0405484ab024902462b686530c9a0a0c006801501b6028404380df031e1d1c54284a1012202543cd809703c6083c09c8833039e097405a87d10502292c1c48417174614a443f88bf0ea623c4052817f15d502d605189dd0daa1a6c05a409181b615b432980df031e2a1425084b705061d1c043864d02221f44097821b04c202441c6881d02ce21fc0e6820517b220cc2d980a70d721aec2f98aef15da1ab436f86cb07fe043414281ad11e1086e097808701b6003400a809d10e2078c1ef883304ba0314079418f831e0e8c1d483ab0696214a0c7c08701b615b4153800d054a00545bc8097073a0e841c58aa502de1e541da887715ca132c10781390fce16cc052882b110e05ec05a81cf04ba2b2206fc0db001a005406f818f15ea2f7a0c7c0df010e15b43268283054e0a943a38a85094224cc45f85b106da0e7c1c48ae50f3621fc419820f027202940e7825d016a1a5c3688aed13ba05fc3e888f10a52292a0b3c08701b6003400a881d012a08145ec86b90da227743e881118502053c3b540f185022faa06fc0db0ada1934141830905fa003400a83fb013a025c57a8747150a128443884b712660f7c45f82a3074e0e4c05e886310fe0b0c06f40a181e2028408880db0ada2a1425084b70c9a0a0c00382a3031e059c221839f07360d5c3cd886302720b5c501418f831e0e2440e839f10fe1e6c09c80a50291044606d856d0c9a0c2417e83fb10e20f7c504856d0c9a28942b684a105061d1c00382a108ce283444b84d3037a1de436588f0814303c406d856d0ca20444050877f043608d41a984dd09c613a444a886f10361fb40b683df14110d4e24c877f01b60444050856d0ca2001c1a984cb09ca135c4bf85fd0bf60f7c408886d0fc621ac1028bd9089605b423486be86a70a8c437885b07be0b6c50c434b800e15b40b7886909ae0aa444242e3800e2b5c27282c5912a0aa44374235843603c43bf80db0142001c1518235074a0b144c082d905c6285a11ac77f01b60444050856d0ca60a0c4948a230696096210dc0f10efe036c08880a10ada194c14180070546086c11a8a191446096416c82c5074a0d2e003856d054e0a945528ae50b322214172c46114490b162b6865310a6203c42683a9040a2f641c887910d82213c09c8687018108d606d8007054624a41ef80e710ea0e9425b884d13ee0b644fe421b81e2036c050856d0ca20a8c10d892907be039c43788750996138c25b839110da21344fb82c310cd086e06d8111132503c606d856d0ca6001c18582fd06060a8c07881d1043616d408880a10b3a2bd45a4823501c60b140b7892909c626e416d8852858b0bf406d830b060616d40e8859d169208d4071800707520e9407282c501160b9442642c585421e4c3c8835312a1086e06d856d0c9a0a0c0038a85094212dc0718167031e21c404589f50436169c44b82a9074e218a10dc21b03c9063e15082a50b520dca0b3c0db0ada2a14141830905fa0a8415183fb08860e7c1cd879b10c604e44c840f181b615b432980f1014203a41d48127902a023c43440f18c9a0a0c542881d0112023c4fa839f10e103a64c3881101121e4a06ec86f011e206a050c39d12f5001e2b682a101ba001c06d80a101d2049c0b3818f02220b045e380f1115e17f4508839d069503c6050856d01d2063c162877b01fa0a8400380db02ce04440938309002a18ec131881f113208141ac879d027202244ff8be70d821aec35586df07da0a1406180d3021e1b340784359814215b4074818f01ba0ea416042c5800e036c050818f02ce044409380dd0ada0a84424880d178e17f45088089011e1e3c1d1883a85832a9442588490c7220fa0c7c0a10b6a0a9c1528b11031d031e063884b0c8621120c7c0a10b2e059c00380db06160bf415083030c1e08d41ee4167824e028400380db001a0054114412784a6) (ReplayFast.packedGroup 6 0x942b68611158e0e6c08287f0824b16bc1cf83890b8a1e744408765014a0b0c39f8aed0c2a122208fc025103e15b430880b515d22b1c092811f02861fc40c784d90209063e3f888ab0416162424c85c50ece1aec44c84ed02da0e9c0ef879c828715b40128611016a2ba400384db09ce226415488f4823f049402b88490ada009430880b515d22b1c08f8143031d047e09288a1054211d408f418f80ae21240c6c21f033d050e18583030286060429b8566828707cc00b8013031a248c09cc73312d9049601288ab0ada184405a8ae9000e0a9c15082a3099e04943f884c5007a245a092c2a70546133c3f8881f11320aa425a816d10be133434c4105807a23d205ac63d0c6e22aa012c56d016a04141ce8125004a001c1d283a910be1e74154889915ae09ea012c56d0c6e02d4082839d000e0e941d4885b0f320b1456b8024824b21cc31b886e820b041431b8639111504164538643111d02d6308856d06120bf40068303002a041405a83ab074a138c1d0879d072a223c57a887307e6220420d881f0136100c052808d04121d7c510872108620ce205ac0fd020a2264003885f055202d443984e507460a6a082c0fd0af60494308856d0c72041444281bd075203f440b83a510aa0e7400680150f2e026c09c84e5007e1fa209cc39d10d61e5c0468855000e0a8c1c88879007e246416182e7143504162ee856d0c7216bc003830905fa0a8400680150b1604141d583a509c60e843ca839515ea21a41f98877102a026c1a3808d0286288c2fe8a28820b15b431c8125020a05bc09c88690746166c3ca8191007e1f9a09cc57b024a18440de83a9073a204409c816d0fc613940d04139873a0a9c15181390fc61394267886d093e1a620b7c853073a2132082c5dd0ada18e42bd81250c2216bc00382a910a605bc26584e510ae1f840de880f020a0e44427410582da081c00382a90b1617741a38105031d06f62da830b061216740d6cb49046e17d20c7c44b0b5e15bc0e681cf101e08dc412416f800e0aa41a6858b0542003400a83a915ea0e443c8880f0136213c0e6808d068e050c0b787150ade2eb422e8a2882df1a2414e4143839a119422c890d03bd04963088057000e15b442482c10c6e0e74422883b014303f41d2884101270aa441c4057800e15b414180570c2218ec16084a10ef60e941ce80fd10be21cc154889880af0a0c2b68057115e024c3a388ab014222640928499093a24cc45f412580ae22bc2b68093050622ac10880a1113216140a181250e7e1d942e2414380ae22bc2b68093150a0a0c4558211014222640a18863071e22042c285ad14d20c5c3e9883504c2073c05386c50ada1d1c09788ed09ce159a0a1c8ab000e15b425982a910e62ebc3b2876f0e7e2b7c0928a690fa60c5c41a8143071222020a1c5ad014e2d3409bc56d054e0a8c0bb8497117e05fc16188f106fa0ffc5ea41258e8e144c294852511e222fc0bf8760814315b4141809300ae22bc54288ab0422028409288ed007a218a099c4c5126504be3a3817b02f222fc29388f0824b15b43a382a70546136c26788bf024a05fc47885290ac10496455856d10c61d1c15382a3099e22fc0978133024a21ca099c4a70b0e17143b2873f15be0e4c44082c309121d8c28989ce825f22ac2b688630e8e0a9c15184cf117e129c2d6879d024a21cc09b876f07660a8c209841915de1f4c4a48834824b136c15382a112e10286049856d05061d1c15082a3182d024e02b856d01262b5c07e87f102de0ea41d28aaa8127015c003856d1132024c050816e8127015c44c80070126223c050c3a510be0aa41ce88728127015c44c80070142139427187f110be0aa404988728143015c45780a1114216c457a881f039a081405a885f074221cc08f8b27072a0eac2b888810f3a1cbc0528143100e2e7c12f817f1591047e40f88990c621fc205acaf51132001c16a82a910e6166c593874e8143132c499409387461d72048c59b0125015e2b686530122015c05a80a1154a05bc3658571164e04ba049c21d01260792050c0b50122015c003839d023e04941d2852702620e4413f85290d9629a431785710bb617cc1ff83a9164e04cc0508261035a1f8c436879310ce063c41341ad85521fa4449879710f220b40c7c20d02f6029416181cf13f504ce3f0884d10aa1e44427882510ae08340bd858d014a16cc1a381cf04ba2b3a092c11f0ada194400380df858a037a08fc56d0ca20a0c15382a505462b5c2cc8ad5075203f43bd886f0fda1e6444e839115ca163410685b102f621f44188347014a073c12e8aed03da1ae438f8b1706f6206c1618ab115e902d604880570ada194400380b5023e0e7409981250ef60e940b3c0fd026104962b68651000e0c2c18182a307222b4453480f10bb60ea41d2812515aa03f429941258a26049442d87e1109a215442788250a4a16341a381cf0d3e215a092c167055204943f441678fc604e601f87928267001c56b83a5026203c42b88b2716420b8c42d413190ca226c1548874823f15b43298007054e0a8c552816f0ffa106412f88770b66047c56b8b0309ca2c842678885102a166c44381cd040a21a40bf82a910a60eac3ca80a51775047e2b6816f025e2a9205ac09100ae15b432980b5154a05bc3fe87c9023e04be3f38131025e03f444241318ada))))) (q (q (q (ReplayFast.packedGroup 6 0x29c2d6856d0e8e0094425800706fa0b0c16c88430d4a149409b4097814e015c42385ad0ada1d1c012884b054e0a942f98ae5062e1b2c289852511e222fc135817f0d9207b43a2871f03721d7c42085a51075024e02b8025109615b4423864b107e104c41e84170f8a029c1ff8091101a082c2d68747039a0e7c41d875f15fa1c643908499129a2d34499847f117d02460128057109616dc2b682a7054a074404888470c9620fc12887ab01262d2457285db1046025c41e80a907fe105c3e280d90462029c09586d50f1e1c6c1cf875f107502a602b80251096012404888470ada192c41f8251096e1d1c05a80a90f8902d615282a7004a015c425809315ca024442382510f56042409680d8812f0a94153802500ae212c0498ae50122211c2b6864b107e09443d582a308320e4c3e280d902561e3a049c0570092024442385830ada192c41f82510f560094425800706120bf42b885a90b4e03c441d83fb10821f141ef82a910c60e3c224883d07fe0e9c0538b7b01161e3a048c057000e15b404b8091108a193c41f839d07520e9441d878f10720aa44208ad701b9024657a800701fa138c04880931081025e15282a7004a015c425859d15ca2bd4024856d061200543d580d7012e20fc327884509c602d441c409786120bf40068015073a0ea404b83fb01c102d602b80f5160603743c7404980ae15b418482fd0252012405a80d3107e193c42280f50f1e04141fc80f315ea2c0c27180e8820b015c05a80490ada034c41f864f108a03f44208007020a2bd404884e30127024c41d410580ae012405a856d01a620fc327884501ea04a408180f281eb03f44208007074620ec15483ab107103ce406856d0c9e211407e8841000e003400a878f01e620ec04d83d70552023441c84e3072a288c41e8465148103ce2cd83a1164e03a641c80dd807e1f7a069c057016a01241c8883d01a60e7441d81550f1e16340948251101a08244d980c081a702d402b8049073a20ec003830905fa1eac1fd83df07521eac41d800d002a0a8c3c78097011628641d289ec816b04e4147857b0092003400a80b504960914114824b009225ec11c80fd004a0c2c00b81a901a6001c57c813081a7138c2b440b580920c2417e824b048a0fe4500897b016a001c2b689530b32034c32787bb01ba225449482e51445034e44587b1024e22144948503144902d6024824b048a28044bd830905fa0fe42b68025014616d405a85cd16921894069888b0f76037449483ef1439034e32787b1024e24a450e855b141902d62b680250146004c3178b9312d9028e454864f112101262b680b50c96009402b80d3109620fc024843d15dd01262b680b50c96015c069883f004a212c3a385ad0546208c0e78049149210640a785290a4a20f43c788f1117e029410a826502fe1b3c3b780a28093015c06988230ada02d4325883f02521f1406c81550f1e08542f1856d0e8e16b40248765014708542c18a3c8093028c13381cf004a015c425856d0e8e2bb402485290a4a23c451688be81b3005418480d900ae1f1441185e30ada192c41f87ab0462031436a86d70d5603d41ef883b0ab2099c0e7802500ae212c2b68747014604344f140d38ada02d432580d30272092c3d840d3847215b405a864b01a604e441540d3802a036c18480d70ada0c2c00b81a9048a034c5638af90ca9034e06d856d016a1924094802505420034152801502a2056404a80d3020a03144ee80f30daa1b5c3cc878d0d7a1aac365820b17b203d42b880e907a20dca082c1510f9e14a421e8c1281e7178c15082a5018a277405186d702161aac1ff80f51826174c1e883df0a5215c41b9886e81a720843eb879f0112099c25840b580ae211c1228057108e207409c80b501a61e6c4c7808904961ef2069c88d00ae211c094830905fa00540a681530fa2034c3de83f907b608e44198267018a262c04380f2816b015c42386b90da202d43cd814d02a61f443de89dd047220ca05ac025115a0a8c05a80a3014a1f4420c887e816b1aec2b68057108e207409c8655025208240e682a7054600e401d87ef10ba087c26784e7113e068c2d8817703021a14402814904ca1ef411d8832804b015c2b68611004a2b1c05a8ae9020a18d44238125027208e42b68635103a17742d7830b0612005c00a883304d2092c3de80d702421fbc10f89230351048622d858f039a081c0a1880502f2048414c82750fa208c406286d5138e1af4363812b1456029c3cd8871071a21fa090c1cd03e208843cd808917b21ae44ca812115d9050e10381cd04e6149c491889f044205ec3cd808917b21ae43688aed0462048605287d110fe10540904125804a015c2b681050c6a211c3088ac70616005c10b8125124608dc0d441258ada18d41848015025205440ac81570fa2034c3cd87bd0146049411b8832824b177411880c502161b5c20486ab10fe03d41ef838910e1047e185830903fe09c44bb410580ae212412280251156015c424856d0c2202d45748ac7054e0a8c40f820b0b12041410f84cf1142047c24c84db09ce226447a8baf0eca1d9c39f86bb0d5e201c13989230c36055c3ce81dd01121efa08fc025115615b430880b515d20a9c1518105099e2284563811f10e60e6c47a84a700ae212410f881f0b12082c0e6812502ee068a082c11f10e6) (ReplayFast.packedGroup 6 0x1f4c146888081db04442b282950932139c27284db022219d433381210c660c2417e8015048a092c1fc80d7025e043409280ed1066202c09687a8824b005c0068013002a225c40b812d0f65043600a830901ae005c0068013021a04944c6412f911a20543d8812d8246049604380e081db139419f80ed0f7a04f41ed8a4c81db126407685be824318cc45788ad106e226c44885830b7e1d9c37f824b17d20f6c3e0411180ae18cc27284e7054e0a8c267801306060494090896d000a014c02881a7025e0444450885f025a2202088c0050932044409982110b821d943688a45105e209409688288267001444f885d10fe04b609982c30259049e53684671501048602b855f09b6139427382a70546133c42088431072049c0998139026e04843fa413985420a8c535846714f104de15082c3107a04bc3e2804b13b20b5c4ed412f80ae0a94151812e82670a841518005156d049e2738839054e0a8c267884300ae139415280130606049c0028051025a0b0c41e812f815e0e1c21d8c08825b0a84151807b1515049e26d8841054e0a8c26788430896139c41c84e5108e015c2af86330932049c41e82c30b7e1d9439f8adf0906121c0d7817703d61fd41be8189037609f442584090f89049e2738839024e04ae01d878e824f212418482fd071a0e4c1f9883b107e0f5c469412592da0a840028a6100f6295a090c181081a06ea02bc057007e212208fc03f004a22ba08dc2a313e5044615382a10b02162c2c18479112d043601f863310ba048c407410b827e1e62082c5d1007d03ce2818ab281e30a8415188cf11ad03a615382a111d1037624c819b02f600f445084d110bd031e21280c681b3199425540d38ab6113205ac103091502a62c38bac8147165451540a1863a2162044c6450111025631c826e8127165c1bc403f8bee00fa013c023004d024601183e4811314e433c4059853e1be2024c2a705461d6201fc0910ada024c01f8ac70caa012418482fd001a00541258245164a2b4c1fc82210472025406b80e0807f00fc1d380910092009402c80a10f3e04241258239080a1f0457d883680b302240248059007e022404980910092009445687d704ea0a6410f82170fe6208445c849909b21dc40b6889a8143028c044c0890ada19240488025012602a413b80490532080c11082170f32206c0508ba70ece092c35d8a2f0ef9028624c88d0811302442b68025012602a413b804900ae0a6410f822112aa00e43cd403f81260244024802500ae15b405080a904ee022442e8299043e08844aa803f0f350226050856d0c92216c2b686490122009404980a904ee012402b82990442085c5238799103612fc5d3876704961aec3be8089131d02a6456864911510286049809100920094003856d054e0a8c2bd80a1043e09242678923053222b447a88a3101209d4138811f0b5a160c253817f0fae20dc05a81310b52208410586a5015102d610f89748143012402c809301220124012856d115a23d43f98583042612fc05a88210142202449182210f3e17143b386bb0496263c04487c0814300942b6809311ea1fcc4568583012201240bc80a104420a6410985ad04ea09c43eb88370726220c33180a7169a1dba05ac245012102a61cf879e8147012402c409f807200f43c840598956016204dc3a50261024e04983a501260e740488025000e026c04f813115ae0ea4050c7f3007e1e7a04dc0490122088c08d409380920244111856d004a024c08d80a28127024402480250ada0c2417e800d0606005404980a103b202a4448809f07560e843cf839507e621d404d808d08360f5c502842d144102a61118b248143024411180a1004a208405484e315e902a607e857b0b6a0244012800706160c2409888210b3606b2050c09100922c92049c2d50122088c02480fd004a001c04983a30141024e0488223009200940548093164a1e7a054c2d501fa088c003859b01432c9409840938122088c0248025032200fc59287f28123015c003856d0126028441f864f108a03f407a88410f1e0244154883b0b362c9c06e409180ae024c2b680a1107e193c42280f50f1e024418482fd10720e841f9814101e50286049805713d6015c1ce883b000e0aa44208ad70fbe0ea401f878e812f0e7441d80a1000d024e02b8091101a163c0e68025109615b415282a30e8e211c325820b107e024c04b883d08320e1c1c987c5071207f43c7883b0c5e2e8c58b8529117e1ae451688f0812f15b402b8049004a212c048880d0b1e1d1c423820b0c9620fc0498aef1046025c43185e3015202d452481110a52149406188f1117e09942538983164502d60548057108e15b4024802510960244406858f0e8e082c325883f0126025c43180070f8a0e7c41d82a9108204cc45f82c3094e1d8c38b85c4815315b402b8049004a212c048880d0b1e211c105864b107e024c5778097015220ec22483e904b102a61ba834d0765025e1c78449107a0f441d3839b0f1e20ec0468b17175a1c4c360409380ae15b4423864b107e0244406820b0b1e0734012884b07fe104c20b883d0f8a029c04b88230bc6024c3c780a910c6034c3af80b481a7015c423820b0e321aec58b80b5873620ea054c057108e073410580971046029c2d6856d01521c8438f8b4d0eda04bc5d38499094e249a054c057108e)) (q (ReplayFast.packedGroup 6 0x20d202fc0f3038a18cc02480650cca199c330883f108e160c5f087650eda1cdc39f81bf038a1fd43c486110b6214e4150805f00d600f441c84d91082112c28283cf0e920cbc5b2875100b217841e981a71046073c34583bf086601f421a406581e60714032806b180603cc0e2806501ae0e9c01c878e81af019407981c5010f00f441c406b85420a8c17989de80cf03cc150805e80cb03cc03b829512e5017e5e3800500cd015e4828a6c8093012402b801700be019433e85d11222027c07840658092015c032806a80bf012402b806500be01ae22388b480bf015c18482fd05420a8c33e85d107560e8c467805f10a62dfc42f884d07ae29ea024c245009101960248017048a0192024c01701e603a403584990092035c0908065010e1f6c0e4881a810f08e401f82950496021c06e40d78fde07244524087802a0c2406b803f0c660bf427f81230ece021c37f80e107a20fe42ff8be90cd2177441b40f3854203cc4b68005133d03ce15088db00e229b2058c53f135901ae00b806b016103a600b87f10392229a06ec7a303921eea058c049002e02c403980c58a1226a2058c2a7054612542488079836e25b2039c5d90fd6227425d889e80d70a84151891101e2233c0e4885a80cf01ec03189ee80330c2c0068013060600541518187003214c2032c0650fda071442240658392072c3ef4049802e0a8415187a100920bcc46780f10e9e019442d40498f420414024406590aa203c0e4816d0a06296a024c0170fe2229c40f88990392081c2c9816d0b920372012caf100c9005e00b89d5009200fc00b8181004a089c2e8819e804b012401f80250cfa111c0358225002e009403382a112da00140da890f12e6042c422406b93a6005a033c07300d6086400b86b7004a012401f82270cfa0a84009830312420144002814b00cd01ae00b818100d501ce4ea801680d70a84490800512b21a54150801306060144002811300cf29cc5e28a9680bb0174452806580ba227424e889480bb12b424d84a3112d012600b8025114e0174024405b80ee290a024c049004a229c00b818106160a8418182a300b614c4032806680b70a8401288a70546016c033c85f068229dc16d8a6c80b70a8c1538017157e2284150857b004a0c0c1858049097a144c453806709c213a444c88ab00b618cc03588490cd2223c1a1812714b101ae10881750eca1cfc0dc81e9051604fc09a879d057e1f4a02dc27f0ada19541c7805a80cf0a8c1538017157e228401283030616012425e88a70302019c0c6805680cf0a842bd82a7054a18742bf85cb1156128c5388a7f0686223c223806680cb0a9c15180c480b70604009801500ae1a8410f815902a202c2024c025114e005c15382a10546247445080490a2a22bc13f817100b600144878a7280b7229c15085490a82001454b4049802e0a9c151891d11420094453805b009222ac2518065150e138442f83411505019601288a7002e01760e589d51091016e01288a7002e060402d81cb1092069c10f8bf7106a017408f88af0c66186202ec3030026014415085b700ba001447f405d92d62724089807314a9016e44c82a114ea2a242338a5c802f00941858303002e14d402d811f0c660494024805d114e201c4508899115e070c28c849b08422a1c1a084e910bd01761858025024a012418180170a6a016c02e804b00ca22a4451880901d2226a032c025002e0c0c185853500b60494024805d0096047c31982a10bba0194035889d112a05fc28d8111089629d4544878508c21212035c02506060c2c00b853500b60494024805d0096019428c8a890a062a0c1a0871d09d22152032c80310021ffc28a806a80bb0c2c08f83030a6a19cc032805d10061ff440087ff0a2a0d0c079405d8606004c0298079113a146c02e406586060c2c29a88a9112201944044125802e047c0128af30ced03a628b806b8a062a22024c4df01d1005e0248017061605aa02fc05f11160cfc42d405f86820d0c429404995e6012202ec05f150627c402e89c280bf017c4f0807d052a249202fc06b00bd01e6181801300a6070c03288870a2e2a0c4f0805f80be26b2032c1c306120bf41a18a830a2e092c1fc87b507b629ea02dc2a705461812024c0250096012403283030026014c03c805b13b5031626a849480cb0c0c009805300c9012e4a581c103862112024c025009200fc18582a7002e0a94025867d0b962b940d4404b888e00fa024c3030026014c01288a7100e012c02b8125025a015c40388a703860c2c18184470cfa012429980c5114104b61a18447111d04964248025114e070c47e87d3024a01964928065147d049609f81450f3a22c4447404b900e009445381c30606004c029804b0cd2223c1a189db052a28fc02dc05b1345012e10f8807004a229c0e183030026014c185856d0532012c45580490a66228406980c58a2e2a0a025c56d100e229c0e185bd0caa055c0a886d3096e1f4c11c804b106a03144e640af854a0a8c05783868243163c2c1881c804b00940d041118a3609b2086c10d027e050441f410d8f1e05143ca4025822208e401240ed91b6001a012c0ed0abe001c01f8025000a076c45740ed8222087c26d84e509320a9c15184cf0af6159431986750cce048407688a11156226441a888f0b7e1d9439f87810d5e2f445e788070806) (ReplayFast.packedGroup 6 0x215409f8641119e04c424c8ac312261f2c550804a802f00e41a6801900c6003400983b30cd6027c00b40498f220aa43cb4039802a00341d2838f074e00e410782110f3500e600a801900c615b40068013007201242cf804b112e1e5c43c81cd027e190405280c111361f5434b8ac315ba12643e587ff126628b44494049802a0064031856d054e0a840248641112e13642384049803215ec00989130092136444d404b8b3e168c40b40498af6004c4898025113500e615082a30072126417940398026012401c808f011a095c3c540398092004c01c881d0f36022c12a87bc80730054031856d0c82012c031856d002a190401c404b8af6004c3c683770f3d00e600c82a105460bcc27380390af6004c3ed83770fe501262c880150af6004c024804b0b8a1db4343805d1226168c409805b0f190176031856d002a1904441879f00b704fc3c3404b8026094c40e4049802a0064031801303b2012443f879b027e0294496805b0fde139c2b440498b2217143b386bb17cd005600c8063000e003401f8013012e211c00a80490b0216842cf85a31076210440682a9041620e41c783a70b8a20f43c78767014a02343888afd0faa02a41ff812907a21122024c03f0032018c0068097108e012402584d91082161427387df04261334421857b0026244c42580150ada0e6c1c783a70b8a20ec41e878f0eca029439f8afd0c261d22025c049007e0064031800d000e20e402587df09b62104154883b073e04aa025c03f010d012601f806a802b006401f8063001a025c00982a70542126400a8499108e242c42084b5124d0096153893a803300fc02e88450026012c00c805d114a0094031856d0c82117c454402589320a9c15185770b3e0094024405d8032012c24c80630ada00fc00982a705461dd42bd89130092167c578805c8033012c24c8063000e00340098597074a07bc5908913023603c400c885b094a215a025c063000e003401f806100ce2104025839d10760aa44f5404b807e017c033880d039a0184420804b00c6001c2b6800d00260c2c1818775108e179c56185ad041601943e2883b055220e41c7883d014e2bf41ff8ba715fe18b43b2825b04fe0c643aa8aed0fea13540bc87de80cf0184025805f00c615b400680130cae072c2bd80670bce2b0c48980650b02165c438881d0fa20814130824704ae1ef2033c0630ada1914003800d007e1dd41ce809a80c3012c031856d001a00fc009859f0af6244c3ba83a915ae0184322879f00721fca030c78f00721f7a025c0630ada00fc009884500c2229432088a90096167c22f404b807e2114009800d00c615b403088a50c8222a456187cf04c204d42f3805f10360814003806510de0b1442d838f10fa029c57e8ba707fe1dbc31686e304fe012c142406580c6003458d801280c3018c003800d073a037c00683a90f32018c56b806080bf018c2b6800d007e004c0e885a31226017c42288a90c8222941ce83a915ea0e943cc885b05c6018601c87ec80bf004c2d181d11226018c2b6800d007e1dd41d483a500be19143cf803b10c9017e00683a9007e1e3c01d8838802b167c23b400d8af6004c006803f002a01940304015801a004c305856c801b003412b8012801b00fc0068163021a25ca006c03f0026003400a805f0b4218242cb85a30ada032404e806700e61eac41d880d07b2023c4ce4073801a005404e81c70cb22b7443887bd103a20141ec808f03822832033c03f0192004c41f87b110d2223440a813b0422195c051888b0d762b7436f87fd03821b0a02fc03f00be20fc3d8813b01da00fc41f8013054e0a8415286330af6180c48985b90b6a2244443888d04c6084414386e10ed2019c44284710932171a033c585093a170202fc013054e0a94039805f007e004c2b680670ada00fc00980f508be031a039c03f0026018c2b680070c8e01cc1d183ab0af6244c0b380c680e700fc009806788be0322032c5b50b6e0322031c013054e0a9402fc57b0c060a8446d88b280b70a9c150881d02da0da444b4049854e0a9403985cf0b7200642cf8ae680330a9c1518019092100fe1268012802f001c07e83a50fd20aa43f040138092005c0798013007e047c3f881bf15f2201a009c0f30092005c15082a30026126407882f3119e07140df88390fee19c429384a910ad004e4b683030026014400b804901e6017c3f88063054203c4002855f0ba201943ef86670fe6019c03e8b9300f6016a03ec07b1525019e1ff8403015e1f92032c7f10c66051403281450fe21fbc2c182110b821db439b807b086d01961ff80af0fca100c3f9866116c21fbc3ee825d0b85018e31987e70cde19d43f787df0b06070410885c10fb21d9436881a7148a1f7202fc0f3009207140df805f00c6019429388430cea221a032c7fd0cea1fd2031c04901e606fc02f8065038a18cc009830300fa014c3fa86670ce2019c40488050b062f843b28781012a01ec3e1806307fe100c05787fa80c706fc31985390546185c2798063007a2ae44f4407d8c66012429388430cce19c4451889f0b062f843b28781012a1f3403e8bd1034e20ba03ec3ff080602bc43d4065900e149c450405f80be012407981c51092199c4578675111e01f433888ab042618cc2e387650f02019203ec3ff080e100c3e980af110101964248bd10472))) (q (q (ReplayFast.packedGroup 6 0x174430680f706ea021400480bf002e107a035c0c700e2034404b80770af6043c01484f30a7e018c4d3833b079a2fe43038035087a029413c8adb177e0c5a031c2df053e0c4c21383f700d626a41788850808724144b68a3100ee010c199807301122ee4038807d134e142c0318984811b26b405189a681130bb45c68385066619ec19b80370c1a0dac05e85570602159426383b71782014c04c8bd50042094c044404380ee00dc0458b930ac61c7419b803717fe0f442bd800f0c6610bc2fe8b7517aa0bac33d8b8d0926062c1c285730af2010c307891f01620222045c071135501d629c8551001d01ce29c80d3001d018e213878302122cd41ea86a706ea1c2c0318b8c80d714b45c8854280b701ac06b404b91f60704475404385260a3c100402d81f2057a007c003001e00a64d580711501003e03b802d01aa00a419480030602111c025805b134a109c46d899f05d6003c4bc896d0f062e34084810f06ea0f544c2400f85d603fc5c3802f017a0dac59982fb05760edc0078b0f05a100b601480d50006016c4d082df11b625b44cf8301052a111c03a897900960c04223892b125e04a44d28427005a010c4d482f10ba223cc18d89088087109c2a68889008500b606d802d0559016e03880288087109c1dd829f0652153416e88f707ee0f840f384f709ea0d541a78b0a805301dc00189a30602035446d896d14da01cc14a844700ea282c00d8321008615ec077802908022dc4045805b14ee0374067408b8d1e2f3202dc32d0776253c2bd86f10dce2fb454184f100b500a614a844700ea282c0778a7f01162a0c0148a5881170a54223894f0af61bac14b80bf0baa19f412a81a1045501d605e80ff02c501ce06c8a7a80d70bec18280b48033110400c406385aa1c1a02dc0310c420cf40da853308fa123c16482cb15b601aa001c05b000601d446d809a80b7000c46d806f1361000e03d800280971114081829502f9000e001806f1381000e001804b0a9e01ca025c04b0006018c0d0807700b60d8c5b48b830206237450f88b701c6271202dc00300ee012c2b5806303420bac039844700b62d5c04588d512da0cdc01b867b0bca037c257404b80ee012c1b188dd0ad5012e2b5800300ee06840318073088e016c03789b71376266c046808b0096233415888d481170f641eb88b704ae238a039c06f137d019e190831d1375016e0d0806311b1012e23181948007000c03b896d0af615ac04b8b75088e03a437b8aa30ba2062c0d9829080730cf401c400380ee000c306856a80070bc403b80d512da15ec2b580970ba2111c001832306c62cdc02582b7167211b400480bf155e00643758b7f028e054c02782890801000e2b585d100e60bc4001835f00b601bc07084eb00ce13ba02dc1f5017e016a001c4470ba2025c2bd896d16720eb405f80ab0dd615f4372808b00de00741dd831d133626dc4e18193053e000c22b84eb0c0a13ba001cacd0846000c3a640e188da24d44e2893701c1037e228822c81ab035406f8071134d038614a80e081db0bbc5a540e985de02e41c28b1c81c3180c5b840df80f6035206ec2f10ba21b6c166848d066a00242dd837f09d60ae43778b6681b3182c11e40d782d200e206acb5914f9024e31f88c901262382068c071013d031e03d80c681930fc420540a3866e00dc309832908561c1405185230dfa06ac23e8aa907fa0b4a051c337006e151421583310c261c3438285230e621bf423e852105a60bdc05140c780e226b2060c8c90e522392058c391074a0b3a057c32f082102a629f8172814f0bb418640a5887a2c1204fc09f136d00561408014813b01c404e40898a3a1aa422980890c922402051c3750815027e03d89a0813b01ec4d4409b80f6267a04bc09b00f6025a04dc93700de253a04bc0711261023617089be81170ebc4dd407792e601dc45a4087821e11ca03ec07b00e225e2039c06f12f901ae16a88f880cf060c0ce4065801e0342031c19914fe065c52c406185e20eda02fc10306b9017605f80b90ab900fe27e81b5067a0ffc29985370abe1844577803f081d016e1c38b1c809715d41b28bb080930f0c19d8022808f1554058403f82121dda01ec0451655001e00389028077001c2954039800e2d1a012c0070bd1008e003830e8033300448a860101aa0fd200bc00704fe061200ac00716ba1bd431640138046038c023400d8b760d6a003c0150032018c2b6800d007e004c0038017074a0e6c1d388710c8221d45618add01b21f1c3fc88fd04ae056a00bc007001a109400b839d075205bc01d8792802f001c00a801900c615b4006801710e2190401e8874802f15ec00680130b420e7c489801700760054031805d0ad9005e00a8063009615b2003c34d002a018c003856d001a00e400b83a9004a0124098864110ba0aa444b4049801a006401ec0d912d900962bd80130b3e244c012805b10c9009600c80130b3e009426d801500c615b4320885d007a1fba00bc039002a018c2b6800d002e0e44030804900be012e3cd86410f3d01261a6801500c6001c2b68049009604c4154864110b90186031800d00260a9415185e71619017e00a857b00c615b4009859f122600ec02ec85d0c82219202dc0190026167c01284db0af6244c01e87f280970054107834d0af6018c003856d001a004c15082a3112e) (ReplayFast.packedGroup 6 0xbb4090811d0702000a017c8db01ee00bc092806100020432017c061000204341b5802f006e007c175811f05762af4029406191b6000404f806101f200dc00f836b05d6047c15d8451024a124c0294081822201ca000c00100ed006e46d80f680030404000801b00c7236c02b401b80de006a023c8db178d006e00088db00c10006002801b00b2026c031809d0326011c06b80f506d6155c30680bd08ae02d439282f50e9a036c3598001013101ae03f8054808f006c031809d0342011c170800501360cb402c819306d601ac06c809501ae03d423184c100fe13f423e85330a6e15a432e844701fe02b2035c50f01ad006e00d806f014a00a40628005011201ac051857b08c6143c05380cd00f202dc040807b01ce03cc2b6844700fe13f460d8112803702ac03780a50036039c040807a80370014044801b179a1a4439380a10c1a0c02015c02b12d901c6038896c809b01344b64025804a25b2024c04912d903f607e896c824b28c44b641238e5a25b201cc03912d90486551896c823f19ec4b6411d971a25b208dc70312d904665d5896c822f1bdc4b64115954e25b2089cb3d12d9043e554896c81c72ff44b640e1978225b2066c11512d9032e5ad896c817f1cec4b640af8e7225b2054c77712d9014e029896c809f013c4b64095867a25b203fc1b512d9015602a896c80a301444b6405d821e25b201bc33712d9007e01b896c802f25b404680c70782011404e801700fa0be437d86b50d4e01fc084801e80771e0c4b6402387d6008a016cb7512d900ae087802c804b0f0405d82ab0199008e01286ec800b25b4002802b087a00ec2db86110af602fc08b833b066602542bc83cb0046189c297856500ba15740f98497056602a408680e3015701bc01440a981b2027c06b80af008d0256015803b017e0cec0704005812a0014030409580de001402b403b817e00ac2b2802b0872045c21e841f07022c141dc8119017e00ec0528301014e01cc03d804500520c74373874b03c100ee0158113007601a60c98120807710e421e8119007601a405e807c80d3036c08b843d02b900ee08b843d083e0e0c065857b017e0cec09483ff012a01a420681a5007502562a38541015101a646188d9116e239404a88e3015601a412188c68157191c12788c8812b18e404a88df015502fe2bd811f022e10fc065833b023a02fa01dc03b040102fe08f8117087e032c19d811b023e048c21f83b7017e0e0c08b80cb16b62fe2091c11f022e10fc065833b07322efa08fc117087e032c19d811f177d04860378062823f045c21f841f0c460cec065805c823b0e345df411b872e2efa071c0e3014e044e03780d881c702bc288804681bf0d2404e407d81be038c03e899c822301bc04f40e18c56047407040f781ee018201ac1f503e600d2026c1b3009a06c45de410d80de01ca070c27f00a9025e070832309f203a2038cbff00e101b604b806d00c1042e037896280bf110c02f40af89e614ec0574023879617bc011410589e60412083c563001d041629e852080ff01fc57b81650d0103be279853b090101f607780e700f903f611f8607020d03e6017806081ef01bc02b404185e2110c1b18b37001a11bc2368aaf008101a603480aa80270c8400940f58a72154c007403f8c6600fa078c1d501e103ce2a582f481e30c8c5ca80e909f20382074c3c9004503961e8831f002e035a001c5391612000a070c36f06c1019e57f86290be20fca00bc01700cd037e00b80e481bb005c4b240d9802e270a06bc0171381034e00b895c81a3005c4a140cf802e259a063c017131102d600b89c48167005c4b440b1802e257a055c017086d02a600b8ab4814f005c54140a5802e29ea051c017129d027600b89ba8137005c4de4097802e290a046c01712f9022e00b8a0a8113005c53e4087802e28fa042c01714a101f600b89f880f7005c51a4075802e2582039c01714ed01c600b895a80d7005c52c4063802e266a030c0171361016600b89a2808f005c4df4043802e24da01fc55f001d005e03d80168077060451c401791b6005a00fc30700a9005e482896d002e010c0388a31067a0c8c2bd8931134226ac4cb832705be0c5400f8077022a06dc375803b00ea269c1b1844315b6011c4d489af08c600fc15780d70601011e2eb806080770f0c5fc803b0871010e00b896d01160c8c2bd831500ee025c03880c7132e011c19584f30086268416f850f135201644d38363166e2e0c221845708da11bc4c28aaf07c60fcc3a5850680b310e45968bf90c220dd40d58b650ee60b1a021c071008e031c03b8315176e269c0218563013a003c174808d055d010e03b8bb7134e0cdc4e889850f0604245ba81ab012e15ec1768371014e19ec03e847d00fe0c943a886a31702036c5b54017802e1d0a020c10316d500fe018870d0e0a1c2434186f10d1a130c16380410b7a02ca01ac0bf01ed005e021896d002e034403b8097010e00ac0388985077a01144d581b7022a0b7c193829f067a0c4c2bd89a700ea109c1a283f70e0a13c437886fd15b62fcc59e81b508fa004401f85370a663064332856880670bc45b382b4802f24144b68043062615ec03b809701a201c4063829f05be01ac4c28045077a00a4279853f0152147c02c8063084a10bc4d486f3134e0c041788bfb17f200cc5c98117006a)) (q (ReplayFast.packedGroup 5 0x14006c03f01690026012800b01ae154c00680150032039400986330036031c02283bd004601fc0048239048222f40e088ba8047035c005856501b21ee403b8b97000a143200dc00b01ae154c00a8019002618cc057823301360024050856501b21c8c3db87b9005d005600380190026009c012802101d6258c02e823300ca005200cc00701bd004e009823f0013002408940138026009400640138c66159401180010026002c1258257009600945ea809b0d3a036200ac0e300ba0c140284013800e001407e400d800e02742fe80d6801300440914007800e0c8c00d4007808e00dc00a80090c66001c2db80670c5e18a41b181f90af2017c0304007803600640068015001218cc2b28023167e004c1e28006801b236c01b80150012037403880b1116602cc077836300ea0bc40064007801600241b182ff0eae001c01981a10332239446c86470125004e00480150046236c01b81d1019e004c06981d70c260d8c48d88ef011e230200cc10300ed005600c88db00da0c8c04a80090c66074c27e811b007201241e383c5002a11542b4401991b603dc2bd8323000a02540048633008215a400a4009801615ac00f800b0216006c1b1832300ae0bc415b8009003e00d42e883b7001a2cdc236857b0032051c0a98051009a013a02bc077000a041c00d80770646016a00ac0bf002a2bbc0544047888601da01bc00500ed00d62208443010900be18e8c14805307dc01a40038006002a013c00100f90096037800a80472c24005402180020232009c00101a1002e46d802900b2002c0538001011613cc01080a5002614f40484013803e021c009807b0602111c14a802a8043015c00f808700262e0c03d40138052016419080570016029c27980c3003e021c00280890662000404580270176004c14f81090d2601cc398810f03560414083800f05da14e41a8811e8017015c00f8087000a0224000808b014615ec0148021014a0164190800b004a01ea005c323012a046407d83c901e2025c074800b01060af41fd84f90045008601480010116007c043800501120c74010807b004a0162010c01f010e025402e806a803f04a403b4001803e0004040401f80ee00bc08a802f00c60bbc08e8375022e11f40028047015603b42b2800f003e02240538029014a0cc4214861309e60eec064401f800a00bc05580ed0aca003c46d82ef023a0e1408b80bd008e007c01b80f70aae132426383b701c2014c04c8bd5004201a406040ab91b60dac07b4063805e0dc400d4047808e018c0238539005e0bb4090811d0052029c1c0853d001d018646d806c808f236c030806d008e001407a4061805e) (q (ReplayFast.packedGroup 3 0x2003c009004a0032001c009000a003c083856900fe001c002857b0086033403c809d01ca026c0108095005a0154029809f02120174008829f065a009c06386b5088e2b6c2788c188003004c00a80d90662035c2798021003a111c00c809f053e00c400180010056031a000c00701ae000406180168007001c009801501ae006404f829f01b20cc4279809d0776039401080050006111c2e881ab0036009c06386b507c600f4391875116ca1844203831080370054021857b088e01740b080290172032a00cc00700260364010809d0016045c016803b08fa06ac084805d0dd2031c27d8750802b002405a40138012) (ReplayFast.packedGroup 1 0xf8001000a25ca000c0770002002c037800280030024012800f000e159406a8077052a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19400 : (runProg 6 (evenMask 217) (s19400,get4 s19400 0) p19400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h85 h86 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u85 Z1123 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1126 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1129 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1130 85) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19400 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4404,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1393 91),Z7193,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2383,Z3187⟩,⟨⟨(R u65 Z437 65),Z4644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1598 91),(R (R (R Z7664 u88 88) u104 104) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2600,Z3321⟩,⟨⟨Z710,Z5751,Z710,Z710⟩,(R u101 Z1892 101),Z2758,Z3668⟩,⟨⟨(R u91 Z967 91),(R Z6913 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2201 108),Z2946,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4468,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z1426 91),Z7278,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2432,Z3246⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7763 u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2651,Z3441⟩,⟨⟨Z773,Z5857,Z773,Z773⟩,(R u37 Z1915 37),Z2830,Z3724⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u88 88),(R (R Z6973 u70 70) u88 88),(R (R (R Z1038 u68 68) u82 82) u88 88),(R (R (R Z1038 u68 68) u82 82) u88 88)⟩,(R u108 Z2263 108),(R u121 Z2978 121),Z4124⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4532,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z7430 u88 88),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u108 Z2473 108),Z3271⟩,⟨⟨(R Z612 u68 68),Z5189,(R Z612 u68 68),(R Z612 u68 68)⟩,Z1771,Z2670,Z3569⟩,⟨⟨(R u8 Z795 8),Z6196,(R u8 Z795 8),(R u8 Z795 8)⟩,(R u8 Z2030 8),Z2863,Z3786⟩,⟨⟨(R u8 Z1209 8),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u37 Z2291 37),Z3074,Z4188⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z4585,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u27 Z1559 27),(R (R Z7523 u82 82) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2553,Z3295⟩,⟨⟨Z675,Z5412,Z675,Z675⟩,(R u4 Z1828 4),Z2689,Z3616⟩,⟨⟨(R Z828 u72 72),(R Z6616 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2148,(R (R Z2907 u88 88) u118 118),Z3841⟩,⟨⟨(R u94 Z1345 94),(R Z7116 u88 88),(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2351,(R u57 Z3111 57),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4420,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1397 27),(R Z7209 u82 82),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2401,(R u94 Z3197 94)⟩,⟨⟨Z471,Z4657,Z471,Z471⟩,⟨(R Z1630 u30 30),(R (R Z7685 u88 88) u118 118),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2619,Z3339⟩,⟨⟨Z724,Z5771,Z724,Z724⟩,(R u101 Z1898 101),(R Z2775 u22 22),Z3691⟩,⟨⟨(R u91 Z979 91),(R (R Z6924 u70 70) u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2250 108),(R u57 Z2950 57),Z3930⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4484,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1430 91),(R Z7287 u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2438,Z3258⟩,⟨⟨(R u91 Z544 91),Z4720,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1726,Z7789,Z1726,Z1726⟩,Z2656,Z3449⟩,⟨⟨Z777,Z5872,Z777,Z777⟩,(R u37 Z1960 37),Z2841,Z3747⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6978 u70 70) u88 88),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 Z2268 108),(R u121 Z2982 121),Z4144⟩⟩,⟨⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R u94 Z1539 94),(R Z7450 u118 118),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R Z2485 u104 104),Z3275⟩,⟨⟨Z634,Z5369,Z634,Z634⟩,Z1788,Z2677,Z3575⟩,⟨⟨Z806,(R Z6454 u88 88),Z806,Z806⟩,(R u121 Z2100 121),Z2869,Z3799⟩,⟨⟨(R u8 Z1220 8),(R (R Z7034 u70 70) u118 118),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u101 Z2311 101),Z3089,Z4228⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4596,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u27 Z1566 27),(R (R Z7542 u82 82) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2563,Z3300⟩,⟨⟨Z682,Z5550,Z682,Z682⟩,(R u4 Z1837 4),Z2693,Z3633⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6624 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u108 Z2157 108),(R (R (R Z2911 u88 88) u104 104) u118 118),Z3860⟩,⟨⟨(R u27 Z1371 27),(R Z7137 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2368,(R u121 Z3136 121),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4436,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1401 27),Z7251,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2407,Z3211⟩,⟨⟨Z501,Z4672,Z501,Z501⟩,⟨Z1642,(R Z7738 u118 118),Z1642,Z1642⟩,Z2641,Z3376⟩,⟨⟨Z754,Z5778,Z754,Z754⟩,(R u37 Z1906 37),(R Z2779 u22 22),Z3708⟩,⟨⟨(R u4 Z999 4),(R Z6937 u70 70),(R u4 Z999 4),(R u4 Z999 4)⟩,(R u108 Z2255 108),(R u57 Z2954 57),Z4084⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4500,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1470 u30 30),Z7301,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2451,Z3263⟩,⟨⟨Z560,Z5020,Z560,Z560⟩,⟨Z1752,(R Z7811 u104 104),Z1752,Z1752⟩,Z2660,Z3488⟩,⟨⟨Z783,(R (R Z6056 u70 70) u88 88),Z783,Z783⟩,(R u37 Z1972 37),Z2853,Z3756⟩,⟨⟨(R u85 Z1186 85),(R (R Z6993 u70 70) u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2272 108),(R u57 (R u27 Z3014 27) 57),Z4164⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4561,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z7467 u104 104),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u121 Z2516 121),Z3279⟩,⟨⟨(R Z665 u69 69),Z5381,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1814,Z2681,Z3589⟩,⟨⟨Z813,(R Z6486 u88 88),Z813,Z813⟩,Z2126,Z2873,Z3820⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7070 u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2329,(R u108 Z3095 108),Z4244⟩⟩,⟨⟨⟨(R u8 (R u4 Z366 4) 8),Z4612,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨(R u91 Z1580 91),(R Z7648 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2588 u118 118),Z3308⟩,⟨⟨(R Z692 u30 30),Z5671,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u108 Z1858 108),Z2700,Z3642⟩,⟨⟨(R Z905 u22 22),(R (R Z6893 u70 70) u104 104),(R Z905 u22 22),(R Z905 u22 22)⟩,Z2161,(R u121 Z2931 121),Z3866⟩,⟨⟨(R u91 Z1379 91),(R Z7150 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2375,(R u121 Z3143 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4452,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1422 91),Z7259,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2427,Z3233⟩,⟨⟨Z508,Z4688,Z508,Z508⟩,⟨(R Z1657 u88 88),(R Z7746 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2647,Z3433⟩,⟨⟨Z765,Z5788,Z765,Z765⟩,(R u37 Z1911 37),Z2815,Z3718⟩,⟨⟨(R u4 Z1008 4),(R (R Z6949 u70 70) u82 82),(R u4 Z1008 4),(R u4 Z1008 4)⟩,(R u108 Z2259 108),(R u121 Z2974 121),Z4108⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4516,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z7364,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,Z2465,Z3267⟩,⟨⟨(R u108 Z598 108),Z5086,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1761,Z2664,Z3563⟩,⟨⟨Z789,(R (R Z6090 u70 70) u118 118),Z789,Z789⟩,(R u101 Z1998 101),Z2859,Z3763⟩,⟨⟨Z1194,(R Z7003 u70 70),Z1194,Z1194⟩,Z2276,(R u121 (R u91 Z3040 91) 121),Z4175⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z4573,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R u94 Z1549 94),(R (R (R Z7504 u82 82) u88 88) u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2544,Z3283⟩,⟨⟨(R Z670 u69 69),Z5399,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1821,Z2685,Z3596⟩,⟨⟨Z822,(R Z6560 u118 118),Z822,Z822⟩,(R Z2138 u44 44),Z2877,Z3828⟩,⟨⟨Z1307,(R Z7108 u88 88),Z1307,Z1307⟩,Z2342,Z3100,Z4260⟩⟩,⟨⟨⟨(R u8 (R u4 Z371 4) 8),Z4628,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u91 Z1590 91),(R (R Z7657 u88 88) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2592 u82 82) u118 118),Z3313⟩,⟨⟨(R u94 Z700 94),Z5747,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u37 Z1888 37),(R u101 Z2738 101),Z3661⟩,⟨⟨(R u27 Z941 27),(R (R Z6905 u70 70) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2193 u44 44),(R u121 Z2939 121),Z3875⟩,⟨⟨(R u91 Z1383 91),(R Z7180 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2379,Z3160,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4408,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1394,(R Z7194 u104 104),Z1394,Z1394⟩,Z2388,(R u94 Z3188 94)⟩,⟨⟨(R u65 Z450 65),Z4648,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,(R (R Z7665 u88 88) u104 104),Z1606,Z1606⟩,Z2615,Z3326⟩,⟨⟨(R u94 Z713 94),Z5752,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u101 Z1894 101),Z2764,Z3670⟩,⟨⟨(R u91 Z971 91),(R Z6917 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2203 108),(R u57 Z2947 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4472,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1427 91),Z7279,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2433,Z3247⟩,⟨⟨(R u27 Z518 27),Z4708,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7771 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2652,Z3443⟩,⟨⟨Z774,Z5869,Z774,Z774⟩,(R u101 Z1936 101),Z2831,Z3742⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R (R Z6974 u70 70) u88 88) u104 104),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,(R u108 Z2265 108),(R u121 Z2979 121),Z4128⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4536,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u94 Z1536 94),(R Z7445 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u108 Z2474 108),Z3272⟩,⟨⟨Z618,Z5204,Z618,Z618⟩,Z1773,Z2673,Z3570⟩,⟨⟨Z796,(R Z6202 u104 104),Z796,Z796⟩,(R u8 Z2031 8),Z2865,Z3787⟩,⟨⟨(R u8 Z1211 8),(R (R Z7014 u70 70) u104 104),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u101 Z2304 101),(R Z3075 u44 44),Z4200⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z4587,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u27 Z1560 27),(R Z7525 u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2554,Z3297⟩,⟨⟨Z676,Z5413,Z676,Z676⟩,Z1830,Z2690,Z3619⟩,⟨⟨(R Z829 u72 72),(R (R Z6618 u104 104) u118 118),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u108 Z2154 108),(R (R (R Z2908 u88 88) u104 104) u118 118),Z3854⟩,⟨⟨(R u94 Z1352 94),(R Z7129 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2353,(R u57 Z3112 57),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1398 27),(R (R Z7230 u88 88) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2403,(R u94 Z3200 94)⟩,⟨⟨Z472,Z4660,Z472,Z472⟩,⟨Z1631,(R Z7733 u104 104),Z1631,Z1631⟩,Z2623,Z3341⟩,⟨⟨Z747,Z5773,Z747,Z747⟩,(R u101 Z1899 101),(R Z2776 u22 22),Z3692⟩,⟨⟨(R u91 Z980 91),(R Z6926 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2252 108),(R u57 Z2951 57),Z4052⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1446,(R Z7295 u88 88),Z1446,Z1446⟩,Z2443,Z3259⟩,⟨⟨(R u91 Z548 91),Z4724,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1734,(R Z7803 u104 104),Z1734,Z1734⟩,Z2657,Z3456⟩,⟨⟨Z778,(R (R Z6053 u70 70) u88 88),Z778,Z778⟩,(R u37 Z1961 37),Z2847,Z3750⟩,⟨⟨Z1148,(R (R (R Z6979 u70 70) u88 88) u118 118),Z1148,Z1148⟩,(R u108 Z2269 108),Z2998,Z4148⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4552,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z7455,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u57 Z2490 57),Z3276⟩,⟨⟨Z640,Z5376,Z640,Z640⟩,Z1791,Z2678,Z3577⟩,⟨⟨Z807,(R Z6456 u88 88),Z807,Z807⟩,(R u121 Z2106 121),Z2870,Z3810⟩,⟨⟨(R u8 Z1221 8),Z7043,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u101 Z2316 101),(R u108 Z3090 108),Z4232⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4600,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1570 27),(R Z7643 u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2565,Z3301⟩,⟨⟨Z684,Z5582,Z684,Z684⟩,(R u108 Z1846 108),Z2694,Z3635⟩,⟨⟨Z892,(R Z6702 u118 118),Z892,Z892⟩,(R u108 Z2158 108),(R u57 Z2917 57),Z3861⟩,⟨⟨(R u27 Z1374 27),(R Z7146 u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2369,(R u121 Z3137 121),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4440,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1403 27),Z7253,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2414,Z3219⟩,⟨⟨Z504,Z4676,Z504,Z504⟩,⟨(R u94 Z1644 94),(R Z7743 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2642,Z3378⟩,⟨⟨Z755,Z5782,Z755,Z755⟩,(R u37 Z1907 37),Z2806,Z3713⟩,⟨⟨(R u4 Z1001 4),(R (R Z6938 u70 70) u104 104),(R u4 Z1001 4),(R u4 Z1001 4)⟩,(R u108 Z2256 108),(R u57 Z2955 57),Z4088⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4504,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z7310 u82 82),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R Z2456 u44 44),Z3264⟩,⟨⟨Z565,Z5079,Z565,Z565⟩,⟨Z1755,(R (R Z7815 u104 104) u118 118),Z1755,Z1755⟩,Z2661,Z3491⟩,⟨⟨Z784,(R Z6064 u70 70),Z784,Z784⟩,(R u101 Z1995 101),Z2855,Z3757⟩,⟨⟨(R u85 Z1188 85),(R Z6995 u70 70),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2273 108),(R u57 (R u27 Z3015 27) 57),Z4168⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4564,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z7485,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u121 Z2529 121),Z3280⟩,⟨⟨(R Z666 u69 69),Z5383,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1817,Z2682,Z3591⟩,⟨⟨Z815,(R Z6538 u104 104),Z815,Z815⟩,Z2135,Z2874,Z3822⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7074 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2332,Z3096,Z4248⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4616,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1584 91),(R (R Z7649 u88 88) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2589 u82 82) u118 118),Z3309⟩,⟨⟨(R Z694 u30 30),Z5710,(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R Z1867 u68 68) u104 104),(R u37 Z2703 37),Z3644⟩,⟨⟨(R Z906 u22 22),(R (R Z6898 u70 70) u118 118),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2168,(R u121 Z2932 121),Z3868⟩,⟨⟨(R u91 Z1380 91),Z7173,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2376,(R u121 Z3144 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4456,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z1423 91),Z7261,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2429,Z3234⟩,⟨⟨Z509,Z4692,Z509,Z509⟩,⟨Z1659,Z7755,Z1659,Z1659⟩,Z2648,Z3434⟩,⟨⟨Z768,Z5813,Z768,Z768⟩,(R u37 Z1912 37),Z2824,Z3719⟩,⟨⟨Z1011,(R (R (R Z6951 u70 70) u82 82) u104 104),Z1011,Z1011⟩,(R u108 Z2260 108),(R u121 Z2975 121),Z4112⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z4520,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u94 Z1529 94),(R Z7401 u82 82),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u108 Z2467 108),Z3268⟩,⟨⟨Z603,Z5113,Z603,Z603⟩,Z1762,Z2665,Z3564⟩,⟨⟨(R u8 Z791 8),(R Z6122 u88 88),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u101 Z1999 101),Z2860,Z3780⟩,⟨⟨(R Z1199 u88 88),(R (R Z7010 u70 70) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u37 Z2278 37),(R u121 (R u91 Z3041 91) 121),Z4176⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4576,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1553,(R (R (R Z7509 u82 82) u88 88) u118 118),Z1553,Z1553⟩,Z2545,Z3284⟩,⟨⟨Z671,Z5401,Z671,Z671⟩,(R u4 Z1822 4),Z2686,Z3613⟩,⟨⟨(R Z824 u72 72),(R Z6572 u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,(R Z2140 u44 44),Z2879,Z3830⟩,⟨⟨(R Z1329 u30 30),(R (R Z7110 u88 88) u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2345,Z3105,Z4264⟩⟩,⟨⟨⟨(R u8 (R u4 Z372 4) 8),Z4632,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u91 Z1592 91),(R (R Z7661 u88 88) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2593 u82 82) u118 118),Z3315⟩,⟨⟨Z701,Z5748,Z701,Z701⟩,(R u101 Z1889 101),(R u101 Z2740 101),Z3663⟩,⟨⟨(R u27 Z945 27),(R Z6907 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2194 u44 44),(R u121 Z2940 121),Z3876⟩,⟨⟨(R u91 Z1387 91),Z7182,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2380,Z3170,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1395 27),Z7196,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2389,(R u94 Z3194 94)⟩,⟨⟨Z455,Z4652,Z455,Z455⟩,⟨(R Z1627 u30 30),(R (R Z7666 u88 88) u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2616,Z3327⟩,⟨⟨(R u94 Z716 94),Z5760,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u101 Z1895 101),Z2770,Z3689⟩,⟨⟨(R u91 Z973 91),(R (R Z6920 u70 70) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2205 108),(R u57 Z2948 57),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4476,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1428 91),(R Z7280 u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2435,Z3251⟩,⟨⟨(R u27 Z522 27),Z4712,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7772 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2654,Z3445⟩,⟨⟨Z775,Z5870,Z775,Z775⟩,Z1958,Z2837,Z3743⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u88 88),(R (R Z6976 u70 70) u88 88),(R (R (R Z1041 u68 68) u82 82) u88 88),(R (R (R Z1041 u68 68) u82 82) u88 88)⟩,(R u108 Z2266 108),(R u121 Z2980 121),Z4136⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4540,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z7447,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,Z2477,Z3273⟩,⟨⟨Z621,Z5276,Z621,Z621⟩,Z1775,Z2674,Z3572⟩,⟨⟨(R u8 Z797 8),Z6254,(R u8 Z797 8),(R u8 Z797 8)⟩,Z2032,Z2867,Z3789⟩,⟨⟨(R u8 Z1218 8),(R (R Z7015 u70 70) u104 104),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u101 Z2307 101),(R Z3076 u44 44),Z4212⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z4588,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u27 Z1564 27),(R Z7526 u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2557,Z3298⟩,⟨⟨Z678,Z5414,Z678,Z678⟩,(R u4 Z1831 4),Z2691,Z3620⟩,⟨⟨Z830,(R (R Z6620 u104 104) u118 118),Z830,Z830⟩,(R u108 Z2155 108),(R (R (R Z2909 u88 88) u104 104) u118 118),Z3858⟩,⟨⟨(R Z1357 u82 82),Z7131,(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2365,(R u57 Z3118 57),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1399 27),(R Z7232 u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2404,(R u94 Z3203 94)⟩,⟨⟨Z475,Z4664,Z475,Z475⟩,⟨(R Z1632 u30 30),Z7735,(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2626,Z3353⟩,⟨⟨Z749,Z5775,Z749,Z749⟩,(R u101 Z1901 101),(R Z2777 u22 22),Z3694⟩,⟨⟨Z985,(R (R Z6934 u70 70) u88 88),Z985,Z985⟩,(R u108 Z2253 108),(R u57 Z2952 57),Z4072⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1447,Z7298,Z1447,Z1447⟩,Z2445,Z3260⟩,⟨⟨(R u91 Z554 91),Z4728,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1735,(R Z7807 u104 104),Z1735,Z1735⟩,Z2658,Z3460⟩,⟨⟨(R u8 Z779 8),(R (R Z6054 u70 70) u88 88),(R u8 Z779 8),(R u8 Z779 8)⟩,(R u37 Z1969 37),Z2850,Z3752⟩,⟨⟨Z1154,(R (R Z6980 u70 70) u88 88),Z1154,Z1154⟩,(R u108 Z2270 108),(R u57 (R u27 Z3003 27) 57),Z4152⟩⟩,⟨⟨⟨Z346,Z4556,Z346,Z346⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z7462 u104 104),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R u57 Z2493 57),Z3277⟩,⟨⟨Z643,Z5378,Z643,Z643⟩,Z1812,Z2679,Z3578⟩,⟨⟨Z809,(R (R Z6462 u88 88) u104 104),Z809,Z809⟩,Z2117,Z2871,Z3813⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7056 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2317 101),(R u108 Z3092 108),Z4236⟩⟩,⟨⟨⟨(R u8 (R u4 Z364 4) 8),Z4604,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u27 Z1571 27),(R (R Z7644 u88 88) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2570,Z3303⟩,⟨⟨Z686,Z5616,Z686,Z686⟩,Z1847,Z2697,Z3639⟩,⟨⟨Z898,(R (R Z6889 u70 70) u88 88),Z898,Z898⟩,(R u108 Z2159 108),(R u57 Z2924 57),Z3863⟩,⟨⟨(R u27 Z1377 27),(R Z7148 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2371,(R u121 Z3138 121),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1404 27),(R Z7254 u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2415,Z3220⟩,⟨⟨Z506,Z4680,Z506,Z506⟩,⟨(R u94 Z1648 94),(R Z7744 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2644,Z3380⟩,⟨⟨Z758,Z5783,Z758,Z758⟩,(R u37 Z1908 37),Z2811,Z3715⟩,⟨⟨Z1002,(R Z6940 u70 70),Z1002,Z1002⟩,(R u108 Z2257 108),(R u57 Z2956 57),Z4096⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1483 94),(R (R Z7335 u88 88) u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2458 u44 44),Z3265⟩,⟨⟨(R Z588 u44 44),Z5081,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1759,(R (R Z7816 u104 104) u118 118),Z1759,Z1759⟩,Z2662,Z3495⟩,⟨⟨(R u8 Z785 8),(R (R Z6070 u70 70) u104 104),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u101 Z1996 101),Z2856,Z3758⟩,⟨⟨(R u85 Z1190 85),(R Z6997 u70 70),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2274 108),(R u121 (R u91 Z3029 91) 121),Z4172⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4568,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u94 Z1545 94),(R Z7486 u118 118),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2537,Z3281⟩,⟨⟨(R Z668 u69 69),Z5386,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1818,Z2683,Z3593⟩,⟨⟨Z816,(R Z6540 u104 104),Z816,Z816⟩,Z2136,Z2875,Z3823⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7078,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2339,(R u108 Z3097 108),Z4249⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4620,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1585 91),(R Z7650 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2590 u82 82) u118 118),Z3310⟩,⟨⟨(R Z695 u30 30),Z5716,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u37 Z1876 37),(R u37 Z2706 37),Z3645⟩,⟨⟨(R Z909 u22 22),(R Z6901 u70 70),(R Z909 u22 22),(R Z909 u22 22)⟩,Z2170,(R u121 Z2933 121),Z3873⟩,⟨⟨(R u91 Z1381 91),Z7178,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2377,Z3155,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4460,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z1424 91),(R Z7266 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2430,Z3239⟩,⟨⟨Z510,Z4696,Z510,Z510⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7756 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2649,Z3437⟩,⟨⟨Z770,Z5829,Z770,Z770⟩,(R u37 Z1913 37),Z2827,Z3721⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R Z6955 u70 70) u82 82),(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R (R Z1036 u68 68) u82 82) u88 88)⟩,(R u108 Z2261 108),(R u121 Z2976 121),Z4116⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z4524,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u94 Z1530 94),(R (R Z7408 u82 82) u118 118),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u108 Z2468 108),Z3269⟩,⟨⟨(R u108 Z604 108),Z5146,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1763,Z2666,Z3566⟩,⟨⟨(R u8 Z792 8),(R Z6138 u104 104),(R u8 Z792 8),(R u8 Z792 8)⟩,(R u101 Z2000 101),Z2861,Z3783⟩,⟨⟨Z1206,(R (R Z7011 u70 70) u104 104),Z1206,Z1206⟩,(R u37 Z2285 37),Z3052,Z4180⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4580,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1554 27),(R (R Z7510 u82 82) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2547,Z3292⟩,⟨⟨Z672,Z5404,Z672,Z672⟩,Z1824,Z2687,Z3614⟩,⟨⟨(R Z825 u72 72),(R Z6610 u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u108 Z2144 108),Z2884,Z3833⟩,⟨⟨(R Z1330 u30 30),(R Z7114 u88 88),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2346,(R u57 Z3106 57),Z4268⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4636,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1596 91),(R (R Z7662 u88 88) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2594,Z3316⟩,⟨⟨(R u94 Z707 94),Z5749,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3665⟩,⟨⟨(R u27 Z951 27),(R (R Z6909 u70 70) u104 104),(R u27 Z951 27),(R u27 Z951 27)⟩,(R Z2195 u44 44),(R u121 Z2942 121),Z3878⟩,⟨⟨(R u91 Z1388 91),Z7184,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2381,Z3172,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1396 27),(R Z7205 u82 82),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2392,Z3196⟩,⟨⟨Z459,Z4656,Z459,Z459⟩,⟨(R Z1629 u30 30),(R Z7683 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2618,Z3337⟩,⟨⟨(R Z719 u70 70),Z5767,(R Z719 u70 70),(R Z719 u70 70)⟩,(R u101 Z1896 101),Z2774,Z3690⟩,⟨⟨(R u91 Z977 91),(R Z6922 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2222,(R u57 Z2949 57),Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4480,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1429 91),Z7282,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2437,Z3253⟩,⟨⟨(R u27 Z531 27),Z4716,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7774 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2655,Z3446⟩,⟨⟨Z776,Z5871,Z776,Z776⟩,(R u37 Z1959 37),Z2839,Z3746⟩,⟨⟨(R u86 (R u85 Z1070 85) 86),(R (R Z6977 u70 70) u88 88),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,(R u108 Z2267 108),(R u121 Z2981 121),Z4140⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4544,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u94 Z1538 94),Z7449,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u108 Z2480 108),Z3274⟩,⟨⟨Z630,Z5359,Z630,Z630⟩,Z1787,Z2675,Z3574⟩,⟨⟨Z804,(R Z6302 u88 88),Z804,Z804⟩,(R u57 Z2067 57),Z2868,Z3792⟩,⟨⟨Z1219,(R Z7029 u70 70),Z1219,Z1219⟩,(R u101 Z2310 101),(R Z3077 u44 44),Z4220⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4592,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1565 27),(R (R Z7528 u82 82) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2560,Z3299⟩,⟨⟨Z680,Z5529,Z680,Z680⟩,(R u4 Z1834 4),Z2692,Z3632⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6622 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z2156 108),(R (R Z2910 u88 88) u104 104),Z3859⟩,⟨⟨(R u27 Z1363 27),Z7133,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2367,(R u121 Z3132 121),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1400 27),Z7248,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2406,(R Z3205 u118 118)⟩,⟨⟨Z478,Z4668,Z478,Z478⟩,⟨(R u94 Z1635 94),Z7737,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2627,Z3372⟩,⟨⟨Z752,Z5776,Z752,Z752⟩,(R u101 (R Z1904 u69 69) 101),(R Z2778 u22 22),Z3707⟩,⟨⟨Z989,(R Z6936 u70 70),Z989,Z989⟩,(R u108 Z2254 108),(R u57 Z2953 57),Z4080⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7299 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2449,Z3262⟩,⟨⟨(R u91 Z557 91),Z4732,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1737,(R Z7810 u104 104),Z1737,Z1737⟩,Z2659,Z3465⟩,⟨⟨Z780,(R (R Z6055 u70 70) u88 88),Z780,Z780⟩,(R u37 Z1970 37),Z2852,Z3754⟩,⟨⟨Z1155,(R (R Z6981 u70 70) u88 88),Z1155,Z1155⟩,(R u108 Z2271 108),(R u57 (R u27 Z3012 27) 57),Z4156⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4560,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u94 Z1542 94),(R Z7464 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u57 Z2497 57),Z3278⟩,⟨⟨Z644,Z5379,Z644,Z644⟩,Z1813,Z2680,Z3579⟩,⟨⟨Z810,(R (R Z6464 u88 88) u104 104),Z810,Z810⟩,Z2124,Z2872,Z3816⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2322 101),(R u108 Z3094 108),Z4240⟩⟩,⟨⟨⟨(R u8 (R u4 Z365 4) 8),Z4608,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u27 Z1572 27),(R Z7646 u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2581,Z3307⟩,⟨⟨Z689,Z5649,Z689,Z689⟩,(R u108 Z1852 108),Z2699,Z3641⟩,⟨⟨Z903,(R Z6891 u70 70),Z903,Z903⟩,Z2160,(R u57 Z2929 57),Z3864⟩,⟨⟨(R u91 Z1378 91),(R (R Z7149 u104 104) u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2374,(R u121 Z3142 121),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1421 91),(R Z7257 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2418,Z3232⟩,⟨⟨Z507,Z4684,Z507,Z507⟩,⟨Z1651,(R (R Z7745 u104 104) u118 118),Z1651,Z1651⟩,Z2646,Z3432⟩,⟨⟨Z759,Z5785,Z759,Z759⟩,(R u37 Z1910 37),Z2813,Z3716⟩,⟨⟨(R u4 Z1005 4),(R (R (R Z6947 u70 70) u82 82) u88 88),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u108 Z2258 108),(R u121 Z2973 121),Z4100⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1527 94),Z7356,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R Z2460 u44 44),Z3266⟩,⟨⟨Z592,Z5084,Z592,Z592⟩,⟨Z1760,Z7845,Z1760,Z1760⟩,Z2663,Z3512⟩,⟨⟨Z787,(R (R Z6072 u70 70) u104 104),Z787,Z787⟩,(R u101 Z1997 101),Z2858,Z3762⟩,⟨⟨Z1193,(R (R Z7001 u70 70) u104 104),Z1193,Z1193⟩,(R u108 Z2275 108),(R u121 (R u91 Z3038 91) 121),Z4173⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4572,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z7502 u82 82) u88 88),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2541,Z3282⟩,⟨⟨(R Z669 u69 69),Z5388,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1819,Z2684,Z3595⟩,⟨⟨Z819,Z6556,Z819,Z819⟩,Z2137,Z2876,Z3824⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7085 u82 82),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2341,(R u108 Z3098 108),Z4252⟩⟩,⟨⟨⟨(R u8 (R u4 Z370 4) 8),Z4624,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u91 Z1586 91),(R (R Z7652 u88 88) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2591 u82 82),Z3312⟩,⟨⟨Z698,Z5734,Z698,Z698⟩,(R u37 Z1885 37),(R u37 Z2708 37),Z3649⟩,⟨⟨Z936,(R Z6902 u70 70),Z936,Z936⟩,Z2181,(R u121 Z2934 121),Z3874⟩,⟨⟨(R u91 Z1382 91),Z7179,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2378,Z3158,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4464,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z1425 91),(R Z7271 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2431,Z3245⟩,⟨⟨Z511,Z4700,Z511,Z511⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7759,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2650,Z3439⟩,⟨⟨Z772,Z5848,Z772,Z772⟩,(R u37 Z1914 37),Z2829,Z3722⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R (R Z6972 u70 70) u88 88),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,(R u108 Z2262 108),(R u121 Z2977 121),Z4120⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4528,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z7426 u88 88) u104 104),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,Z2471,Z3270⟩,⟨⟨(R u108 Z610 108),Z5156,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1765,Z2667,Z3568⟩,⟨⟨(R u8 Z794 8),Z6194,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u8 Z2029 8),Z2862,Z3784⟩,⟨⟨(R u8 Z1207 8),(R (R Z7012 u70 70) u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u37 Z2287 37),(R Z3073 u44 44),Z4184⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4584,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1558 27),(R Z7522 u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2548,Z3293⟩,⟨⟨Z673,Z5405,Z673,Z673⟩,(R u4 Z1825 4),Z2688,Z3615⟩,⟨⟨(R Z827 u72 72),(R Z6612 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u108 Z2145 108),Z2890,Z3835⟩,⟨⟨Z1331,(R (R Z7115 u88 88) u118 118),Z1331,Z1331⟩,Z2348,(R u57 Z3110 57),Z4272⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4640,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1597 91),(R (R Z7663 u88 88) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2598,Z3317⟩,⟨⟨(R u94 Z709 94),Z5750,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3666⟩,⟨⟨(R u27 Z954 27),(R Z6911 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2198 108),(R u121 Z2945 121),Z3879⟩,⟨⟨(R u91 Z1389 91),Z7192,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2382,(R Z3181 u30 30),Z4400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19400 ok19400)
