import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s40204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956119745) (lf 828755793951522858) (lf 57349)) (node (lf 34637904994347) (lf 123158389325868) (lf 34637904994347) (lf 34637904994347)) (node (lf 14295834821) (lf 8265006123018195828766) (lf 14295834821) (lf 14295834821)) (node (lf 16712016101) (lf 8707529810309797806088) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044522893318) (lf 3178809) (lf 8707908134668730171440) (lf 81605370723245044522893318)) (node (lf 16174817457) (lf 1117009268907638868) (lf 16174817457) (lf 16174817457)) (node (lf 113813078204559) (lf 9298023799943902789678) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8707800026287440527368) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 3211625) (lf 1153052355081388092) (lf 101715094446217)) (node (lf 12953526455) (lf 864793387331960848) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 9298239982621621616704) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250681444) (lf 7674638249566820237332) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282290311) (lf 109955995164688) (lf 12282290311) (lf 12282290311)) (node (lf 11732417495893667069982) (lf 6863008534118911098904) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1990887) (lf 1044951123436044330) (lf 1990887) (lf 1990887)) (node (lf 16846250171) (lf 9445669804630327558180) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 1153014971685634090) (lf 2483101701)) (node (lf 61027123585063) (lf 1135014320159031342) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259986953) (lf 819750793317302316) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473609) (lf 3375425) (lf 9445777898717966041138) (lf 3288473609)) (node (lf 12416606373) (lf 864774695634010128) (lf 12416606373) (lf 12416606373)) (node (lf 62127843385361) (lf 9150422830154240180278) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 7674584203072756809742) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627475) (lf 3441009) (lf 9445669822222513602628) (lf 12550627475)) (node (lf 12953526425) (lf 954873077803057168) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 9150666047623862812768) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 747687702123823140) (lf 2023543) (lf 2023543))) (node (node (lf 15637733513) (lf 138551552344080) (lf 15637733513) (lf 15637733513)) (node (lf 12819325087) (lf 9150449835259330035736) (lf 12819325087) (lf 12819325087)) (node (lf 7315693637) (lf 116010422599730) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609606975724) (lf 8781415882289246978086) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11208351879) (lf 3293473) (lf 8781713122063677227050) (lf 11208351879)) (node (lf 131403384971431) (lf 1008913531397734458) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 1008908577555300396) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788193594314358828) (lf 7231916385199915925512) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1243039678052057092) (lf 3359055) (lf 8560226100085774745656) (lf 1243039678052057092)) (node (lf 34638441930803) (lf 1008893184392282128) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 8707655914397899292686) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4362330129) (lf 3539321) (lf 9445804952201567518828) (lf 4362330129)) (node (lf 105015911211163) (lf 1135030259721961488) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 950352989393338382) (lf 1663131) (lf 1663131)) (node (lf 70926621122665) (lf 6789194542823244169252) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1044936280432214152) (lf 1080971123154092056) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8657575999) (lf 9298275989428408090648) (lf 8657575999) (lf 8657575999)) (node (lf 1892455) (lf 130856044576828) (lf 1892455) (lf 1892455)) (node (lf 140754267586750) (lf 1062940778772791334) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 109961364447366) (lf 3260715) (lf 936845484885508144) (lf 109961364447366)) (node (lf 62125695688749) (lf 1116999922857476160) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663173) (lf 1117024657037197356) (lf 1663173) (lf 1663173)) (node (lf 13503521126143398363182) (lf 882780298319200264) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268893319) (lf 3391835) (lf 1044942872669356092) (lf 10268893319)) (node (lf 135802505322663) (lf 837765192095219728) (lf 135802505322663) (lf 135802505322663)) (node (lf 778329) (lf 9298276008120105762874) (lf 778329) (lf 778329)) (node (lf 9445818464107209818288) (lf 9003074035555431710734) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1351717) (lf 89620801110032) (lf 1351717) (lf 1351717)) (node (lf 1423205656265465914) (lf 819738698689380376) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 17181712600) (lf 1153037514090479652) (lf 17181712600) (lf 17181712600)) (node (lf 9445854497302812360920) (lf 9445561718239270469668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128655344099490) (lf 1008913529518686238) (lf 128655344099490) (lf 128655344099490)) (node (lf 106115624272048) (lf 8264925058224903012382) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129454243913) (lf 1099005866588143720) (lf 62129454243913) (lf 62129454243913)) (node (lf 17249050865) (lf 9003074048749571244070) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 8560118005998136262698) (lf 90119)) (node (lf 26941189316623) (lf 136350381572140) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302198343) (lf 8265042151815214858270) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 7231862342004387381256) (lf 16175145161) (lf 16175145161))) (node (node (lf 113811198828687) (lf 3359035) (lf 9003074054247129382960) (lf 113811198828687)) (node (lf 11289920815357227327522) (lf 1117015865977405536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 936862535504150670) (lf 9298086850338686091310) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946225) (lf 8707908112678497615880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972861642219094152) (lf 3342697) (lf 8707746012778725933118) (lf 972861642219094152)) (node (lf 12953526455) (lf 1008908577555300368) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 8855446071655795523656) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 8707691946493453205524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 127005338427527) (lf 116561319460880) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575611) (lf 9297978751853001097240) (lf 12953575611) (lf 12953575611)) (node (lf 1925315) (lf 1153037514493132842) (lf 1925315) (lf 1925315)) (node (lf 70926889558077) (lf 8781713118765142343716) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 8707718980185845383210) (lf 4630814725)) (node (lf 97318524510375) (lf 900819991971561526) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 954858784151683116) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 765686707470549000) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 3522881) (lf 1044936275599523896) (lf 10035389090457605750792)) (node (lf 16443138213) (lf 1008889885857349648) (lf 16443138213) (lf 16443138213)) (node (lf 15101206735) (lf 8855301946572114755638) (lf 15101206735) (lf 15101206735)) (node (lf 70926083956785) (lf 747675607495917582) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 4228112399) (lf 3391859) (lf 9445804930211334963268) (lf 4228112399)) (node (lf 1531963) (lf 1135017065582231568) (lf 1531963) (lf 1531963)) (node (lf 9150593986187708924056) (lf 950350789967396872) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712130803) (lf 8707610890496253411364) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416491657) (lf 878297595049787416) (lf 12416491657) (lf 12416491657)) (node (lf 12819226783) (lf 8855337958876459368472) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1071972721737187378) (lf 6778560549) (lf 6778560549)) (node (lf 140754468897004) (lf 7674638259462424887334) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 6789203556619568693296) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 1135009371618508858) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 927847081589604396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091621) (lf 8781442887394336833544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220755) (lf 3293521) (lf 8781713129760258621496) (lf 1220755)) (node (lf 65424767508519) (lf 95660598984720) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045589) (lf 8265042167208377647162) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507057856721) (lf 1044913185855340558) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509764625) (lf 3391869) (lf 6509764625) (lf 6509764625)) (node (lf 855786745484361882) (lf 711652306961285144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 950356288330924052) (lf 8389402717) (lf 8389402717)) (node (lf 70926621024313) (lf 7674638258362913259556) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 32438747488267) (lf 107212987269150) (lf 32438747488267) (lf 32438747488267)) (node (lf 4362575921) (lf 864777994169057310) (lf 4362575921) (lf 4362575921)) (node (lf 7986798631) (lf 140746079068220) (lf 7986798631) (lf 7986798631)) (node (lf 2105473) (lf 8560145025396877279270) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5033517067) (lf 3457327) (lf 1098975073886765104) (lf 5033517067)) (node (lf 35737416605713) (lf 954873085252239432) (lf 35737416605713) (lf 35737416605713)) (node (lf 1941713) (lf 7084369475098456277038) (lf 1941713) (lf 1941713)) (node (lf 132507192058063) (lf 1071931485487333384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546503) (lf 3408225) (lf 1044949469739221052) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 954858784151683088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 8855337980866691924032) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 7010501419716539875348) (lf 7852679219) (lf 7852679219))) (node (node (lf 1315106069256880132) (lf 13086588944) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356244527) (lf 927825091356885016) (lf 35738356244527) (lf 35738356244527)) (node (lf 876645) (lf 950367284655325222) (lf 876645) (lf 876645)) (node (lf 9445854497302006923448) (lf 1044925280483246116) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 59926672416811) (lf 1116999920575774750) (lf 59926672416811) (lf 59926672416811)) (node (lf 1153027620231119024) (lf 6863008537417445982238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282196226605860044900) (lf 1099009165123027054) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018081) (lf 6789194546121779052586) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 9445561721537805353002) (lf 548875)) (node (lf 61026184060943) (lf 864786796906020910) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503843527) (lf 9150512888952648220702) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 6272640657369000624136) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375897743) (lf 3195197) (lf 8707691962986127622194) (lf 113261375897743)) (node (lf 12282388627) (lf 1135039058432458864) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 9298167915131978907694) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084202577) (lf 9445804897225986129928) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 972878684850651272) (lf 3309933) (lf 8781587032269226901566) (lf 972878684850651272)) (node (lf 16711622839) (lf 900825483422728208) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 9298239987019668127816) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028069) (lf 1062930883168141332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416508069) (lf 131952334995472) (lf 12416508069) (lf 12416508069)) (node (lf 106115691307167) (lf 8264979098121896673304) (lf 106115691307167) (lf 106115691307167)) (node (lf 1597603) (lf 950363986791481392) (lf 1597603) (lf 1597603)) (node (lf 114852675792889672658419772) (lf 6494019617145101828134) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 9445615764733333897258) (lf 2617368583)) (node (lf 105015240155303) (lf 1008913531129298998) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485861384) (lf 1135002771930857516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 8560054936911655288840) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3227973) (lf 1153022668267028536) (lf 10134659219)) (node (lf 16443187349) (lf 86864371630096) (lf 16443187349) (lf 16443187349)) (node (lf 15101206729) (lf 9298059833138968330294) (lf 15101206729) (lf 15101206729)) (node (lf 111225898279994892218925104) (lf 6789167509130851991566) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87421510402190) (lf 3342709) (lf 8781713142954398154832) (lf 87421510402190)) (node (lf 33539064422427) (lf 1117005965339246608) (lf 33539064422427) (lf 33539064422427)) (node (lf 680011) (lf 950360685572194312) (lf 680011) (lf 680011)) (node (lf 2023667) (lf 765702100633337892) (lf 2023667) (lf 2023667))) (node (node (lf 15637881009) (lf 864780748853870616) (lf 15637881009) (lf 15637881009)) (node (lf 35738356260913) (lf 8855364980474223640600) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 1062965522885083192) (lf 15638241445) (lf 15638241445)) (node (lf 17249001711) (lf 828753594928267302) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 9740205138888510980100) (lf 3211559) (lf 7010591507102250238000) (lf 9740205138888510980100)) (node (lf 7010555477762724118670) (lf 927847087293972544) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181295691) (lf 1116998268757737516) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 828737102253850632) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14295441557) (lf 3490133) (lf 882809985133166652) (lf 14295441557)) (node (lf 65425170161703) (lf 109955994976272) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974708232082422267924) (lf 8265069188806141919290) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057660081) (lf 8707718964792682594318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 303139) (lf 3506557) (lf 303139) (lf 303139)) (node (lf 1126002723126591642) (lf 7379409281792660979736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 950356289404665892) (lf 778271) (lf 778271)) (node (lf 113643491687329514818043960) (lf 9445525689442251440164) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 90068884532267570048622626) (lf 878304192522305566) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 70922862534705) (lf 1008893184392396830) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257863) (lf 1062965523690389572) (lf 15638257863) (lf 15638257863)) (node (lf 70926889525345) (lf 8707745999584586399782) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 25840603766799) (lf 3326257) (lf 8560172052492199690288) (lf 25840603766799)) (node (lf 11215908654132681342992) (lf 1135017070347386952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 61028331806735) (lf 7379535394676855488558) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507191861423) (lf 7674701293364533772296) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 3514795) (lf 1062977062656868412) (lf 1253401)) (node (lf 35737953558553) (lf 1135002771930857488) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 8855365002464456196160) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 8707610881700160389140) (lf 16443662515) (lf 16443662515))) (node (node (lf 10846928735012479320070) (lf 107214597963792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356146207) (lf 1116976278525018136) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 1098994318696153126) (lf 942187) (lf 942187)) (node (lf 2072827) (lf 1153011673150750756) (lf 2072827) (lf 2072827))) (node (node (lf 33538393350181) (lf 107214061027372) (lf 33538393350181) (lf 33538393350181)) (node (lf 1614019) (lf 7084387480700872769566) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 7231763262812585050120) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 17248821441) (lf 7674638261661448142890) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1044928579018129450) (lf 1597575)) (node (lf 34637770743823) (lf 1008913530592428078) (lf 34637770743823) (lf 34637770743823)) (node (lf 1646665) (lf 9150593953745941037086) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 7010510420318724866056) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 3162431) (lf 1153019369732145202) (lf 44531361898505)) (node (lf 16308920467) (lf 83565836697616) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412305) (lf 7084387493895012302902) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 6272631653468280750094) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 3244399) (lf 9003074061943710777406) (lf 1269907)) (node (lf 16711688377) (lf 1080969471201902608) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 9298167932724164952142) (lf 16711885013) (lf 16711885013)) (node (lf 16980549861) (lf 8781713109969049321492) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879637129) (lf 136347495456784) (lf 11879637129) (lf 11879637129)) (node (lf 105015911309471) (lf 7379562404179991855128) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852597349) (lf 1062965522348212272) (lf 7852597349) (lf 7852597349)) (node (lf 141304224768245) (lf 7231889380094826070054) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 8707908131370195288106) (lf 10134560903)) (node (lf 131404458762415) (lf 900827140340645946) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 1080963973643681836) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314408036) (lf 9445498652451324379144) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7748434236364146507923) (lf 3375433) (lf 8781505964177399201848) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 864777994168942608) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080987069898670280) (lf 8855446061760190873654) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 8707628892800135020558) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 855771350710796430) (lf 3424633) (lf 9003074085033454960744) (lf 855771350710796430)) (node (lf 94905178124558541550600218) (lf 1117009263874179088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 936823495659749384) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 8707628904894762926116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1044936280432230564) (lf 954870333587488792) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 4362592313) (lf 9150593950447406153752) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 127557509644348) (lf 16443547845) (lf 16443547845)) (node (lf 16846348479) (lf 855775192826740774) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 10268778631) (lf 3326247) (lf 9002839867066505691184) (lf 10268778631)) (node (lf 8781505959233624260750) (lf 1008913531800387648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415749) (lf 1008922871206674476) (lf 14027415749) (lf 14027415749)) (node (lf 13503521126143666995278) (lf 8560117987306438590472) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691192343) (lf 3424599) (lf 1071961172301299772) (lf 3691192343)) (node (lf 135802102669491) (lf 131948911886352) (lf 135802102669491) (lf 135802102669491)) (node (lf 972894631594852500) (lf 9150593969139103825978) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419117745) (lf 8781587005880947834894) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1351843) (lf 83565232717840) (lf 1351843) (lf 1351843)) (node (lf 68723570860077) (lf 8855148807692109463576) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537232) (lf 90166329311268) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141303956283577) (lf 8560118002699601379364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 129205167055019) (lf 900827138461597726) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691389105) (lf 6715398556030482104350) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 1071972723750453328) (lf 16577781927) (lf 16577781927)) (node (lf 70926621089857) (lf 8707800042780114944038) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 81604190059559036492267526) (lf 3277107) (lf 8707800048277673082928) (lf 81604190059559036492267526)) (node (lf 11216124835161333661712) (lf 1117005970372755534) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 100949364644900102929465358) (lf 7600923345159537033262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410057) (lf 3228003) (lf 1071986461069115452) (lf 3825410057)) (node (lf 1405158271937331224) (lf 954863182198259728) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2023623) (lf 8855446067257749012544) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 7674611227969055965204) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952352403462) (lf 105564055535632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638307647519) (lf 7379481339386699038744) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 116009885728810) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 7674728330355460833316) (lf 2056435) (lf 2056435))) (node (node (lf 11068532865974057410602) (lf 109964249595948) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 55531042054213) (lf 9297996769550045495326) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257865) (lf 6272559592575707807752) (lf 15638257865) (lf 15638257865)) (node (lf 141304224686305) (lf 9002803834970951778346) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 90117) (lf 141303419248833) (lf 7010591503803715354666) (lf 90117)) (node (lf 26941189349391) (lf 131952334995500) (lf 26941189349391) (lf 26941189349391)) (node (lf 15369576645) (lf 8855301933377975222302) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 6272631650169745866760) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3211577) (lf 8781695110963702595632) (lf 96217938911367)) (node (lf 131954281685166) (lf 1135023667417153620) (lf 131954281685166) (lf 131954281685166)) (node (lf 131405532717199) (lf 8265042160611307880494) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 8781587002582412951560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007061) (lf 3228009) (lf 1153055653616320572) (lf 119309428007061)) (node (lf 1515703) (lf 900822184887795728) (lf 1515703) (lf 1515703)) (node (lf 6510288981) (lf 9298276011418640646208) (lf 6510288981) (lf 6510288981)) (node (lf 13724918087124272316500) (lf 8707655917696434176020) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15503646887) (lf 109964249595920) (lf 15503646887) (lf 15503646887)) (node (lf 106115691405495) (lf 7084369463003828371480) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 1062965521945559082) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 8707908128071660404772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 7231979454286396899370) (lf 4630585349)) (node (lf 61026049777679) (lf 878304194132918326) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 837765192095219756) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 9445480638052814864392) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957257) (lf 3408193) (lf 855785088431390776) (lf 5435957257)) (node (lf 12416606357) (lf 900803493189845008) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192721) (lf 9297996782744185028662) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084153425) (lf 8560027918612425900046) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1269909) (lf 3457393) (lf 8707908145663846449220) (lf 1269909)) (node (lf 16711688377) (lf 1008916274136809488) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 9298240000213807661152) (lf 16711885001) (lf 16711885001)) (node (lf 8121147507) (lf 7010510435711887654948) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416589989) (lf 878288798956634136) (lf 12416589989) (lf 12416589989)) (node (lf 105015642808479) (lf 9298023787849274884120) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315693605) (lf 950367285460631602) (lf 7315693605) (lf 7315693605)) (node (lf 140754468946164) (lf 6567833615037838524454) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 9003074050948594499626) (lf 13355835527)) (node (lf 105015105904783) (lf 1080966176089964602) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443769540) (lf 1080966172666970156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091627) (lf 7674638242969750470664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1243039678253408260) (lf 3440975) (lf 8707800052675719594040) (lf 1243039678253408260)) (node (lf 31339772796967) (lf 1080950779503951888) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 9150449853951027707962) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 828740400788733966) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6509813777) (lf 3187075) (lf 9445831973799331790956) (lf 6509813777)) (node (lf 138001528610987) (lf 1117024657037197328) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 116008006680590) (lf 2056347) (lf 2056347)) (node (lf 70926621122617) (lf 792723698397610020) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1400875) (lf 1116999920173121560) (lf 1400875) (lf 1400875)) (node (lf 35738222010417) (lf 783713199668428830) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 134154579509308) (lf 7449944167) (lf 7449944167)) (node (lf 140754267521214) (lf 1071947978161750054) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 2885804043) (lf 3326251) (lf 1044931877553012784) (lf 2885804043)) (node (lf 35737416622097) (lf 1135012670153392192) (lf 35737416622097) (lf 35737416622097)) (node (lf 1941707) (lf 1135039055815114796) (lf 1941707) (lf 1941707)) (node (lf 16175194347) (lf 936823494652952584) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282175639) (lf 3440987) (lf 1062957271447273532) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 864786790262095888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 7600959383852160712768) (lf 974937) (lf 974937)) (node (lf 9445818464106941382832) (lf 9445795893325266255886) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1315075282931302404) (lf 86865915133968) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1423205656265465900) (lf 837753097467297816) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 17181712592) (lf 950352991003951142) (lf 17181712592) (lf 17181712592)) (node (lf 9445854497302812360888) (lf 855774093315112996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1053944579064422562) (lf 1080953531370700830) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1153027620231119024) (lf 8855220868584682405918) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129454227529) (lf 1071986467847127148) (lf 62129454227529) (lf 62129454227529)) (node (lf 17249050849) (lf 9445795906519405789222) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 8707691958588081111082) (lf 155655)) (node (lf 61026184060967) (lf 136352529055788) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893181639) (lf 8855337962174994251806) (lf 13893181639) (lf 13893181639)) (node (lf 16712016073) (lf 7674584199774221926408) (lf 16712016073) (lf 16712016073))) (node (node (lf 95668115988614) (lf 3391803) (lf 9445795912016963928112) (lf 95668115988614)) (node (lf 11289920813158002606098) (lf 1135030262339436640) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1071971074416656526) (lf 8265096203806836424750) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926084202601) (lf 9003056017858387312648) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 972878684850667668) (lf 3178861) (lf 9002893917958615629886) (lf 972878684850667668)) (node (lf 106115288719513) (lf 1080966172666970128) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 9150593976835685220424) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 9445561709443177447444) (lf 16712114419) (lf 16712114419))) (node (node (lf 127005875298439) (lf 123156241842192) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691372719) (lf 7084387477402337886232) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925283) (lf 950357389721616432) (lf 1925283) (lf 1925283)) (node (lf 70926889492541) (lf 9003074047650059616292) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1105927) (lf 3522833) (lf 7674728333653995716650) (lf 1105927)) (node (lf 105015240155307) (lf 900827140072210486) (lf 105015240155307) (lf 105015240155307)) (node (lf 57729796874249) (lf 1008901980485435436) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 7010528434717234380808) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3547567) (lf 1062950674377441336) (lf 1204243)) (node (lf 16443138197) (lf 1080947480969019408) (lf 16443138197) (lf 16443138197)) (node (lf 16174948559) (lf 9150449851752004452406) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184976) (lf 7674593210272011567118) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86441664369572064459407374) (lf 3178869) (lf 8707908152260916215888) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 954876376337989648) (lf 34638710399027) (lf 34638710399027)) (node (lf 778333) (lf 950352988990685192) (lf 778333) (lf 778333)) (node (lf 2040055) (lf 8781397866791225835556) (lf 2040055) (lf 2040055))) (node (node (lf 15637880997) (lf 878301993096364056) (lf 15637880997) (lf 15637880997)) (node (lf 7084410014100092207262) (lf 9150485864056349065240) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906709733) (lf 116010825252920) (lf 15906709733) (lf 15906709733)) (node (lf 17249034487) (lf 8707655927592038826022) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 1122313) (lf 3309861) (lf 801737494722134064) (lf 1122313)) (node (lf 131404458746023) (lf 1135014320964337722) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769480) (lf 954868679756480556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177957) (lf 9445525674049088651272) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 3375445) (lf 9003074058645175894072) (lf 14295408787)) (node (lf 34638307680295) (lf 100059182366736) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 8855337977568157040698) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 1062927584633257998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6510092313) (lf 3416479) (lf 6510092313) (lf 6510092313)) (node (lf 1126004372998078634) (lf 6420178589958019465240) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 116008409333780) (lf 8389369941) (lf 8389369941)) (node (lf 113643749955258445950943320) (lf 8560081973902582349860) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 58827831894059) (lf 878297595452440606) (lf 58827831894059) (lf 58827831894059)) (node (lf 70922862567473) (lf 900806791724892190) (lf 70922862567473) (lf 70922862567473)) (node (lf 6912794663) (lf 1062965523287736382) (lf 6912794663) (lf 6912794663)) (node (lf 70926889590897) (lf 8707718977986822127654) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1171471) (lf 3178801) (lf 1153018270220517424) (lf 1171471)) (node (lf 62126769446957) (lf 1008916280780783688) (lf 62126769446957) (lf 62126769446957)) (node (lf 1941701) (lf 7379517380278345973806) (lf 1941701) (lf 1941701)) (node (lf 132507192058031) (lf 1098953083654209544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 3440993) (lf 1062963868517138492) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1008901980485435408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 9150485886046581620800) (lf 1777875) (lf 1777875)) (node (lf 111830139851395719213236274) (lf 8707601874500905631764) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10773348923200854310916) (lf 107214061027344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244511) (lf 954846689523761176) (lf 35738356244511) (lf 35738356244511)) (node (lf 942181) (lf 950373881725190182) (lf 942181) (lf 942181)) (node (lf 9445854496202495295672) (lf 1062939679261163556) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33538124898341) (lf 1134996726899245086) (lf 33538124898341) (lf 33538124898341)) (node (lf 140750441873584) (lf 7084369466302363254814) (lf 140750441873584) (lf 140750441873584)) (node (lf 13282160193960349040712) (lf 6272532570977943535624) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 17249018049) (lf 792726996932493354) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 855777391849996330) (lf 77978150488493595035746308)) (node (lf 34637770743847) (lf 878307492130979886) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893165191) (lf 9298086841542593069086) (lf 13893165191) (lf 13893165191)) (node (lf 8255283307) (lf 6494001586253917896712) (lf 8255283307) (lf 8255283307))) (node (node (lf 927837191354310790) (lf 3244349) (lf 9445561725935851864114) (lf 927837191354310790)) (node (lf 16308953267) (lf 1135039060579942512) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 9150666020136072118318) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926084202545) (lf 6051198666989325418510) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269787) (lf 3342701) (lf 9002947961154144174142) (lf 1269787)) (node (lf 136901614297241) (lf 927847081589604368) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901657) (lf 9298276015816687157320) (lf 8120901657) (lf 8120901657)) (node (lf 16980582645) (lf 1153002877057728532) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532105) (lf 131948912074768) (lf 11208532105) (lf 11208532105)) (node (lf 12953575599) (lf 8855274908481676066840) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 950367285326413872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672658288700) (lf 6567806593440074252326) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 8560226092389193351210) (lf 2617434119)) (node (lf 97318524477583) (lf 1080971125167358006) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 837769590141796396) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 8707628889501600137224) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10403094675) (lf 3260741) (lf 7674701319752812838968) (lf 10403094675)) (node (lf 16443023509) (lf 783713199668314128) (lf 16443023509) (lf 16443023509)) (node (lf 16174948553) (lf 8855364996966898057270) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 765690006005432334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 104464276209814) (lf 3252619) (lf 9445795929609149972560) (lf 104464276209814)) (node (lf 67624059232299) (lf 1135020364117164048) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007691) (lf 116007604027400) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 7010528450110397169700) (lf 16577880247) (lf 16577880247))) (node (node (lf 15637815433) (lf 878307490654584856) (lf 15637815433) (lf 15637815433)) (node (lf 4362592317) (lf 8265096191712208519192) (lf 4362592317) (lf 4362592317)) (node (lf 16443613413) (lf 1071972722139840568) (lf 16443613413) (lf 16443613413)) (node (lf 17249001663) (lf 7010591501604692099110) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 9740205143286557491204) (lf 3227943) (lf 7231952435987167510576) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 927848738507571264) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695947) (lf 1135012667535654956) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 7010591485112017682440) (lf 1957999) (lf 1957999))) (node (node (lf 1745045) (lf 3539285) (lf 936853181466918972) (lf 1745045)) (node (lf 93696104730989123407855638) (lf 113254932512784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 8855364999165921312826) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419314385) (lf 7674728318260832927758) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 319523) (lf 3539325) (lf 319523) (lf 319523)) (node (lf 9224227823600260169882) (lf 7600770210677578252312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 950360687451242532) (lf 1843297) (lf 1843297)) (node (lf 113643749955258445145505848) (lf 801730897652367396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 90068884478223274941366282) (lf 864780749256523806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8657575993) (lf 1080950779504066590) (lf 8657575993) (lf 8657575993)) (node (lf 15638257831) (lf 1098994320709419076) (lf 15638257831) (lf 15638257831)) (node (lf 70926889525313) (lf 9002893904764476096550) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 43432789811215) (lf 3162419) (lf 8707746005082144538672) (lf 43432789811215)) (node (lf 11216124835161333678124) (lf 954876383787122766) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028197556239) (lf 8264979110216524578862) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943823) (lf 8560145008904202862600) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677893641) (lf 3539297) (lf 1071984262045827132) (lf 1677893641)) (node (lf 66524816023607) (lf 837769590141796368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 9150512907644345892928) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 6494019607249497178132) (lf 16577880243) (lf 16577880243))) (node (node (lf 10847144912193109418018) (lf 102265520603152) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 34638576148527) (lf 1134990677302935576) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 950356289807319082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 8560145024297365651492) (lf 16980599027) (lf 16980599027))) (node (node (lf 59926672416805) (lf 107214597963820) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630403) (lf 7379535385880762466334) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 7674485120582419595272) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751857) (lf 8560081977201117233194) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1062942977796046890) (lf 1597587)) (node (lf 61027123585067) (lf 1080959579020197934) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729259987013) (lf 9298167906335885885470) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 7231871349203642138632) (lf 7181262891) (lf 7181262891))) (node (node (lf 3288473615) (lf 3211583) (lf 8707718984583891894322) (lf 3288473615)) (node (lf 102816619585683) (lf 783709901133381648) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 7379535399074901999670) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 6789140487533087719438) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1532059) (lf 3285391) (lf 9003083069142965534782) (lf 1532059)) (node (lf 1515673) (lf 1116998268757737488) (lf 1515673) (lf 1515673)) (node (lf 14564368537) (lf 9150666037728258162766) (lf 14564368537) (lf 14564368537)) (node (lf 16980549845) (lf 6272640672762163413028) (lf 16980549845) (lf 16980549845))) (node (node (lf 15637815463) (lf 136352529055760) (lf 15637815463) (lf 15637815463)) (node (lf 12819325111) (lf 7822284261949826400280) (lf 12819325111) (lf 12819325111)) (node (lf 7047258181) (lf 1071972721602969648) (lf 7047258181) (lf 7047258181)) (node (lf 141304224768237) (lf 7674611237864660615206) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8781695107665167712298) (lf 11208302727)) (node (lf 131403519221903) (lf 927848738104918074) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 1116992771199516716) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630956) (lf 6567833598545164107784) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3424585) (lf 7674728341350577111096) (lf 1220629)) (node (lf 134152365310100) (lf 900806791724777488) (lf 134152365310100) (lf 134152365310100)) (node (lf 696403) (lf 9298276005921082507318) (lf 696403) (lf 696403)) (node (lf 141303419363561) (lf 9445498655749859262478) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080579601) (lf 3449251) (lf 9445795942803289505896) (lf 2080579601)) (node (lf 105015911276715) (lf 1135023662652096528) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 1044951121154342920) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 8781415881189735350308) (lf 2039929) (lf 2039929))) (node (node (lf 1044931881714614408) (lf 1008895936929988632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 70922862583865) (lf 9298167903037351002136) (lf 70922862583865) (lf 70922862583865)) (node (lf 16443547813) (lf 129749620514876) (lf 16443547813) (lf 16443547813)) (node (lf 16846282943) (lf 882796790993616934) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 110511187370119) (lf 3162411) (lf 9445561724836340236336) (lf 110511187370119)) (node (lf 1450033) (lf 1080969474624847936) (lf 1450033) (lf 1450033)) (node (lf 15906513099) (lf 1080987063388209196) (lf 15906513099) (lf 15906513099)) (node (lf 13503521126143666995246) (lf 8707691939896383438856) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3691241495) (lf 3473751) (lf 1098982770468175932) (lf 3691241495)) (node (lf 105015777091751) (lf 136347495268368) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109332) (lf 9298167921729048674362) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818464107210014928) (lf 9445669792535699652622) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1368227) (lf 89620398407696) (lf 1368227) (lf 1368227)) (node (lf 68723839311917) (lf 9150296712871999160344) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345441489) (lf 950373881590972452) (lf 141302345441489) (lf 141302345441489)) (node (lf 136905641238745) (lf 8707691955289546227748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102266259726498) (lf 927831144039825438) (lf 102266259726498) (lf 102266259726498)) (node (lf 141300197744825) (lf 6862972508620426952734) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 1153037517043269712) (lf 15503777959) (lf 15503777959)) (node (lf 70926620958785) (lf 9002947947960004640806) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 81605370723237347941498886) (lf 3359031) (lf 8781587024572645507120) (lf 81605370723237347941498886)) (node (lf 12953460911) (lf 1135020368882270286) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407143362735) (lf 8781532959386884407304) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 84628054252196339615170568) (lf 3260771) (lf 1099008059235991612) (lf 84628054252196339615170568)) (node (lf 1405189058732695606) (lf 1008906378532012048) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1630359) (lf 9150593972437638709312) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 8707628896098669903892) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282355879) (lf 105557613084688) (lf 12282355879) (lf 12282355879)) (node (lf 96111964126363120197550110) (lf 7600842268271616311320) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876163) (lf 950363986388828202) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 8560172045895129923620) (lf 2056427) (lf 2056427))) (node (node (lf 11068532865974057410596) (lf 113262784528428) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 11953940559313576148996) (lf 7379562407478526738462) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 6493920521460625080328) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224555201) (lf 9445525692740786323498) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 9482761497348356702400) (lf 7231952432688632627242) (lf 155653)) (node (lf 61026184060971) (lf 131948912074796) (lf 61026184060971) (lf 61026184060971)) (node (lf 15369674949) (lf 9150449838557864919070) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803273) (lf 6493992579054663139336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955783) (lf 3277113) (lf 9445777897618454413360) (lf 113810124955783)) (node (lf 1466419) (lf 1080987066810892384) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 8855337970971087274030) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084202605) (lf 9002947931467330224136) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 119309428007049) (lf 3260777) (lf 7674728344649111994430) (lf 119309428007049)) (node (lf 12416639129) (lf 927843783054671888) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 8855365006862502707272) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 9445525680646158417940) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15503515783) (lf 113262784528400) (lf 15503515783) (lf 15503515783)) (node (lf 106115691405487) (lf 7379517368183718068248) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892515) (lf 1071972721200316458) (lf 1892515) (lf 1892515)) (node (lf 70926889607277) (lf 8781695104366632828964) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 7674701312056231444522) (lf 2483200005)) (node (lf 61027123585039) (lf 864791194952532022) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535120437257) (lf 864786790262095916) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 6494019600652427411464) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 3440961) (lf 882806686598266936) (lf 44533509398537)) (node (lf 16443187379) (lf 927825091356721168) (lf 16443187379) (lf 16443187379)) (node (lf 12396716465226540187664) (lf 7379562420672666271798) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 70926084153393) (lf 8707601871202370748430) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1261716) (lf 3482023) (lf 9445777908613570691140) (lf 1261716)) (node (lf 136902151184537) (lf 1080973869248479248) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564270233) (lf 9298276029010826690656) (lf 14564270233) (lf 14564270233)) (node (lf 8121147495) (lf 7674593222366639472676) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879620745) (lf 89620398571544) (lf 11879620745) (lf 11879620745)) (node (lf 12819292335) (lf 7600959361861928157208) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1044951123972915250) (lf 7852564549) (lf 7852564549)) (node (lf 140754468946156) (lf 6789194543922755797030) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 9445795908718429044778) (lf 11208417415)) (node (lf 131404458746027) (lf 1080971125435793466) (lf 131404458746027) (lf 131404458746027)) (node (lf 7969930299079227113608) (lf 1116994970222805036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177963) (lf 8560081958509419560968) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268876947) (lf 3457359) (lf 8707908139066776682552) (lf 10268876947)) (node (lf 34638441930791) (lf 1116979577059786768) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 9298023806540972556346) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 882783596854083598) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6510092319) (lf 3219847) (lf 6510092319) (lf 6510092319)) (node (lf 102816351084699) (lf 1135039055815114768) (lf 102816351084699) (lf 102816351084699)) (node (lf 137453047988378) (lf 950373880114577422) (lf 137453047988378) (lf 137453047988378)) (node (lf 66528306077753) (lf 7010555471708161441828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 32438747504683) (lf 1135014318682636312) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362575929) (lf 819741997224263710) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 140746078969916) (lf 7047274535) (lf 7047274535)) (node (lf 140753999085758) (lf 1098969576328626214) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 5033287691) (lf 3391789) (lf 1062946276330930224) (lf 5033287691)) (node (lf 62126769446959) (lf 1135014321366990912) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906513093) (lf 1135043453861691436) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090799) (lf 1044909887320457224) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546515) (lf 3318163) (lf 1071964470836232252) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 900815587817930768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 7822320312737077985344) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 9445831922122285285390) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1315106069726666786) (lf 107212987154448) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1564735) (lf 864774695634173976) (lf 1564735) (lf 1564735)) (node (lf 140752589619408) (lf 950356289538883622) (lf 140752589619408) (lf 140752589619408)) (node (lf 9445854497302812229816) (lf 882795691481989156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26941055131685) (lf 1080971123556745246) (lf 26941055131685) (lf 26941055131685)) (node (lf 140750441922744) (lf 9150368773764572102686) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642313) (lf 1099008065611399276) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249050817) (lf 9003083055948826001446) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 8781478934883053535274) (lf 548871)) (node (lf 34637904994319) (lf 138549404860460) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503794375) (lf 9150485867354883948574) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579048063176) (lf 8560027915313891016712) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113260302033030) (lf 3522875) (lf 9445804919216218685488) (lf 113260302033030)) (node (lf 11289920815357025861650) (lf 1135030264486920288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1071970524325265550) (lf 8855446057362144362542) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913489) (lf 9445777875628221857800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822186296669536392) (lf 3195245) (lf 8560226103384309628990) (lf 7969822186296669536392)) (node (lf 136902151184567) (lf 1116994970222805008) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 9298167929425630068808) (lf 6510288921) (lf 6510288921)) (node (lf 16980549875) (lf 882786895388966932) (lf 16980549875) (lf 16980549875))) (node (node (lf 8486322024707295297670) (lf 123151745310736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 7379535382582227583000) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 950360688256548912) (lf 1990851) (lf 1990851)) (node (lf 68727329366077) (lf 9445795905419894161444) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 8560172049193664806954) (lf 1006706695)) (node (lf 97318524510351) (lf 927848737836482614) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485877828) (lf 1080959575597105196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 7231889363602151653384) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3178821) (lf 1071957873766400056) (lf 1812111379)) (node (lf 12416491669) (lf 1116976278524854288) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595529) (lf 9298023804341949300790) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225344864161882050265136) (lf 8707610878401625505806) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 105014032031887) (lf 3195253) (lf 8781695128555888640080) (lf 105014032031887)) (node (lf 34638710399019) (lf 1008919572671741968) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 950356287525617672) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 6494019616045590200356) (lf 16712130791) (lf 16712130791))) (node (node (lf 15637717129) (lf 837759151089598488) (lf 15637717129) (lf 15637717129)) (node (lf 1581121) (lf 9298059816646293913624) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 950367285863284792) (lf 16443580645) (lf 16443580645)) (node (lf 17249034479) (lf 801731997163995174) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 8707664940288851722288) (lf 40133852274697)) (node (lf 131403384938639) (lf 900825489529700416) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 1008911876090232876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980517101) (lf 801715504489578504) (lf 16980517101) (lf 16980517101))) (node (node (lf 1253525) (lf 3391829) (lf 9445795916415010439224) (lf 1253525)) (node (lf 30239992635415) (lf 102258474057744) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 9150485882748046737466) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 1071934784022216718) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6510092305) (lf 3441021) (lf 6510092305) (lf 6510092305)) (node (lf 1126004372998078618) (lf 6862900447727854010392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 1062965520469164052) (lf 794719) (lf 794719)) (node (lf 113643749955258445950943288) (lf 8707655926492527198244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 58827026554891) (lf 819744752982736926) (lf 58827026554891) (lf 58827026554891)) (node (lf 8657575997) (lf 927828389891768350) (lf 8657575997) (lf 8657575997)) (node (lf 16040927463) (lf 950373883738456132) (lf 16040927463) (lf 16040927463)) (node (lf 70926889590881) (lf 7674728331454972461094) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 17043571204107) (lf 3211569) (lf 8707718983484380266544) (lf 17043571204107)) (node (lf 62125695672337) (lf 1080973874818842696) (lf 62125695672337) (lf 62125695672337)) (node (lf 129756332376260) (lf 8264961095818015064110) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175194319) (lf 1152996279987961864) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 3473761) (lf 1071971067906097212) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1080959575597105168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 9298059838636526469184) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 8781388850795878055956) (lf 16577896691) (lf 16577896691))) (node (node (lf 1876133) (lf 100066497314832) (lf 1876133) (lf 1876133)) (node (lf 35738356211759) (lf 1008889885857513496) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 1044951123167608870) (lf 876647) (lf 876647)) (node (lf 2056315) (lf 1071946878650122276) (lf 2056315) (lf 2056315))) (node (node (lf 59926403964965) (lf 1135014319085289502) (lf 59926403964965) (lf 59926403964965)) (node (lf 565315) (lf 8855256897381701435422) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 639585917903945736) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 17248952545) (lf 7010555475006696325162) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 882798990016872490) (lf 1204359)) (node (lf 25841409253391) (lf 927837191689322542) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503777927) (lf 8265096195010743402526) (lf 15503777927) (lf 15503777927)) (node (lf 7315742795) (lf 6789149491433807593480) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973577) (lf 3277117) (lf 1044932977064640562) (lf 1140973577)) (node (lf 12550824083) (lf 1135043458626453624) (lf 12550824083) (lf 12550824083)) (node (lf 44535523123217) (lf 9298239972726016966702) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 8707529813608332689422) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3959676955) (lf 3162479) (lf 8707908142365311565886) (lf 3959676955)) (node (lf 1581241) (lf 954868679756480528) (lf 1581241) (lf 1581241)) (node (lf 15101272277) (lf 8855446074954330406990) (lf 15101272277) (lf 15101272277)) (node (lf 16712114405) (lf 8707718968091217477652) (lf 16712114405) (lf 16712114405))) (node (node (lf 15637733541) (lf 131954482479120) (lf 15637733541) (lf 15637733541)) (node (lf 12953575583) (lf 9150422813661565763608) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 950373882396278832) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672121417788) (lf 6789167522324991524902) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 8707800044979138199594) (lf 4765048839)) (node (lf 131403519221927) (lf 864793393975787578) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 864791188308672556) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722662957) (lf 8781415865796572561416) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12013707411) (lf 3293509) (lf 8560145035292481929272) (lf 12013707411)) (node (lf 101167016476820) (lf 819741997224149008) (lf 101167016476820) (lf 101167016476820)) (node (lf 16175079633) (lf 9150512902146787754038) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 7674611224670521081870) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 104464276209806) (lf 3375481) (lf 9445804936808404729936) (lf 104464276209806)) (node (lf 34638576115755) (lf 1008922871206674448) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 936823494854443016) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 7674611236765148987428) (lf 2023655) (lf 2023655))) (node (node (lf 15637880969) (lf 900827138058944536) (lf 15637880969) (lf 15637880969)) (node (lf 70922862583869) (lf 8855392002071987912728) (lf 70922862583869) (lf 70922862583869)) (node (lf 15906676933) (lf 116011630624828) (lf 15906676933) (lf 15906676933)) (node (lf 17248936127) (lf 7674674288259443916838) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 9740205143287027277830) (lf 3260711) (lf 8707691961886615994416) (lf 9740205143287027277830)) (node (lf 8781442908838841073806) (lf 954870336271843392) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 1008916274136809516) (lf 1925323) (lf 1925323)) (node (lf 62129856700463) (lf 7231952413996934955016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 3359063) (lf 1044939574134423612) (lf 1237015)) (node (lf 105015777091763) (lf 116553870049296) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 9298086856935755857978) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314353) (lf 8560226076996030562318) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 352291) (lf 3383707) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 7822131139562495524888) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838173) (lf 90165524004900) (lf 8657838173) (lf 8657838173)) (node (lf 113643749955257345633878072) (lf 828752495416639524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 90068884532266470469812234) (lf 878307491057238046) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8657575985) (lf 1116979577059901470) (lf 8657575985) (lf 8657575985)) (node (lf 16040911047) (lf 1044951125986181200) (lf 16040911047) (lf 16040911047)) (node (lf 70926889394241) (lf 9445615762534310641702) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 43433863553039) (lf 3195187) (lf 9445615768031868780592) (lf 43433863553039)) (node (lf 11216124826914795126800) (lf 1008919579315667022) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100949364644900102929465414) (lf 8855274920576303972398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 8707718961494147710984) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410069) (lf 3162467) (lf 1099005860212703292) (lf 3825410069)) (node (lf 66524279136281) (lf 864791188308672528) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 9298086860234290741312) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 6789167512429386874900) (lf 16846315699) (lf 16846315699))) (node (node (lf 10847144907794593103878) (lf 102259078152208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 34638576148511) (lf 6862972505321892069400) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 950357389318963242) (lf 1892581) (lf 1892581)) (node (lf 16980599019) (lf 8707718976887310499876) (lf 16980599019) (lf 16980599019))) (node (node (lf 59927477755949) (lf 107214866432044) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663171) (lf 8264979101420431556638) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 8559928836122088685576) (lf 16175145191) (lf 16175145191)) (node (lf 141304224751841) (lf 8707655929791062081578) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 106663500726406) (lf 3227913) (lf 1071950177185005610) (lf 106663500726406)) (node (lf 61026049810447) (lf 1116988376039227438) (lf 61026049810447) (lf 61026049810447)) (node (lf 40136939708425) (lf 9150666011339979096094) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 7674593206973476683784) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957263) (lf 3277119) (lf 7674728338052042227762) (lf 5435957263)) (node (lf 133603213631667) (lf 819738698689216528) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192777) (lf 8264979114614571089974) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 738668408241160206) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671579283) (lf 3342703) (lf 8707800059272789360708) (lf 10671579283)) (node (lf 2039993) (lf 1135012667535654928) (lf 2039993) (lf 2039993)) (node (lf 15101272265) (lf 9298276019115222040654) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 6494001601647080685604) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416508041) (lf 138549404860432) (lf 12416508041) (lf 12416508041)) (node (lf 105015911243935) (lf 8265006119719660945432) (lf 105015911243935) (lf 105015911243935)) (node (lf 7047258149) (lf 1098994319367241776) (lf 7047258149) (lf 7047258149)) (node (lf 139105067245805) (lf 8560054953404329705510) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 9003056036550084984874) (lf 13355786375)) (node (lf 105015105904807) (lf 954870335869190202) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107668971721) (lf 864793387331960876) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429734148749317144620) (lf 6789194527430081380360) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1243006692703223812) (lf 3457353) (lf 8707746009480191049784) (lf 1243006692703223812)) (node (lf 134152767963284) (lf 927828389891653648) (lf 134152767963284) (lf 134152767963284)) (node (lf 680003) (lf 7822284280641524072506) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 792711603769704462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4362330137) (lf 3473785) (lf 9445804950002544263272) (lf 4362330137)) (node (lf 105015911276699) (lf 1080987063388209168) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728667) (lf 1062965519663857672) (lf 1728667) (lf 1728667)) (node (lf 70926621139049) (lf 9002776810074652622884) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 1044936279761125512) (lf 1008913529116033048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 4362592305) (lf 9150666008041444212760) (lf 4362592305) (lf 4362592305)) (node (lf 15369543845) (lf 129756532932668) (lf 15369543845) (lf 15369543845)) (node (lf 16577847487) (lf 936839987327369254) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13490004103) (lf 3195179) (lf 855780690384879664) (lf 13490004103)) (node (lf 35737416622125) (lf 1080971125838446656) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712331) (lf 1117015860944044076) (lf 1712331) (lf 1712331)) (node (lf 110620845065368920025317422) (lf 9002839845076273135624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 3490135) (lf 1153025966801928252) (lf 10268893331)) (node (lf 105015642841255) (lf 138546786959376) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 9150666026733141884986) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107210014896) (lf 9003056021156922195982) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1400995) (lf 83567380201488) (lf 1400995) (lf 1400995)) (node (lf 1423172670715281452) (lf 9297870665461944008728) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 140752589619408) (lf 1044951123033391140) (lf 140752589619408) (lf 140752589619408)) (node (lf 141303956185273) (lf 8781478931584518651940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1053944579064422562) (lf 927848736225869854) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 141300197744817) (lf 7084333437505344225310) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 1062977069569114216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70926084087873) (lf 8707908129171172032550) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 81605370723245044590043146) (lf 3408183) (lf 9002947953457562779696) (lf 81605370723245044590043146)) (node (lf 16174686383) (lf 1008922877850550356) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 8855301942174068244526) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 9002893888271801679880) (lf 16040714415) (lf 16040714415))) (node (node (lf 101715094462613) (lf 3342691) (lf 1153051255569743932) (lf 101715094462613)) (node (lf 1405189058262908952) (lf 1080963973643681808) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 2023575) (lf 9298167925027583557696) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 6789194534027151147028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745419399) (lf 107215269134352) (lf 11745419399) (lf 11745419399)) (node (lf 11732417495893935570990) (lf 8264925054926368129048) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1876131) (lf 950367284923760682) (lf 1876131) (lf 1876131)) (node (lf 2056379) (lf 8560226089090658467876) (lf 2056379) (lf 2056379))) (node (node (lf 1433647) (lf 116561319460908) (lf 1433647) (lf 1433647)) (node (lf 97926681115941660810297348) (lf 7600923336363444011038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388489) (lf 666607515668217864) (lf 132506789388489) (lf 132506789388489)) (node (lf 141303956250849) (lf 801734196187250730) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 7674674290458467172394) (lf 286725)) (node (lf 34637904994343) (lf 131954482479148) (lf 34637904994343) (lf 34637904994343)) (node (lf 1026937276696404162) (lf 9298023791147809767454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16712081641) (lf 738665109706276872) (lf 16712081641) (lf 16712081641))) (node (node (lf 113811198697607) (lf 3309881) (lf 8781713125362212110384) (lf 113811198697607)) (node (lf 11289668611578869858322) (lf 1080987068958376032) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1071971074416656582) (lf 9150512897748741242926) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946257) (lf 9445669789237164769288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 828746454143238280) (lf 3309929) (lf 8560172060188781084734) (lf 828746454143238280)) (node (lf 16711622839) (lf 954865381221548048) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 8265096218100487585864) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250566740) (lf 828743699323617300) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 127005875364007) (lf 116559171977232) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405471) (lf 8855256894083166552088) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990891) (lf 1098994318964588586) (lf 1990891) (lf 1990891)) (node (lf 70926889558125) (lf 9445777891021384646692) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 8560145027595900534826) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 878307492667850806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166948361) (lf 900815587817930796) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 6789167505832317108232) (lf 16040943819) (lf 16040943819))) (node (node (lf 5436219409) (lf 3506497) (lf 936849882932019256) (lf 5436219409)) (node (lf 12013838485) (lf 954846689523597328) (lf 12013838485) (lf 12013838485)) (node (lf 14027448521) (lf 7600923349557583544374) (lf 14027448521) (lf 14027448521)) (node (lf 62129454063665) (lf 6272640660667535507470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 3506545) (lf 9445795923012080205892) (lf 1302559)) (node (lf 16711622809) (lf 1117002666804314128) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 9298276037806919712880) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 8560036937906308562980) (lf 8121147447) (lf 8121147447))) (node (node (lf 15637815461) (lf 107212584615960) (lf 15637815461) (lf 15637815461)) (node (lf 12819292319) (lf 8265042148516679974936) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 1062965522482430002) (lf 7852564517) (lf 7852564517)) (node (lf 139105000128748) (lf 792724797909237798) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 9445831937515448074282) (lf 13356032135)) (node (lf 131403384971407) (lf 1116999922454822970) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 900825483422728236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484331) (lf 8707655911099364409352) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268876947) (lf 3490127) (lf 9445777902016500924472) (lf 10268876947)) (node (lf 31339772698647) (lf 1134993975837704208) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 7600959380553625829434) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 936826793187835918) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 4362280977) (lf 3375485) (lf 4362280977) (lf 4362280977)) (node (lf 138001260109995) (lf 1135043453861691408) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 950352989795991572) (lf 6510321749) (lf 6510321749)) (node (lf 70926621024345) (lf 7231916400593078714404) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 58827831877675) (lf 89620801224734) (lf 58827831877675) (lf 58827831877675)) (node (lf 70922862567481) (lf 837756396002181150) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449927719) (lf 140751649374268) (lf 7449927719) (lf 7449927719)) (node (lf 137455464202430) (lf 1153012772662378534) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 2885902347) (lf 3457325) (lf 1071953475719888944) (lf 2885902347)) (node (lf 62125695688721) (lf 927851487487967304) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712325) (lf 6863008546213539004462) (lf 1712325) (lf 1712325)) (node (lf 16175194343) (lf 1062924286098374664) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 3375457) (lf 1153029265336860732) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 927837185984806928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 8265042170506912530496) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 738671706776043540) (lf 1990771) (lf 1990771))) (node (node (lf 10773348923200854310916) (lf 10939105296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356244535) (lf 900803493190008856) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 116009617293350) (lf 843877) (lf 843877)) (node (lf 9187586568371679461560) (lf 936838887815741476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33538393350187) (lf 1116982328389730334) (lf 33538393350187) (lf 33538393350187)) (node (lf 140750441922736) (lf 9297942726354516951070) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751488355205487820872) (lf 1153051261139943532) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17249018097) (lf 6567833617236861780010) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 9002839863767970807850) (lf 155659)) (node (lf 61027123601455) (lf 138551552344108) (lf 61027123601455) (lf 61027123601455)) (node (lf 13490512007) (lf 8855364983772758523934) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 8707601867903835865096) (lf 1925227) (lf 1925227))) (node (node (lf 113261375774854) (lf 3178813) (lf 9445831940813982957616) (lf 113261375774854)) (node (lf 12550856883) (lf 1117024662070427760) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 9150593962542034059310) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 9445795890026731372552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667656) (lf 3244397) (lf 8707800055974254477374) (lf 972878684850667656)) (node (lf 12416639129) (lf 1135009369000722448) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9150666034429723279432) (lf 8120901705) (lf 8120901705)) (node (lf 16443662549) (lf 1044916484390223892) (lf 16443662549) (lf 16443662549))) (node (node (lf 11879637157) (lf 123158389325840) (lf 11879637157) (lf 11879637157)) (node (lf 12953575607) (lf 7822257240352062128152) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 116010288382000) (lf 1990819) (lf 1990819)) (node (lf 114852675792889672658419804) (lf 9445804912619148918820) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 8707746001783609655338) (lf 2617319431)) (node (lf 131403519221931) (lf 1008906383028650038) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877768) (lf 1116988373152940076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 7674611221371986198536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3195205) (lf 1098979471933276216) (lf 3422724115)) (node (lf 16443187365) (lf 1134990677302771728) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353743) (lf 7822320307239519846454) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991730552880) (lf 6494019603950962294798) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 105014031999119) (lf 3277173) (lf 9445777915210640457808) (lf 105014031999119)) (node (lf 33539064487979) (lf 1080977167783411728) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 950357387037261832) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 6789167521225479897124) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416589961) (lf 878304192119652376) (lf 12416589961) (lf 12416589961)) (node (lf 35738356260921) (lf 8265069170114444247064) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 1044951124375568440) (lf 15638241477) (lf 15638241477)) (node (lf 17249034431) (lf 8707664934791293583398) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 9739988966106397196292) (lf 3162407) (lf 828759092486406192) (lf 9739988966106397196292)) (node (lf 131404458745999) (lf 900827140743299136) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 1080969471201902636) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7674647250169005228040) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295441557) (lf 3424597) (lf 9445831945212029468728) (lf 14295441557)) (node (lf 34638307581975) (lf 105557411594256) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 9298059835337991585850) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 1152999578522845198) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1297089473536000016) (lf 3473789) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1126004372998013082) (lf 7084261376612771282968) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 950352990869733412) (lf 778319) (lf 778319)) (node (lf 113643749955258445950812216) (lf 8781442902787499622436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 90067113590792198824411146) (lf 878301993499017246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362543153) (lf 954849988058644510) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 1044951125180874820) (lf 16577798375) (lf 16577798375)) (node (lf 70926889590849) (lf 8560172046994641551398) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 17043571204103) (lf 3244337) (lf 7674728336952530599984) (lf 17043571204103)) (node (lf 62126769446929) (lf 1117002671837872200) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 7084387489496965791790) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7231979435594699227144) (lf 16175194287) (lf 16175194287))) (node (node (lf 6715326495144419672198) (lf 3490145) (lf 1153035862406725692) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1116988373152940048) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 8265069192104676802624) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 747678906030800916) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368103) (lf 100060054863888) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 1080947480969183256) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 1062965521677123622) (lf 942183) (lf 942183)) (node (lf 8389615675) (lf 1098968476816998436) (lf 8389615675) (lf 8389615675))) (node (node (lf 59927477723179) (lf 95668450738220) (lf 59927477723179) (lf 59927477723179)) (node (lf 581699) (lf 9150404802561591132190) (lf 581699) (lf 581699)) (node (lf 13282196226605860044872) (lf 7010402333927667777544) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 17248952513) (lf 7231916403891613597738) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 936842186350624810) (lf 1335431)) (node (lf 61026049810471) (lf 1008901984982138926) (lf 61026049810471) (lf 61026049810471)) (node (lf 8486430125394151096454) (lf 8855446048566051340318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 747672308961034248) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 3326269) (lf 1062947375842558002) (lf 26939175854089)) (node (lf 16308986035) (lf 711652306021711888) (lf 16308986035) (lf 16308986035)) (node (lf 62128917192783) (lf 9298276001523035996206) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 6125057700878335901710) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1302683) (lf 3211631) (lf 8781713133058793504830) (lf 1302683)) (node (lf 12953526425) (lf 1008911876090232848) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 9150593980134220103758) (lf 14564368585) (lf 14564368585)) (node (lf 16712114389) (lf 9445777882225291624468) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416589991) (lf 136350381572112) (lf 12416589991) (lf 12416589991)) (node (lf 105015911309487) (lf 9297996766251510611992) (lf 105015911309487) (lf 105015911309487)) (node (lf 7315726437) (lf 1044951123838697520) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792886373586534460) (lf 765703200144965670) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 9445669807928862441514) (lf 9597689991)) (node (lf 105015240155279) (lf 878307492936286266) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 1008906378532012076) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 9002776794681489833992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 3342661) (lf 8707718987882426777656) (lf 12013756563)) (node (lf 134152768077988) (lf 837756396002066448) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353737) (lf 9298086854736732602422) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 8560054940210190172174) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 104464276177038) (lf 3408249) (lf 8781713156148537688168) (lf 104464276177038)) (node (lf 94905178124558541550665754) (lf 1080980466318344208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608356753915930) (lf 950373879711924232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023607) (lf 8560054952304818077732) (lf 2023607) (lf 2023607))) (node (node (lf 828759099600830600) (lf 927848735823216664) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 35738356228145) (lf 8855446045267516456984) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676901) (lf 116012436029500) (lf 15906676901) (lf 15906676901)) (node (lf 16846348527) (lf 8707691956389057855526) (lf 16846348527) (lf 16846348527)))) (node (node (node (lf 9740205143287027277828) (lf 3309863) (lf 8781478938181588418608) (lf 9740205143287027277828)) (node (lf 8781505959783715618958) (lf 1008911880586788928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772278987) (lf 1008919572671741996) (lf 15772278987) (lf 15772278987)) (node (lf 61030076637231) (lf 7674674271766769500168) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 2080579607) (lf 3408215) (lf 1062953972912341052) (lf 2080579607)) (node (lf 101717107957927) (lf 123151745122320) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 8855446063959214129210) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132506789224625) (lf 8707800029585975410702) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 417827) (lf 10939293712) (lf 417827) (lf 417827)) (node (lf 68723839311931) (lf 8264852997332330070040) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 116009483075620) (lf 8657838161) (lf 8657838161)) (node (lf 141303956283625) (lf 7010591500505180471332) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 90068884532267569981440010) (lf 900809546275553310) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 96718788228421268288241712) (lf 1134993975837818910) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 1062965524495695952) (lf 16040911015) (lf 16040911015)) (node (lf 70926621089889) (lf 8560226090190170095654) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 43433863667727) (lf 3227955) (lf 8560226095687728234544) (lf 43433863667727)) (node (lf 11216124835161333678096) (lf 1080977173353726030) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100948774286038799349235726) (lf 7379562416274619760686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 7674728314962298044424) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 3195235) (lf 1153049056546455612) (lf 31337759285257)) (node (lf 66524816023577) (lf 900819985864507408) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 8855392024062220468288) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 765693304540315668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144912192639614982) (lf 107214866432016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 34638576082975) (lf 7084333434206809341976) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 950360687853895722) (lf 1925349) (lf 1925349)) (node (lf 16980598971) (lf 8781505953182282924068) (lf 16980598971) (lf 16980598971))) (node (node (lf 59927477723173) (lf 107215269134380) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613893) (lf 9150422816960100646942) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 8707502788712033533960) (lf 16712016103) (lf 16712016103)) (node (lf 141304224751809) (lf 8781442906086034505770) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1409359877) (lf 3260681) (lf 1098971775351881770) (lf 1409359877)) (node (lf 34637770711055) (lf 1135002774548742190) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874311) (lf 9298239963929923944478) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 3350935) (lf 8707908135768241799218) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 837753097467133968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 8855274924974350483510) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084186161) (lf 7010501416418004992014) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12550660251) (lf 3408241) (lf 9002947964452679057476) (lf 12550660251)) (node (lf 16711622809) (lf 927851479636181008) (lf 16711622809) (lf 16711622809)) (node (lf 16711950553) (lf 9298276022413756923988) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 6789149506826970382372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15637880999) (lf 138546787147792) (lf 15637880999) (lf 15637880999)) (node (lf 12819325103) (lf 8855301930079440338968) (lf 12819325103) (lf 12819325103)) (node (lf 7852630117) (lf 1153037514895786032) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719085) (lf 8707628905994274553894) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 9445777894319919530026) (lf 10134610055)) (node (lf 96218744414351) (lf 1008908582051905594) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 927843783054671916) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429788191944845590572) (lf 792708305234821128) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981044251920580612) (lf 3490121) (lf 9445615772429915291704) (lf 10182981044251920580612)) (node (lf 1499191) (lf 954849988058529808) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 8265006138411358617658) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 7674638246268285353998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6509813785) (lf 3506553) (lf 9445831971600308535400) (lf 6509813785)) (node (lf 138001528610995) (lf 1117015860944044048) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056395) (lf 1098994316682887176) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 9445498667844487168036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1044936280432230536) (lf 1080953530968047640) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 70922862583857) (lf 9298239960631389061144) (lf 70922862583857) (lf 70922862583857)) (node (lf 9003074085041038983332) (lf 129749620613180) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140754267586798) (lf 1044926379994873894) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 13490135177) (lf 3244331) (lf 882802288551755824) (lf 13490135177)) (node (lf 26941189365777) (lf 1116998271643877440) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906463941) (lf 1135030259721961516) (lf 15906463941) (lf 15906463941)) (node (lf 13503521126143666798638) (lf 855758700152324104) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10671562903) (lf 3359067) (lf 936856480001851452) (lf 10671562903)) (node (lf 135802505322675) (lf 819750793317302288) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098995421161226388) (lf 9298239979323086733370) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8892402629997261095088) (lf 9445777878926756741134) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1466531) (lf 107212584452112) (lf 1466531) (lf 1466531)) (node (lf 11658900736126696767532) (lf 783709901133545496) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101264080) (lf 1062965521542905892) (lf 15101264080) (lf 15101264080)) (node (lf 141303956054201) (lf 9002839860469435924516) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 128654538793122) (lf 954870333990141982) (lf 128654538793122) (lf 128654538793122)) (node (lf 141300197695665) (lf 7379481342685233922078) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1071984268823871592) (lf 1908841) (lf 1908841)) (node (lf 17249050873) (lf 9445777892120896274470) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 81605370723245044590043142) (lf 3424567) (lf 9445669811227397324848) (lf 81605370723245044590043142)) (node (lf 132504104607919) (lf 1080980471888609364) (lf 132504104607919) (lf 132504104607919)) (node (lf 131405666967695) (lf 9150449847353957941294) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855513644349823500462) (lf 8560226073697495678984) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101715094462601) (lf 3178857) (lf 1099009158747635772) (lf 101715094462601)) (node (lf 1405189058732695576) (lf 1135007169977434128) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1108004269683425430) (lf 9150666030031676768320) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 66528306045013) (lf 792714902304587796) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15503581351) (lf 109962102112272) (lf 15503581351) (lf 15503581351)) (node (lf 11732417495893935505438) (lf 8855220865286147522584) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1925351) (lf 950373881993625642) (lf 1925351) (lf 1925351)) (node (lf 16846315707) (lf 8707800041680603316260) (lf 16846315707) (lf 16846315707))) (node (node (lf 26941189349415) (lf 123156241842220) (lf 26941189349415) (lf 26941189349415)) (node (lf 11953940565910645915652) (lf 7822284265248361283614) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 7674512142180183867400) (lf 16175145189) (lf 16175145189)) (node (lf 141303956250817) (lf 8707664936990316838954) (lf 141303956250817) (lf 141303956250817)))))))
set_option maxRecDepth 524288 in
private def p40204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0e481d481270bf47428e1d2376068c72b81590456069c1548e7f1c9e0b0c6ff8e4f015e17140a98d3703be076c2c4862d0c520ca41a08e83050e21d4404885102e61134111802b1be6007405c84fb025e121c049519da33a398a8d5d14b0179467617e8e851c3a054c8dd8dff0346395c0ac919d238e38bc0d382a91cfe393c2e280af05860cbc1438875101221448d091ab1be60eb48e251ab85fa3a141548e4f065e38740a981a31cae0b0c8dd8dff015e0a1c43a880910a2069c73f85c523921d2474383dd238a46aa8cec1a31cae056436586cf1cfe3a1c8ce87492392471c71751c985fa3a1470e8153237637fc0d18e570552393c05782c3065e0a1c17d8873128622028e3c6230456077a482c2a91c9d0bf670e82fd120a069c73f49058346395c1628e711cc6054c2e289050f061e343c48e811d0e16dc1ee86cf0ca2183c30e86231d0638bc10b91c51be6018c8d08851101221740eb835903a5471611b8282920b068c72b87450b3246ec6ff85c5120a17b420c8e7b0e0e24bc40788b30bd246ec6ff91c51cee0fb401383fea38b068c72b82c51ce247142358e80a38b1a5c34191bd9d0e1ed47414e7b898e132c73b8cb587e216f420349058346395c3a28599058a39c48de8e4f237637fc0ac89011012243449687070e02132c2b88e771cc611ac740863f0c7207bc3418e2f1d060cec115834a88bf188c0f042fd9c3a46ec6ff81a31cae069c73f85990e8a171422f84c7099639dc1f885bd080e10642f68905101e221417e445f9c3a069c73f85c50346395c3a28599237a393c37c8153237637fc0ac8d371cf639dc1f885bd238e17a42f68419080e136c27684ef0a32145422f82fb1102220c4038809109e20bc22680010016471222fc6811cc60fc470e8e7f0b8a395c3a285990df2054c1d6919d075e201473887830f5e1ed438387a71d061774495845f22ba201c2438293109e32d432a8172a38f054c47f8901100e2024427882f089a00048e34e7b834e39fc2e281a31cae1d142cc8153237637fc0138e7b0d0217a447f8901100e2024427882f089a471e00580c09cf746ec6ff802707ee0fb40d38e7f0b8a068c72b87450b32054c8e38807109e05cc17e8883101222bc49683fd1cf61c1a17ec2fd1cad39ee3c18e7b1d021e347314e7b8b6e194430e86231cf5471e1f68599115a0ffa8e2d14b017d470e4a1885aa37b068c72b82c302a61ba48dd8dff015e0a2c43988071102069c73f874505fb452c17e51bb8346395c8de8e810b6e063c0d382a70566387473f8e631c9e3a140a985c50586166437491bb0f061e2474386cf0ca218743118e831c5e085c19781730512470642891bf928a21d28dec2a70566398c7278e850f1a167c8ddc6e902ae068c72b818f034e387473f82c30e8a1c044958807109e21cc22691b980160a2a8dac525089522c649988b0839b08ac0ed41c98b8a085c0e68e8303921a0436186b91d0e3a0431e890d101224042f487490e82395c8d9c2af1d0907261098e7103fa00240aa8283075a0f641ee8e571d0e1d240e4844d109e201c44082fa8393084c73881fd05060f7474383d903920afc8da8e4f236e3a0434b91b2a36f34dc2358e77054e0aa46ff84df2296041c74284cb16d546ce2cb86170386055431e890b121a243c40388091016216c480884703aa0744001806303fa37cc8d98e1d231e084c73885c50bd24514705828303460f7472b87491d0d46d60fe82c31cae0f6414151b383fa056c020818d0bae3a0c8a282051c16063c72151b1921e46be4998846a35b18b40f051aba34237ca47cc80b11f215ca8d4ce83234f18a40ef51a58b8617a28d1c5150abd46860aa8031042a05d241cc9551071467e60e8b4300e6346a8cece631d0e0f1c72b51978e82465a8cdc02f0b8a05d273ec3ed00520ffc1fd8e7d0846132c6ff519995462c4409e8aba9cfb3a142118e7ca32f1a5c3c38d26a32b06fc0db85b10c1922f637885ad0e3d20d618a83ea902b24e449d88a49027079c1978c2289cf24f449f8813102a22f441a842f09ce03ea8c9c93d2323249445e518f9c3a390c0ff8e2e9cf7463c10b8e83084639ea8c7ce2f084638b28c6c26f04c62dfa8c5c26704be313a8c4c51f0ffa15828c3c4a9230b114c2445183822e04c221cc15302a2055478d4433887210cc27f518186760a7c2c381e2a2ff18ac0ef517d86a245ee3c0877f0b2511362e28176888f1134276844696a707f40388b528c4f189c3128544a2f314940864b53969601d45a95177823200728bac525021d233647485f1929623322f7c5f10ace17ba8b9c94b11d145c60ac815b037945be27f87ab0a891ee627f87b90a89231e40a88c6a2db0c6c068810ca2d7102c22984a7091145a63be87c2a2cf114c23651658e6e1df43e38247069d0d2e31481e28223076c0ef811b0c5618b42a24107822213c408343498696150c1a451638c2e18ea8b0c24d0319457e2d6860ca2bb191c3278592a2b7047c099515980be11228abc51305ea1d3a8aac68d0d0e43c28a8d15122a630640a08b3ea2a705140a68ac4a2a3301467d8143163545368a68c0519f604fc5d0514da29a306409e8bb889c312ec270852b099d453e08b8132a29b052c0a28b5aa29737fc07a8e56a2933a0c74086891c85451e0aa821b065a07428a2c15102cd) (ReplayFast.packedGroup 6 0x1c72182c3058a393c1548e631d0a0f0c8f8801b0532164c30e8e810f1a479434f91bca3e7201c4478362a37b46f473851f1801a024c8c78e570ace15b470e85c71d06398c72183c3058a39c47178155000e47c4403885b03a6018c6f9824f0f6a0fac61251f18126395c0df85b11c3a0b0c7278e6305523a1415f888f11fe024c72183c3000e05641ae836306521e3414f8e810b0e46928efce83049e37ca037c32900dd46e60068093231e38747178155000e15b42b785c503a639fc42e885f035620244058e5710a221dc16191b902e146ce4aa8934a353217c8ec91a09873186474148138f1a3a021b0c00d1c5e024c72182a11cc6204c727400d8126390c0068e5706c220b61e18e6286c30d84738882d1c3a08f40ca80070126390c0ac920b03b6077c31186291d061b7c6278c2d0706084473d8df2905b0d84738800d1cae001c0498e4302b220b41618e4f06760aa473191df1d0a076c0f082450c1e188c4f9ce812292167c3c691e4905b054c1b08e71001a395c00380931c8627cc0fe8245048637cc416884f100e21ac44782730d0246cc8a449f386c239c400380931c8605640ed81df0c523a0c1058c25070630821b0c00d1cae024c721815923e2201c42783611c3a054c10382c5240e05cc2e391a886c327cc1b080070126390c0ac920b1872480c0bd91f2a417065473f80931c86056434d868f1d023a0c311824103bd480e616817b18710d860ca8e7f13e60d940b6800d1cae001c0498e430582393c1548e631d0a1d141b08e810d361e346278c6118c61fdc1f14e7b847e01040ef857f031927ce8f88807109e480c340836502da003472b80070126390c0ac81e103be0ca40fe920704e63874436886f032a05f40bd824102fe20244058e7f0dbe224448189f30582393c1548e631d0a0d7c2cc91a493e727cc00e8593052a39ea901c00d1cae024c72186230c523a0c36f820f032a38740a982c50b8e05ca8f8c0070126390c0ac886b23e21a0413981fd23e7083c8d451f1911e21ac00380931c8646cc8f886291d0645241078272a3e3223c003815903c20ca41ae8e62a36705b40ac862303c219443c1800706520d7c7314e7b8b1a1dfc00e8a0582420d3244dc15305860a22416c1fd240e00c47388e7b02e900364168629001920b60c88e1d02a606ac73f80070126390c741868f055e0a847318e851c9e1664374800d0c463a0436f878d140a47c2006c00d065205640f0400d801a47ca407c5b70ca10036006806e901b24cc449406f832238740a982af055a3a146ff86e9015e0a32006c1911c3a06ac73f85c510ea202442880130126390c0ac800d041646a2006c00d236501b6097808a801b064470e8875101221440a981ab1cfe17140ba800d002621e440788fb02b2166437485730c1e077a009c15303fa05cc0ba82cb006239c41218df2800f024c72180070b6e3a040fa8e62800f024c72181591cc6079c0fa8e2f1d02188c0f081df065207f42358e77000e0fb44168e8505660abc1548dff1cae393c1e18157015e480c70e8195047a08fc1208e7f1ce237cc74182c10d1e0a1c439887510f2201c404880f10d6226c406827706f601b40378012a407055c0fe82c3050e21d44048851240e05cc7388e7b8b8e0914741482d9cc6024c72181f51d02079c717862302b2078419481df03fa11ac73b800706c2395c0c881ab05420ab470e84471c9e37fc0a98e7b10590d8669b862302b2078419481df06c2201c42788732406393c1a38345052a0cec73892071c3a05f400e920987ea1512903c1fd02a60b140b981710b8e00c474182471be5481634785e8a407055c374920305110d860498e430786188c2358e770b4a05640f08329111e23fc8d28360800f00040028007004e37fc15982a7055a3a147278e570b4a1ba4146887310ea201c40488ff125621448d287010e8a39fc0ca8e1d058605c28d2c7830f12194474386810d6a1b1c7418e7f0e8a4692901c2c1058639c411e8e1ca40346b40f091ff8c5615128fed1cd04ed47ee04d8df2a3f3132c8fbc46b1ced47d61f685a509960ffa416c6e9015e0304146882d106f250c4394817902e20da8f9c2a11c9d47c630885c30c7615cc485894311e947be1258e70a3db010c27f51eb8ef21bda8f4c8b323cf246c49751e58c7609cc8f1c90d23c3251443651df83fa024c721815904160d2c74151dd8ae621444a288f69227204448951db9286213a1e5c6810d6a0f2c13951d99016214a47ec573102223f22eac3f3008612142ea8416a3af185c0e851d58d4a474e3da8e86a3a3187c3108544a39f38bc721918f04020b7473851cd909e250c43551cb8b2600740c58593003a1ce48ddc0ed05d50f2e1e58e86a33b251442e4093831e024a17ec32d1cc5024e0498e628393084c8ce8e2e8127024c73882fd1d0a07241958904839307248dd8e2ea393203c43c51c782360d328ddce1d0346395c0498e71058a0bf47428153237637fc0ac81a7055239fc72785c5015e0a1c43a880910a205cc8cec1fd044246a20e4c1a31cae024c7388e1d058a0bf47428153237637fc109832d034e0aa473f8e4f0b8a02bc0b991c1050d024e17e8e85233a398c74080931c5e07bc30b8e1d02a646ec6ff81a31cae069c1548e7f1c9e17142cb80af05860cbc143887510ee2024405885110be)) (q (ReplayFast.packedGroup 6 0x1bc40c68e85005601040cf85a71be639fc18a806302ca398c42188451286251442d882511ea21b40e980931022185c1968e831d0239c41e583ab0cfe049c23780809027057c16b876b03c638bc037829f002a398c0c68331033e17042eb88431cfe3a0c4a1868f0c32245432d476b82be15fc2c3818d002a0a7a264c033099205f440944c99c8600cc16b806f02be001c70581510afe175c2e982e11d0639fc3b5868f0b3a38bc0b28e630e0a210c73889430492216c6f980630991204e721803305ae01bc0cf876b1c5e20264048e62902318642e191f09013001c70581e505ae057c19888431286216c26480631be645841248e831ce2201e30c91468ed739fc721803305ae01bc0038e0b048208f47418e710d1e398c0f8870586620ec442291e104e513260038e0b03e205440e980930c320cb48f78e8280df07f40af84c9031a0054020829f1be6161c101806e899307f42bf85d703c63a0c1028e2e8067390c0af8e1d006607f48c7820b040e3a0c73886290676078a019ce430066250c4218e630663001c70581f106620a947424333800e382c01491f6866305442d381648067387472182ef050a057c0038e0b02a2213c42d82a3054a37fc7318e85004a07c40b188471266243c3b588091c5e0d84199832d066239c440380330f123a1c3da8e830b8e18648f24033800e382c0a8802502c6212448d892f0b4e34e469a881103a615b42b8861b02e605d4380870500661c9c26482d30a6e21f44a588e09023001c70585a702a200240ba856f101747e43824807800e382c2d38e4303e23a043c69163100e1a7c8e94809800e382c0a88e431cc607c40128163108e24cc48785a703c218a43118813100f3a0474191490c77184431d476b800e382c0a88e4303e237fc0128163108e24cc4498e1d06520d8417e8e2e86c3216c42781d1039e15b4004817485fb0ca419d8e7107620d72170c0071c160794146c1e11c5d072e423893311260d72049c15103ca073a037c1e31c5d003e28b84fe801b05442ce816a800f0bf403781911cae003471780931c86001c0e5820106c239c48e78e6307860b82003ce63001a38bc17e86171d0216dc30c8e830c1e15c42b4806f032a39fc0c88e57000e024c72183c30ed639c4196800f04e60f2c35286511d0e1e0c3cf835f1d0a225c3a28701102224c2007c00d1c5e024c721806f0322395c1e1876b1ce20cb417e86171d0216dc30785710ad20554003886b10da21bc40388091016216c43988911206073c1af91a5001e3a1414689048ed701bc0068e2f05fa186474186171d0215b42b481951cfe064472b80070126390c12591d5185a09cc35a886f1d0e202c3a489030bd10bf603781951cfe064472b80931c8646f42e18e831cc60f0c4fa82fd055239c44fb82dd06520d8444747638ec613bc3b551bda37a398a8f8c1d3002215ca8dec06f032a39fc0c88e57000e024c72183c313ea0aa474285990e8a0bf473882dd06c2223c19489f71d061a3c13985e9237321bc8dbc933120527de03782dd06c2064472b81951cfe3a143a280070126390c0ac824b0bae3094617818d002a0a7c37991d50ec61ffc616436180de003471780931c8605641b042fd801a38bc0498e4304020bf444749f58126390c03781911cae0f0c0068e2f1c9e0cbc447820105c239c2447c16d0126390c03781911cae0f0c0ca8e7f001a38bc0aa800703a2216c403886b111e09cc1af86810d1e1a6c3c18e831d0227ce30e865085c305b403781951cfe064472b800d1c5e001c0498e4302b207f410282031d0637cc2eb8041031a0b844f98c3d071a2f1c4fb8c4313ea1b943ff8803188a31043a2813f1d0a2d8c159810693eb001c4fa806f0bae05b40ca8e7f0322395c0ac861d0d6a164c7438749188a1c2c3b149f780de003471780931c860814741819523aa39fa4f9c38313ee45f4416c12100390d8610282031d0637cc2eb804122c101be41682a11c9e27cc42f880b10ee20b40068093231e46dc0378360a36f38740068e2f02aa024c8c7882d035639fc2e289f310ba20244288173059639c48d08df310b6201c43580071c86093c741868f04e60f2473149f39c3a20b40d58e7f0b8a0034049918f1c5e001c4f9832f1cc527ce0aa81d1039e15c4004800f02ea4704146482d801a024c8c78e1d1c5e05540038e57237220b472782c302e62144404885d10ea398c197889b0ae20742416c00d1c5e055470e8093231e46e472b882d1ce20b140b9885110122174427880711fe223c72183b7037e16c400382a905fa398c74281d123ae0d7c2b4860f234a3a02416c0931cae390c41691b9001a024c8c78e1d1c5e001c73182a91d0a27cc74086170f1a47cc8f249f3812606fc2d889f30c3a1acc32887bb0f6a1e8a4f9c093001a463c72b91bd000e398c1548e85236e27ca8f2c155109e216c0ba800903a527ce0068e2f1d061864003809313e6390a8dec093105a390a8dcce63237a024c70e85c71d0615b472b800d231e38bc0aa80071c860f0c8dc81d103a60bf400480631ce205c46f9824f109e30946108807071a21ac4408bc304e204ec17c51b98126390c72b83c3237a3874006918f1c5e055442d885d100e2024440885105f205c400491b91c9e0a9c8a551bd82b2024c0df85b11c3a171c74185c10ada159c72b800d231e) (q (ReplayFast.packedGroup 6 0x58c421894310b6075474182050c3207420eac0071c1607247218e2f03ca058c421894302a207540fe824b06c238720eac0071c1607247218e2f03ca058c421894310b634dc0ea86170e0a3a02405c0331cae1a0435a86b31d0e39fc3a485e883ab072472180071c1638bc0f2815f02a207540e88063231e473c8e9428d8456188c0ee41c982be202c0e4828d1cc507260af81c9101607347178e6302c6210c4a1885b039221cc11c8c39237921ce4398e8102c621144a288831086250c0e4815f125e34e4741861913ea387416e8041126134e640581c90c3a1ae414183ad07ba3a1c69c82bf23aa47c61ca808aa3ab057c00a829f0af21bd437887a30ca124be4398e811016058c421894310b607240af80071c1605446f980631122387416e892f1cfa3a0c2eb86b9031a19fc0238463091146f60038e0b02a207f411b81d300c637ca439c617000e382c2d18163108e24cc48788431286216c0e481510c7e18f43c586811d0e0f748e28df300c6074c0fe8282901707240038e0b06520cec7178e6303d6058c4218847128624cc42d890f101621cc74085a30c2e18fc31e878b0d023a1c1ee828290e7072419e833f10e5224e31181de8393224c0e480071c1634dc08d8e6303ee07ac7408e2f187b0d1c38248099012213a4fbc1fd0452073c71741c983920eb4449832913ed2036406884693ef398c198c1cb02c50bf607882fe844b1cac27f41c991260ca4738815f000e382c0a882251c5e0bf470e81c923aa0d8217ec2251c5e224c19480071c1605440cd8e7f0b3a0bf40fe823506623a0a17ec0071c1639fc2ce82251c5e224c14783291ce2057c0038e0b02a227dc0c685d71d06186410d82fc93ef39c40198e57008237cc10c8c25075e398a112c8931ce200cc72b815f068e398c1d7816310860a3c4a18c35109e0b1444b8e1d184a469c74187c7044a17648de48939ce200cc72b815f1cc60ebc14681631086250c4278893187a0cb4717889703b5224e0af828d02c6211c499889323e238bc19689f6a3e309ec8f7c15f03b5479611d8282a3ab250c4218162a3a7175c8decdf3235701040c6428d800e0a3470551a58e561d9a8b1c3b905f1452e30c89f4a28f3a0c6f98e7d8c32087403181d292630634020803302c6212448d88310b0624c40af801c82c7001c705815102c52246018821502a239f40ba85670ada05944488d349cfb0544427885112862514421885d02ca15a469a416382ca058c2d183331d01225648d88949a7300cc72b82fb05f21d0c8a582ab1d0934d6031821503a527de0198e57078a0d724fac21713e924c605580b5126127d62e391e49263001c7058dff004a46aa497c60f000e382c0a881d503a60cb40fe8e7105ba1daa482c15102c5240e291860b0ecd23860a8822102e5225e114822b1c3a481c738488f8b661e8a404c943108605a20e7c0071c1607ac0a88807039e3a0c031823b1be513262b681788067001c705888f1d0200cc049c1f71cc500ce0038e0b1012223c74080071c160a9474285a701260ca40a8816b108e24cc44980331c5e0cec7318e710f1a0ecc1af4033908e24cc48788431286216c4478e81000e382c1528e850b4e024c194803302a2475c0fe84c91ce20f6473182830f1a1a048b14891a386210a447c093111e046c439488f812600cc0038e0b02a2187c1a38777067e398c7178e7105460a940f58dff1d0a00942d3816b1086212c4a188e510b622d44038e830d72001c7058e850b4e19442da85ab1cee39f473f48739a6e1c12409c8e5116920468ed88429017001c705815103fa08e461c81d0901300941518dfe8e0b118c2a24703881a112a264c213032e387216ac4610a89024e0af80071c16398c049828d83d607dc717845f1d01024e0038e0b054a3a142d382a31bfe0094731803302be05440b588431286213c42d8093051a0a7c15f82d505ae39c470e84c91c5e07840ed81c90c5208b47418df30b8e1b9e01881788993084c19681d1039e15b40048178851b001c70581510b4e00940b58849123620c40af80ab016e030469b92011c5e001c70581510b4e00940b588471266243c0038e0b0b4e47e4740878d0c2e18fa049c0071c1605441528e850b4e0a8c6ff802502d6211c499890f1cc600cc0af85790b0e13240d88e7f0e823a1c049828d1d021b9c3c186508dcf057c1518dff1cc60a9474285870dce0a3474080071c1605442d3802502d6212448d892f10150a360038e0b02a2169c012816b108e24cc487878d0c7e185c1464093800e382c2d386810d861b3c049463b881e0072264c6e7000e382c0a885a7004a05ac424891b125e1c04381878d09960f2e8fb8e8081273a0c740878d0c7502061f684cb07f900ce721803301020ca426481fd0e0a38bc0498809000e382c2eb85d31d0639fc2ce83ca8e0b390c0198081099207f40038e0b048208f47418e711cc607c4382868f033e39fa264c32905ae057c0038e0b012606340cf85d71cfe3a0c2ce868f079638bc19d8e631ce207c410787048797001c705815103ca0814198c61905fb0b840e840938652001c70580411be6398c1988843108e250c499885b11260bf4717820300c6024a17ec0071c1607c417e42e190be24cc4238164810300cc16b8e4302be001c705815100de13243b582e103c638bc40985810dce) (ReplayFast.packedGroup 6 0x393e3bd87790b25387626191ea9bff08748334d398efa0e843e34d37897e136a26bc40109ad30e62d5865093ef12fc26b48ef91e223ba4fac3a9126319bc3e242e18bf60b82497c23505d5238633a86790b25225e38587150b251c463f3872b0e121c443b88896919f1c2c38a8890916b1dbc1ab8792912f1efc448c6630cce164a43cc527021521de1c680eb026521d629382728c0b148c3028768889b147c22648618eee217632687a490b70334092475987ce1d641f04853819e0492427c1d90b25202e062801c9013147c403c7e90ac11dae205844a8dcf252c4a444c9919e1e4c49d894c889b20042b043cb9276233a1ccc39901d6456a1d8c77d0e561fac1c487c08403147c100436181be042a199c5cd0f7d0cc68b9894885c31cac2f985930ef6198c3df427381c6042a120c7090e22164a100c7f50ac1078647788f1127d073e071873705cd072e06f915a82cf00a40b341c9880213620b5c241234d05a60288163909e250c40c40938bb6176427f406f8efa004e39b87c0800b001c70580051c8609cc0b180131ce200147218e630762072c0098e71002205ac727403382ba0782002c0131ce207f40088e4f000e382c0a8806f1d0a169c3748033066a38bc1168229045e37cc70e8e8300620b2c2e38179109e21444a18945108621d4145800502d100ce0088e4f00de3a1437480071c16004c73881fd02a2072471780331c3a08cc0498df300c6075c42f893310ee0a2416081971cad00ce0e48e2f0022393c0378e850dd2001c70580131ce207f40a882cb051221e448d885510c2073c6f9823b1d0618642e38032839f018c01884c903ad07260088e4f00de3a1437480071c16004c73881fd02a208b4114822f1be6387474182cb0062171c14491c102f101be0038e0b039201bc2d485a3079507260098e7103fa004472780071c1605442b680931c3a0b2c0e48e83045e08ec7178df3066a00c40bc8851128a21740e78e628393183c30c8e2f02ba072419481e0839307f40038e0b02a2024c70e856d0022393c0098e7105961864717822d1be600c40bc8851128a21d42b88288812708a411a8c391c5d01be0098e710022393c03780930596387411a8e830b86066c73f4093802639c40fe80111c9e001c705815101263a0c1178235047638bc70e8df3066a00c403181d710be24cc4298170812715bc0098e7103fa004472780071c1605442e38e1d045208cc7178df3066a018c0eb885f126621dc144406f83923a04049806f1d05024e0098e7103fa004472780071c1605441178235047638bc70e8df304020b2c018885f23b205e2037c1c91d02004c73881fd0022393c0038e0b00de2514422885d10ea0804717809302d70cac7314093800e382c04980111c9e004c73882291c3a0b2c0038e0b02a20a1c002816a8403054419a81ed23ad01be42880131ce2001c705806f1cfe06c472b887303363872037c85103923a040038e0b0402395c731806f004a0ac46ff4201802639c40fe80111c9e001c7058151112e38bc19a81ed05c2475a0f1c15102d1075642989331232196a037c0131ce2004472780071c16054403781eb1c5e08b41148df31c3a00c416588090899072619980131ce207f40088e4f000e382c0a88e6300de07ac717822d045237cc70e8031059620240bc406f8022393c0038e0b002639c419581fd02a205ac4218943109e216c0e889f71c5e387411682cb0dce37ca019c1790012075a009c0071c1605440098e1d046208f412582491c8638bc7418df303ca0d8473e4013800e382c0098e2f00de3a040f6803280df01bc019c013006638ba037c0131c5e001c70581e51c8608dc11c8df31d06171c8d0884f1286210c0038e0b02a20ccc0b485a923ed004e0088e4f000e382c11582451c863a0c2e38013109e250c421827302c500ce0b188431286001c705914b1122477a008c007039200cc0db81d50662058c42289451202210c4a1885b0392390c019815f000e382c0a880111ce20b7403788070ed608040f18df31c5e018c73e81d31d0615a42b686170bae3a040c6880b008e461433f4807802239c419881631086250c42d80071c16054411e824b0492451c7174201908e0702008c0331cae001c0e48e4303aa004415f806f076e0cc40b18845128a21b4138815f0402070442391fa8663072472180071c1609ce0f88e628403072472181d500220afc03780331cae0edc0b18843108a250c4a2885b10da09cc13882011c5e0cc46f9824d1d06201c73143318392026c721420183aa07240af824108be4522008c0331cae072472183b703aa001c705815f02a208040fe80111c5e090422f8e812292168c0f9827306620592008c20103fa00cc72b81c91c860edc0038e0b03ca058c42188451096250c4a288e510b6220c43688b505f609cc138873b002209348fd40118d02390c0038e0b03ca054474191490c321a3c0e98e7f000600442e985ab0c1a10642358e770b520fea44cc463090d08060e48e4311c238bc10080331cae0edc0038e0b03ca058c422894510da09c444182f91086250c44c813b070123860ea91ee8663478442241d58066395c0038e0b0392390c19481d51ce20edc73181f1066121ce16285c711c1211e2e991aa86c3217c499884702c5075619480071c160724721815106760cfc19e8e2f03ca)))) (q (q (ReplayFast.packedGroup 6 0x45c629926d22ae04cc1d38c34a58317c496052c9891e2b3c25184a1189a4b0c62352c7810a460a962c4fd02654b0e28e855ea583152c26792bf8176049295ec2b102494aee39b83a70f8d4ae601b8060a56f0e8495ac77d0f814ace462883ea563494c2a252af88924ab627c8768a557193442e92610a7e4aa6203846ca54f1ccc14986f6921b313c56787e30ee21574277851d0f82311c1d484a112194a962749191085d4a8e28a855ca54318442cb85eb0c7a23ec480529f868e151294ec77d0a894a6e2d6915f250f160438f40e781ce4a1a947d2010f7d49b627880eb24da4a3a94cc40908ed4a5e2f4918591be2402612c5e5230924365678c250506243483f52958b661942949c4550a8924e60768938a523147c3fa855ca51f455c61a492788ea1aac463c8c7124d4a36069871ea517039400e52898e6e4582943c2910171496e3f18562a47f114c24351d78fda313a466c5470f9a1bf42a688cd099d474e26d8c4aa377039405c51a78c4e19fa8c5c7710f8546063eb91d28023004400382b69cf71f8c73d516d82f60baa8b0c181237534d669a874a9cf71cdc8fb4d3589ca10b24aac7710f7d252e153819505d1252614782e2928b05ec1714943807a13fa49dc5b30b6a1d8427c84429273039c00e49338fce496a496c5491291139e28884e68223057408842e18fce0b82494c15f23012496256923e82cf16a40b3491d82ba39ea146c15d0519246e0a98d34922b05748d3490d84c6462a478c15523ad22ae28d916c82e3054c0b8455982b64582145c15705150a260ab8288850f055c143417582a605d20bcc15302f105ce0a9817283a705540e941d182aa07420ebc15503ad0fee1f683fa87fb0fb41fe43ff87da0ffa268c4bb09a105960a8816488ef153c23b44cf8976133a266c4bb099915362a6855882571544095447b8a9e11ea23ac54f08e911e62a78478911b22ac44648dd91e2237245fc8f1117d2076499881c91bf251446f4909928a24b2457c945115d20be4a2882e908b251442248fb928a2432433c92510cd236649d88d891ef24ec49c46eb92961baa432c94b10c9236e4aa88da91132554444489f913e2472472c89f121122de44f88b691932394464484191ca2102414c8e5105120864728820913b246c44e488592362212418c91b1061238e4a188e291eb250c48a482592862092375c9290dd515ce47d857291c723d42b948df91ee15ca29bc8e30a6d236e46f853689d3236c27448d991b213a246ec8dd09d1235e46b84e8a50b17140bbc15302ed473e2a691ce89af145c26b5283822e4a0606f8132a2af1c9c8ab524d8a4e493243ac31310e947d601391f4908f056c423416b82ba05aa8bfc15d22fd0d2e0ae834a880f0fc420346f789861bda05cc4c5017106360ad818c83b705740ed44df897e137a26cc4bf09b1137625f84dc882f0fcc20b41dd82ba07720efc15d03bd382e0038e0a853f057c14f52598a3a4962917c771245d48861c792209c3b1cc470e445f82ba117a8d6c15d235949fe00e880b01ba042293ec51d0ac149ee3e4918ea4f31fb42b152778ef61de433382e1112e1d8a93ac72b0ed1136e28c84bf01a61c5c26d52738f9249c63899266a4df047c1ce8134a4db1bf462584bf24d71be406984da86671cd419952698ee2492a933c7710f4549963868890a4c7190c90052618c921c643d4525f89fa042a445c40b09fd20ee445883a9243132c6ce48bb924222ea92ec8d112a1496e3b287690e160b8292cc4b10abd495e27d844a9293142c3e68948a4ab12a4236494992921e4a90fc9370e9546ce182921e902b20541eb48c1a3662302929c7750ee6164a928c5430f4d493e49d88baa49b1cbc1898768a4970e9c0095249a46e22e2923c409085d491649c892192762482921c7df24831cac3b25231873648c291fc40b1d0548f6250907691a323c4468523b8a421582415c8ab105548e6021808ea46f2554460489382ba224a26bc4bf09ad072625f81c892472494491523589e213f43b252338c9a1e82918c28f039d48be3ef922d8e561f028b2c73722ca34e20e5c3a1039521a64928868839f0c140e749498e9e0b961728948a4531b9c45151658efa0e6c08f9229069e45948d35215a42a1d3a915c0c9003948a6075811f0271489e2298544a44b179421652238cde20128fdc4bf01a647ea172c94b126d0b8e17184fd05c946168c2874aa4431cdc90e521f819e038c28d810aa43b1f948fb521b89761bf4267406f873601ba90cc521237b038c18291bca42f11fc04852158be224da909c117242303ac1d3813290fb0b4c19b887d1117252c445520f8a42483a43dc95510f5483e3f88560a41b19d4900520b819a481e08d8124a407045c42d48d592aa235427452018e621cd42c951fb8a36136a8fcc51d0ab922a645588a8918b249446251f78ee21f028f9c317020d47be18b83eaa3d71fec2b051e18742456a8efc7e30ac1475628791d38bca1d4a14ed17b053921de08b8876a39f142424e8558909f130c2a2429d872e0d341a7829d109d4706293876509fa46f6066810aa3571dcc3d1518f8a3e15828c2c4e5085d45ce4428573123623ea8a5c38722b545262a187a290ff24ec43f51478e5a1ca42c940cb81960072742c7770f453a0e33684869cff0e5473ec7c10a8604ca73bc395229d) (q (ReplayFast.packedGroup 6 0xc49d753b1848e077a9d7c5c5239b082413a91cd02e94eb62b3856d0c794eae02893a9916e208a976d2ed26e119a63348411090d4e9e21d93a58b5e101a9d1c5ab0b661d829d0c509092215329cfc0b300394e76284939b8a92153269ac50f0bca34d29ccc22f03bd4e5e06784d8a72b10643064f4b9e9640647b481e520c53d2e7a581e703e23cda7a5cf4b03d63fca9c9c41907f54e4632787a4a71f0af49c6c0b5053d4e2e3f2937ea71340fc0f58f86993b327465053878fca4e163b887a4a7072a242f28a6aa703005c00c9200a6ff0c541f24f459e8a4dfc7ba81f51ec54dfe0f881f321ad3d167a2906d03ee41729bec6970b2e18e29bdca8714d6124c53a5347a68e0cd41959018a68f43541979026a65f12a42ae4c9fa65e4d1c0a4813f156d327664f8c9c946728c43eb8a32a6f308bc1a5537780b2007264fc7d7193d15662eb8558a6eb14542b0531b8c124c6a042c085003946168c285eaa6e7056c0ac81baa6e3160c2c4867ea6ab12ac9aa45318a6211d29b7c83f118a20f42a88073081223642988476a6db19f48b4536b8c12112a9b4c17f0bb94d9e25c81c98a2e07229b2c7ef26c70e541f353618b5606ea9afc0e526b204da9aed2010f894d6e8a780e526b303a400e53578ede1e4a9aac66d08a61b8c24385f50bfe13e497a53539c9e48363e0920d0f854d46256934f8cda1b8a9a6c1e30bd62394426534b8a7e11b29a4c11f02694d1e5a68143153d039608e80e502654d1656783faa37704748dd514b81ca452a9a1c11702494d062f58051267f2084483533d85020f9a945c0e925154cee3f88561267313bc2788e7e91bb23743a95337872a1f02959c66f0db94a962a7840925492fe6044813492832fe45cb813b161d232e03b8833a56604aa40bc149158d1386393932289a3076c01982470ef61f1a210c1e503e607c480d441b83d607b483240fb8976106c46588d30be2235440b893701f610843a8441b89761384268933701f620cc40b88d51282106a99bc41d0852235449a8750a66b12241278486a6672edc9948c16a62316b4988533182aa07940b3480d83d607c47fd436382ca20341b1532f97ea2e4409d8b08a65304ec59e4bb997724ca2996d08f01363b92995c8ef0a9907863a781e10a992ee660c8b5b02862ee260cc14902763062994caad158a04fc59f5327869a45fc1a45325895e158a991c50723231bf42a59190a64309ec1f3531f8a86049298ed19d10d94c6e20584ad08954b9e08d92e6a633244c31e53178dfa1d3a93bc72b0f8249dc3e253158ba60632989c7130ec54c462d587a8a61f114c044848ca61b188c40752b3a56611ea985c671261312ac245521da4ce1f943b887a50b66046c1c49169069e487430e815d09ea482490053078b761c7a982c315037d0c26184828107c54c0e1c493018cde45a220dc41b0ea14bfe3ff8604a5fb17dc92952fb8c021d8a97cc3930cfa1f1297bc5cd1c9d4bd672787be98971f5c62552f38bf2180c2c952678fca499a978c5b325df18742c952ed87261f02975c7eb24814ba608d828f25cf1df41a64c538c161da2628c1d9069d313e3e58c5e98971f446324c49a28a2b3e45b884c927f1f242b04431959e24fc3e4923b0861311e3038762986b19dc3398592927f10c449f80cf08622b3c49f85212346119c26c493f88622b3c290893f0ac12f2629091de96cb1dbc46d493f88622b3c29091df16ca312c6298acf24b2311c21885210abe12a462484090a9e12d46278505097648649738c351792036c3f48c510dfa1794393874b11bb237449f52e781be254e18d810a911b22344a952e58636041a971c77d0f8d4b8627c844aa5bf102c243526380b203840844d3591ee493c69a46498c92498a96ec4ef09fa042296dc5b9080d4b662938607064e1da296bc13925ab020c00e455980821562968d28323060ea404747118e224b42969d25102494b4632687f3259f1dc43d052cda2ee049293ac527063e24ca8ebc7770f4d459e2559166989b1f9c93a49338e5624ca567cb65159e3134092811723ad490e29383270e26490a964c7df0ee24b0639587bea4ff11ec04b86aea4f318042c9526d88a61232935c0df230549a627e810ea493033449e51d782862f228e9c0e124fd2d960668430927b0c7c08347f9807606e2286c3f70df227da22dc7e324d110c6218850d08b624f43fc890d896a158a286cb650a1a144c626820118a1116e218893d0402314462792c9159e2d948e98c47009a179409d8bc908b61f242b0856309de13c425487710f7e460c624865300d61024486445b927a2d94567813b08b62f22486c42f249211ea22dc11708621f8c8ef8771121a13ac2a2845b0f49474e218851d23bd464690a84ce927b2b3c5b28149189910c65678b6502923134218848f2592475c2b1443196ca10c428892c1188d10c62188b65159e05246268807896a49e2218cacf16ca05246268c4f100e312c25f85150ac21f249608c47009a474c62885e524d649b449e919108620fdc965c0d309b1474e40391d2a5832b3c5b2814924b23132403cc4f16ca2b3c09d8bc9022e05246268c53100e147c62887cb2581201e5678b65029231342b087c902762f2408b8c5325962b3c5b28149100e313292ed25d0f1d4b2e62892c18dfa49b49608936a4db2d94567813b1792) (ReplayFast.packedGroup 6 0x19bc3f087bea94f04640af829f0b1a45da3a6c145029a2b1a2b9c5730282053460a4573957e051459a4057a39215ca02ac0550002015a271c74d09c61d525b2c11516c94976283925ca2db0e9439b80e3061e45b24e7c2bd056a1bc414f49cd939a273c00e54a586d60dbc57949eb93d627b400e54a381c2016c08454a180be4b924a9c0cd12a5527e2b084ef2939456e1ce915aa93b1dc41d487c0a45748ac092549b823652660698124a92f0d5413583d6a92b1be4a47549396ba0504557549189da157aa47c51501a634da1d1c0eb0746453aa46ca9902822d22a45c26906aa0f5aa44c0e9016200725abcb5728af05048c0c14515512d5e5ab814d152d14262849180927716ac49d54218646515a20dc1e50835507e2a39420a73316e4a0f52e98c524e620b3c39b25d105460a88166839b05740e654878a2a13628f5c52123d5521614b8e1ca907473c24e88ed0d63248c3585425851e05b4a1254818e6a1cc472788910f85003e25f800ea42b1bf490a84cca8fb0af415a86f10e3d51e608f8130a5970fc49655475a8ea1f543e68a60a8eb29943ed8a94844b13041f98527044951a638987a8a81f40d483c81e721d54cae99589508993140c2a586fd0f9a132426749fb8c1a4e0c89c4875819a21d24fcd2ed07e216342bd844d28ea4bb44fc89a10276483c4e249f993f627e4770c7f124f927ee226899b0276483c4e149f9889a15ec2c1860d024e0064a40808d28f251a4a3e89f913f6503c03986371306179489c49fb94ce27ec2f28637227127e67708edd0c6e17944fc5481a8d249561f883f524a951fe2f287f1227d51f61f894770b1a006c37e8989027626e40669219062e481ca3dc29f057151e64ca813b241e2702a3bc51513ed51d6a38871ea8e70fc4a38c515259551be37e913ea8db0c9439587eb277151ae1f89396a8d315ec2c492ed0ca1519e282850f1501497637e925ca8c7034c38d92d2a5db1f94976512da25641dc344912ca8b3069415e52eda8860fd42c4858d003616441f985830af6006409392ed247647bc066831704b604949039463020e0f942a1945900961e94a15863108d2069415a829f237a0e2c280852501161834244946702864dec9c1912ea8cf266c4c1898528cb179445d52eda8c251942b191eb09de12a49765461a8c2263c09d89bca8cb518c32687a905625142a31c1250a862172a30c13f0286257aa2fc5430f494bb63b892ed0f7d51764e185e513694e0e9c18a86a8b70fc41f98525089151664ca8143150d515e1408607037d0d061a08544a8ab1ddc3d25453862a51428acc52507e20fcc3049158a8a30a041f5544f86460faaa26c3f50982512e08d87770a89512682f8ec5040640529cbc51b272d511e3b8944587ea1304a20c1170a8950f61fa83f31d0550ae3e48593146650ac3e887dd287a51049388a60a883164ca2094438e26499aa20d38b072a27a4a1fc143133550f654a8a650e5650f42788527138a04fc73f89eca87b0c6439584c100360fcc00c84ff0ed250e418c83e507d60e3c07780cd287706cc0835439872a0f92a1bc52709820fcc39780e309fd50d60a1897ca857164c5198a890f9250ac52c87d324e22a32a17c0df09fd50ae2c9942b14662a2418c87c900360f94a16c3b1071e0a7aa15c59314662a241d8859314662a24a15942d0726164c5208a3315120c643e48a1903ba28040e2942f0e2650ce15b9431834e1d8aa17c681151a19441ac8637203550b618c87c907c950ae2c98a3315120c64a0e4a3387ea0fcc00c87d90fae1f2c52c8a8d27160e541c989e1143250b4a158a330caa29d4045848ca85b1f5c3ec8a590f962a349c5839314320e544f08653146601c44c74a338fae1f6452c87cb151a4e2c1c48a41072a278408a8681244228cc06d839314320d943e4812b107e21a4a1683eb0fae1f6418a8a58a85b096c11381c5140150ae1fa83f300d601dc2468a74a853278409d898ea84f07b40199000a84b0b8c0c08183105a45ec1a648bb8926491c45d86b0a8471f9c96054218a06153292ec54b24ba133aa0fc4d5080d49e61cf92b48f2f17dc93c47918b9a18942c9452f8f2214bc3cb48cd8a1623329d8c629276150763e483eaa83704fc0a18a98a8330524558541791260e1422f541582862a82a09c66b0cca164a510c359193d287e50f8a210b255046153834c982701d4609540f92d201cc4e4540d82be05741a851cd806247328cdc1532335502e0be8048a81320440f15407855a0492a02c15d0066162400e5403833e1b7aa00c13d17a14ffe09e814516d94ff647a88fea7f7208442553f9855e1e8a9fbc471165d4fd61c583e0a7e700ec01b82548ad715ac14553f18c2e074a9f7ccfd0286301a63ccc7900e62b8a9f6c6110c794fae068871ea7d31d5c38f53e790224f5a9f2c5a70dd21c029f1c02f27994f863748288a7bf0b140b953dd805e05da9edc68f27b3170c2f553d78062088c9e653d5862a06e29e9c31507c11bae37588d6a7a346bc0b253cf81f2013a9e6c5c702e94f2e3a28bb8a7930c0c8b653c7806217140ba53c5855e0ba240ec81d10dd4f0e0ba85eb2783239442c53bf806e02329dec2a702494ece0318203276609c29ddc2b302494ee62938768a76f08fc0ef53b580424512023c047008212228d8d1b10c794ece98e81d2a75f))) (q (ReplayFast.packedGroup 6 0x331e8ef84ef29912d963f08771246510b6216919323a9220644082f8959b0e7c8b4497f8b6a16cc4fb447b881201dc32a847a8d63124c20480770d61256628982f50e4e2372446c7c10f7e19bc1d5487d8afe19423a5c74b093a1244669474b998e125c6654339822a1dbc1bb81c506b218dc19c888d0f291c962c586508d630ddc32a88328c370d643ca44cf8e1e4a9a1fcc03700390cde2839316839f0cdc1fc8521039e050439d920b0abe123ca529259096a133c30d872705e6036c358872307ae2284452887b11ee0b4c142872523aa25fc4c183f68e4b26444ca83f68e470d5c1ad8acc8d63033429084b524b2096c18d895324c654b406e801d132a09ac4b4461b95962bf457b8af906b609ac31b85e50dfa1ac429744cf8a42157c233939687f30cdc0e7814502822bec4c7898b0e4e0bcc1b780db24162c2408a83570ede21f414283f7819a0c6c083805922ee52c400e4337839e515c09e8141075a049c54e9577100e0bcc1b79259155646642f28337102a0d6ca46433784d652320e7c3372432051419b91b302820eb439d81270ae6152c37e923116122b5c08a836b06ae1dbc45a89471112073c19c81c515d50cdea2b82bf027a05041d6812712ba25640b39259100e2a7c8cc8aab022a0dac1ab876f0a1e1794abb83f7154e12ec2a588b5128e25444a6888916ca234447b8339066e186c26784cd0e9602bc1fc87250e46015c14543f7a34651c424783f7291a34d431b894d0a5d55de37c86fd291e2a9aa2bc13d28ad52d6209918682430484a5a476d8eda098c1328b448edb2bc41378c94839f0e9491181cf0eda0a1419b4c89991201cc57854c582f65312abac6fd1169488e39b83a52445319e1b88c66aae71c3c37b44b5896a157a139c30504e555c605d9322aadf0104045556d91c255528c6d18d15360994555521b8a96486aab5c4f30a8955a628785e5081212ec46e4815902a138a007c00f0391559e2a588b4a92312a4a48923eaacb12a42af4405880a51da007c00f0195558e22a81d90c5d07862a4850b03c1231e337955488f71abc463847a974b558c24d84a11749558e551849315492b7e5d48bb1092a2aaa286c26f15bd13962f2850f11ee143427291d4aac31dc4a9e5229a4520f5a5bdc07116f5557e38c870d0b252dee0398b7aaaa31cdc1d29550aabb0fdca38555b89ea1efa980c39f260136766e18d9d03ea379231dc3f30c7555664498350aaaf0c0c0bd94ca8eab0c0c8b0450d91ee493c3aa850d0859555639b83a50f8d24c639b83a51261554e0bd8303036d55463f68930aa9f1fb4992554d8e6e1efaaa5c6090dbd55261308ae2aa8f07947b85545906202f2aa1c72705e61d3aaa0c5ab0c1954fea9f826504d630aaa9fcc8d04ba316aa9ec7e10f4a1924930553981a654e2a3ec2bd0b6651f2a56c6fd0f2549960c094aca4c31dc43f0926124ca1e8aa9dc7190e1a2382a9cc71d1a6d488e3e092230f8d54de20a85dca9571cdca55524589c649143555535827a2e429ffd3ff086154ce09e8bb6801f24e40075531831a10442eb848c8b0b15f42c2860caa5f15ec2c1860c908f06dc42381c0aa5b15f42c2815b02b218340dc552b81c60baaa94c0370115549e1c989308a6f236429b55258ff60faa054c04b0151548e08c829ea71f4e3c15b55218ff201740e05429a85226f2a8fc1230a8954761979010801f103c0074f0983e23e32700ce011e11546e3f894dd871253742b046b18d62253aa8cc38907c1486e283921aaa2f0a8c973551582361df41a755139026212c0f1551189de13c4173550f881e0174224550d8aee161c38f550b8fe20f92700c0f501f23802a84c0f51e21541e3f89374aa0b1cdc3e25503a35a54062a294ff8ef600ca784cf0901e6396aa7ec35917212d962a88b649a0f141c2878d06a9f7103c22554f98c460772a7bc7ef07d153d609d8aeaa4cb49943df54f38b661c7aa29c7ef28a5115e3368456a9e340847fd81f11e7d4a3e209848c924b04ec5a045fd810e007222bc92526a214fc22b85fd251d53be1c491688ff31fe40e04cb19962013457f54ed838a40823fcc7f900c153ae08c80e6a9d31fbc1c483e4a97b52f481c4b5582922d52a73d0ef206e07bc89954e587124ad2a71c0df1ced5226a44914ea9c3052457e54df88d6111aa6ec4ef256947ce06691f286171cdc1c780e30616041c1f0819905d5536e1c983e0a4bf0e2408d877d069e033418b925f07c24ba497154d982b20ad2a6bc6f923f553561c9938aa9a7071419c54d182862aaaa67c181037d53361eb92290a5d532e1cb89489cf70e9473d54c98fc647daa63c5f50bfe393aa62c66f074a095aa61cf4d08363fd2848d0ab20160cbc8484f8ba08643ec0f58f8aa9830334a5054bf9b3237743478de29d73301c5d1813b16393a967658ea503d63ae27ffcfff2052426c19790d69fff52fc80d832b1ffd52fe19a832d212d52f68058745208552ee1f984c109fd52e65c58bf102762c02a5bc23504621f1a8e9c4f123a552d614a94b0a96713ac27b8108a963037405c525f89de497aa57c0e10091502e207940a882f14f48bb84ff0b0a105a85fd05f20d2132c77f5051a0a20f141dc83cf20b9414685f90510792428a85fc3bd0766413a785d0cf1e16132c85f54ad881e0122a55c39f24f2488c97154a98ee2) (q (ReplayFast.packedGroup 6 0x2ba495d957915f24594ada816715d22c5456a825d160e0d2c0e296012c72201c2b9563995d22c5456a825d166e0a0c3ec8ffaac031f843da82831fd956d65748b1522ca2b5412e8771022e580492583a701d60a0c3e481392c724ec4ada963d1fd945964c3836906e22c1c8b28abeaaf3527c95d940d2af158f60e28b06aaf32ba458a8ad504ba0bcc1b687711312261ca9e8b3705061f64abc811b2c7256d408887b506a21e8c152905aac7336443da8d9eaaf32ba456a825d160e0d2c0e283551fd5527ea068ae92576194c3b88989130e1f94b0b921d24ce48849c5931727222afc5838af906ca2cdc56a81c504c21c3461a8b2b00ee55e4b01540da81a535458a540da81a2afc1d49283154e527c0a58b34a81b051459a87e3247604f455352bb9312261ca068b152c721f8c2b989871312503458a92bb2c721f8c59a814b07524a0c55356398ee2261c4c4940d25762c544aa87c309de0ea48ef8572a81b1dc43f2963d0c8e1e9295dd6390ee22c54a06963f0fc6590495d8572ac831dc4b1c8b15281a58fc3f196410f8e2cd41d59643822e052c42d8aa6ac8313d42a281170ae558fe3b889550f8613d439b9441075558e63b88989130e1154b1e953d2c7158f63b887e5272258ee9008954ac732c54a069639160d50363b8940d0f7e34e43f18572ac73114c5958ae9166e195422a832903ba2cdc58a8ae904ca2b5414181c51fed58de3258592ac6b1c542d58762a35346a448d56338e561f128f4c46b09bd02062d280808e0f10941fd4081899602048f48706894b1a1c23884a4ac631f5462d562fa8ea58b652c8a8d0f9e2a22b15d62b2c5a323c3e78c7aac5b1f543e68c7eac57325c64887db19014f9e9f381e2ac53027c2388ae6ac4f171c8e6562599ce125467741cf8f9e073ab11c68927d958862ab8b169e1b1a1c9f64ee79dce00940148f0c9dcf3b9c0138f64ac3f1bb437982ba8183212441880c0ac3b169c01281e2a7f7008c9fd8050ac3716740f1560985865822431c85910c6074e0ba800903a558662a1813897f30e445fc5617872a4e2ab0ac037011d5236a468147027a2ac2a0ac0af01792e76218814702962b5a5abcb57169e50545ce56139cda10a48735611802a023ab07c68f0d36450240ec81d00a94fee9fd815099bb1f4466e560d838206e401d818cac170e8408f92b522d213f49d88138ac13476c41b93dd0ade0a2a9d4c59b085201549d483faac0f037c3f5872b1cfd4e7e087810b006e4e7ab02d0850e8a423ab01c11501b60dd409556018ee21f8492555ff8b2e171421586990bd557f62cd919b2bf70fec4578850abf3045ca4c55d39856574c5e155f78f921c4c3d195f58a86216aae1c4992b851d3e28982f70e9d57ce18b9306abe30464a4045fb8e5a1ca42c982410bf5159628f8564abdf121c2458413011557b62938764abd700c41048174abd3045c09a55e78ee21f8c3d155e58c560772af1c7370f8d578606f8136abbf1df43df55dd88520feaaedc33b06955766ace8ce7094233e2aebc72b0fce4b62aeac62d03bd56d63bb95b4aba7050c564530790b60334083805922ed27c698382b893df043c0cc83e0861f0334185411d8f961e0c0e78bc32ba6141c37e854b0f961e0c0e78bc313e227bc45a894d11ee550c610873724220e9c1879161023a0072ae9c1cb1845574605d9206ab9f046c99355cd99021f4463e55cb810e4a3aae4d16b2afe093412782eaab8f393cab655c5802e022aa53c5490fa2186aa05c05d2815527e3f1949ea947046ca53493b8a4624ea683c50b1a0d144629294a281f7144407d527f893649faa12c15928494dbe24a936ea4ef1f9c93b494b8356252aae1c4a3093e3412a93c72b0fd6549aae0c4550c5d4ab627692acab7f2c6c3ee8b42990f01cc0388c86a81b513408d8777281a13d439887350a8a457422a87a70e324802888d111221e1a0c88655bd84da10c2addc39f25c556e63379422ab6f1e5c0e055b582220d3aad9c7131d0956c668187d119fd56be5a187d1168d4a3e229928e9a3f15242a38d1eab5b364c2a255ab80320fcc04584888bf717ec3b155a986320f8aab5c453095655ac91f5179863645e2463c77d118d569e1bb8c98ab4b1df408d834f0222245427a92e2a413130490455a38cda4c22983d3070569568624c8ce2ab3b567458884a319d11aae2f286aaab3f43ec80f81e920d1567624f849d163153660af94d8ab37114c2454b8185ee2e02459c8311165566626284c3053d565e229956b0919186e3b786370c3556561ad863721f932ce2518499196552be0be94aea2f3017c8bc530988a64c22ac9d0b1219a07bc808559188a612ac33491670c961914427530b88a64c2aac7c0771665563601388af07f5560e3bb871b2b0522662348898ab1745ac306558989f201229d5d3ab07f5561e2f583fb2b0b22bc4805583823612fc06982d509bd53ae06494ea984b01346125581809a0012abfc453094e4b7aabec4d104a555ee1cf920caaf3089c434883e909f164c8bd884eaaef1cdc1c787c49d07114c2558e82a94b1794a41548181c20072a2bce1d112149a62779268a62f1dc43f0885ca46752043e0447b84c211ea918c58522e1466608d940ca32700842d181e28f430cccaa0915f0f41319e1b78c669a6b227c42c4ccba2ba1e9a090c0c70241) (ReplayFast.packedGroup 6 0x54b4066801d0b1a0a7c4f84b3987524a0a59bc0951c8d2cd606692e49657023412a4ae995d22cac5f4836917b12cae1b3836d17b5274e08b89d513a645da58ac0e112852ba61b58c66957f045c04649898aea21f23a8d50d252913966378bdd06ea31a225ac0e301be0eaa20dc0dd2901072e36c8282823b30ac08e8b5f1592051c09d843126762f0a08ec11d101230ba08ec5210ac21f8c25a841b184230b429085610fe210c417987c90abe123c618811d039e49646148bc3184e2b2427281cb04de2294611835706ce0f5a25ac5210969106e290856108361f8c618441b90ea30bc3c187f1292e10c40e78bc2850b0a148aa90e90d0643aa142d0ed21e61a6487c405b80b6108420d8fea80b73d0c7b581e91e610046574805b050a323c3a88b7d07b20ca415f80110e162622553c6bf05c126265838765ab66037414f4285850a2df43a8c39513122baa142c285072a2f82142c285154e1794a608c82850b0e3c636872701b61d9400886f907b20d9450c8a17157e322c2838751126a21ec1698285160f03348f981a505692afe28d80cf10a7214caf8810a954f0a046464765954e1d945be4aa785ea016a3b2c3d91432285c983405b871e31b2008c3dd07b2016c3b18c8f002230ac55f8aa70502069464687650bca320c23494de957f0f741ec805b0ec6323c55f8ad4954f1ea46488aa72162433c3c690cc954f1ea46488aa706b22ba61c48c728ae70e1c1c6829e80b7069c008c3d9056e15cc008805b185500462b983dd07b200443b18c8f15ab2b543a4874321e92b56881874521ed00462b983d9057a0f7400881b31cda03e40668b7c80230f6415b8011057a02d41408c8d166a1f2c58a46f38b9a1874a15457395d20f641ee825b06ca15cc15b801115aa1bcc6474ad5954e42bc59590a90d9616ac56a8c8d192219443e5861f0c3a4b046474aa7954e42ba379c3dd04b60d942b982810de63232574c3d9056e004415e83dd160e30ac5748789166b32441c4922127192b5650c8a1715a92cae2ef87410ec6323a574cf6103d607dc8088ae921992c8662483fa960f0f6415b8b071ebd2c56a168c8e960f30ac0f581f7201e432c574c33b29f1016e00883dd07b22afc64787631432285c02d8c9115ab1e8c3ba879680b70f741ec8abf191e0d64639838717c2470402d4abf87b22afc63682f516fa0334a2c91f2957f0f741c6838317c231cc55f854310b6016ea7a8b7c80230f74615805b00211d9686386f38f96499c648405b8de21bd414b8abf18e5004637a86f30de2004402d8c8f07ba0f641b2825b0ae642bc3a0876521512a9e3d490ab0f0e32423b2c25b07ba0d942b983d9050206cc5758c8d1ca21f2c04a80a319223b0c8539617242e1efa02dc29318da004464786f10b020f741ec82f516fa0a04646876500b6320c2f290f50e8643da02dc05b2942017c0c682a703791d9664782f516fa06cc8f940118de21bcc37a858707ba0f643b287632bda148c5be8c83052e31cc553828103662bac61581dd191a12840268011157e381c71481ed08d2399a55fc3590f463242553c3dd07b250c24c4c13b17c120ce204849500e620ca4c3c48501210ff600f85990852132c1fe95850bd9249e105865c88f7037ca3c444f88f6113c58a8389089e2c5448f937e870b0e14990491f88f6113c58a925f123e249c59a491f88f6113c58a8aa71312261c09f8abf070e047c48f4927889e1fc458a491fa2964d6409948cb831e0f82296c40911951426277856088f7142423d87c9273e2cd42968b390f96243459b452d889e2c549cf963c88f74e7c59a844f162a11ec2268b3888f7142456a963f157e4e7c59a92591642113c58a9641166e179431b8b070fe2158c2b0848f095213bc595840908f62ba41c987c50ca61aac493891f0a5a590e373861aac83200c486563f889e2c549cf933b1669578618b83e4a73f113c58a8989130e5784553813f157e4a061ca935a9cff0e5406f9281026e39fc277939ea5d71fac3e292eb0f821da433c85ad1c9d57862278b1523e603344c48987167701649664af98c921ae44aa48c18ede0d64a694573a16241ac1ec90dc889f113c59a96430ae51c4692585432421113e22785098e222cea227c7831676113c55f8809039e2ce223cd2930b25113e4048b3924262be439382f3100e2cdc3ec92591642475446088091672201c59b87d9022e484c3888b3b0a122c1c8f083a10efa13c427b84fd2bd21f1c91385450abe01ac3298b2b089e123c23c54978a4203ac39b83a72422578429e855f09fe11f491c42e185c21de4a11450995f258fc59c82f306ce1424a4b8ad48a13229447b8af92c7e2ce439382f30a12475492c8b20ac7f2024284d63f166a15243ea8af906ce0d5c2b9814b154e037c94180cd021656cc276852516722c84179872707522ba4b2083d7114a229c47b88ef0a124e8459b8e831655590612e8ad4ac7f2cd40a5831b154d58f62268b34ac731fa491d56018a42157aadac0df2b67033443cc31f10f155e6075914ea5771ddc08d92baa93f0e741a6540d822e1c1202dc0e100b645d295dc70528a9459687e8f7103da4082388c989130e459459c871115aa50345749579160e071495d834b293e2c5412e916516721f7c59b82831ff61f741008b34aaf3459459c87df2b654596a4f8b15281a))))) (q (q (q (ReplayFast.packedGroup 6 0x58cc97592f90ca6148c62b8c5526722f4408a837510662b5a962d2c527fe2f42962c7c90cde0ea44fa92c50f854ffe59593ff2cbb30bc21892a784fe4a9a9ffd52727fd596ea468430acb33e9c75e82151fd5595e0a58b729f473e447d3832f1f4559561c8935aa58b150c962565394125582b28cc610f9a316ab27c9ff14121f34506564d9402283c3e68a0a826b04dc09a84fd0a864cda256c4ad25bd592e5b68b730f9a2dc2b24cb6101b62d22b23cb6f0f962dcab1fc13b159558c609d844eaa7b1f242b1843108d24e1a632c7db18c952a609d8adaa64b024475e4cc7a4765232618c13d08612cae5958e9118612cae595927b18612cae5958cc7062a10c43e78b73028e2b72663cb71062a52a42184b2b98622cac6634c3196564c94b188431245e1dc46188c5d140227fc3ec953d18b530c65959325245e58c46188430ac634c94595938aa64b0c74b188c5d18be1f3c9925631863a58c45af9324ac73052456e56318faa4c9618a843098c74c9462f87dd18c54c963e9963096570c545954c4f82922b6a625cc4b189e3172930cb7116da1f5c5b7514d98b604fc5e94b2b863a2cac8a6831b060610c4b1f87cf03fa1f2493083ab264a58e45b953258efa579ca2a82a52ab149863ec87cf03fa1f242b0811709d613bc27881312c924c944eb964712d2498456e564783fa591ab24cb8718c5591e3e487cf264a275c0a389a72ac22dcab1fc4312c7b52a45b85559823655628a6c31d086230bc5af8c3118ba319650089ff0fb2558462d4c31985e2d7c3ed87dd1412282cab08c60985f1f543e78c5c96bf317c3ed8c6496570c745af8b2b023a30bc2a987db0862585cae94b2b96560c5418d8431075245343ed940116d92cae5af8315165630c41d48bd4a953051c56d4c3188621f243ec94a92c8d2cae5af8315086230c43ec8315063610c4b1f8127165658f2b1fc13d134d2cae00b815b02ba280c13e866f2a9e2caab1ec7712a7a04f45b74c3186360c546188430a9531424a544c31827a2dc25afcc312c7a0c8419384312c7e1f4c3ea87cf18c2317413e8b5eac7f1f2463287db2476317ab1ed63f064610c4b24963d16e559263e487d5231e2db41d49400ac8f0ea45e9563fac7e0c5421887cf16e20ea4b22c13d17a958fe5b983152c7b10c41d49639827a2f5a618cc31023a1f543e68431064630bab04c5ab0d661942b00c02d0852014499f85eeabfb085401891a12be301e44148856abbb187435c9294ab6304b4abed5ef012154b663e8c8d0fb61f5464992c9192953de2e28031042a31a2a7ac0f7003e014aa70c5c30bd623fc8ed82172335534e194829ea99b1b6440254c5a3b6241c41193dd0bda0bd402954a18852008cafe45e7920e179aa4bc0af2c1122ce8fa8027099622ca9e1c5c500624f0aa40c2bf053d51e645b882300a5519e11c8954a8cb171463454598bda4cfc029543bab0a17ba459c8b3018550c620c8060a73f18dca66537f86aa534a9acc2332add4abe29192aea5fb148c397831118a52b3e5678150a56b4a2c27f52a7872653da6b2cd8d1b160b0c6b24ddf8d121a6c6ef529f8ee64a9a92fc71b01a6137c23587a8a4331cac95a51d3868a4a7a8a5c72b256d44a63058c8aa1eb1fec2b150cf8a8604c265cc393064a149c9754ca98e261ea43d1963525fa1d8a5f6c7130ee21f7c3d14b878ee21f8ca0687a495fb2fb465490cf170e276c65c814d15f9433e5f68ca9028e2bf2717d47108ce468a5f6cafd213e2fb4717813b170d43362918768a13f38bc5c3933b29c232e2717ce2f241e32e2717d4e31c5e2fb27b0cfeb07ba40827afd1d3021d3a463e4923a9c5f050c57e4df389f21112645c5230895320e0af815b05c531ce2cd95dc98df047c3be83a1069d15be2b7817683a7171c30c821703a5246e8ed91c3234215b448d4c6da0323efc10a8ec898d305d49e085e89893312476a4c679d2244f42149128989337cc2148ed2985b40ac2148e2e985710a47bc4c29874248ba613d1012042085c7e34879875202243e3853f0a86123427d8138839f1e0c0e740c781ba031c43c4be1ab621f343eb8d0097b303849634a5f82f65314337957c93cf0c7462349dbac72289445d852114be0334290895324c603744ed8141132e266c00e49db93ce27a400e436b86de0dac65049d7802e023a1a9c15f02ba0d4a45dca2516be48ec3f6852123be58e40668a5f1176073c4a9926301ba05044ce89a1003922eea6080cd04b648ec3e496010a4212a44a98b3524c6037402589d713b622ec4f549db97c2278c00e48bb8a1e17945ec801d13b622ec4e34bd997b2277445dc6371175275e4ec89d70039042608481af0215297e06f8952944b297c066921916be48ec3f887ed0a42477c218831b29822cd40cc8c271852057c2be858b149a296c5318a250ca2179431b909f218a0b0c7ee4c2996be48ec3f887ed166a012c290895301ba033493194c10862297c12d91df2c7248ec3e4960109520074a358a6514ba293c52994670c6e519252fd23b0fe21484b1c8a5f14c2106c4a94c27836250ea611cb1b19fe099c63f4c2184ce32025f4cc9304c62d0a5f0ca9313ca073c5474bdb84d226525ecca0b141e073c4e44bc396862b0c0e78b4496bf48ec3f6852123be58e4b00920b24320334a60895308ce498c06e93970636) (q (ReplayFast.packedGroup 6 0xa0c0a38bd316dd2b2e17882f316e1283e91d856109e2051c4d389a5022e460c041922a941323745eb8a0908622b2c0a3920316c1282699d88dd85c22f241708bd70402271c063948d08621fec2b093750ac614045048adb15622a645658b5f089e1c9c17a855101ae12a42f284bb11ba10245694a098ff6158428084eb0ac608044e38a0916e22d245b096490e4e12a495d8b6916c601cc5074a098ac615842809375138e013409d8bd5179e2f1439380d9121a12ec247841914124a942548bcc8f431dc43d04bd785c2276c3f1877124964884b2d4bd38ee21cec20c85e50f4242125e5c63b08952e1e13d83e896e711742a24b678e1a4a7a5afc90d15b12b76397860706221da21b0c54108d90b861708b7306c22f5c09d8adc907f12ec4ac436185c22dcc1b08c5f15ba051c26ed33b08610d8641f82e185c22f5c1b094e308610d8656e89db029a317a170c9db05c2317a067c51b23f6033c08b92bd06c1034606884dc95a30c740df4aa781be456a4e3c9db24b22d9c4e38431028e2b42506c23b047257a2408c81127691bfe37f86fb2309271e7708b6715a204ec99d8bca818f2a9c06387c9141a10c491d89c6940f0e9ca8249c7828e28342188a07138e2dc43e78b72954f28342188a07138e2b6c3e78adc941b32e45064a0fa6de580a506c9c7141a2b6c063933b138e28345ea87c902762a9a506ca07018e4cec5068b5f141e04ecb234b5f95b21f2c56e4b2ba9522f52553d23b16e1283e74880c6941b2f5c3e58bd2940f031c503953c94132f4c5ea85e51795281e06387c9140e15842758b86940f031c3e48cc69407056c0ac81b8938f49ec0634869845a076a2f9c72d0be61da2356c72d0e521b9497886e28257069c15b40c78d5a21a406384312c2e04ac43fd41b28322d22434c0c70d5a10c4b0b812b10d221fc4e389c92ac121fe0a1896912ce57ca434c0c710fe57dc595812b10d21f5c43f8a0914164c1a43fc12b10d21f5c06386ad0862585c43f927317a921fe43480c702561f5c09f8bed16e121a606386ad0862585c0958bd310d221fc09f926090ff1ab42188a07140657ca434c4312bee585c5e9813f16dd1ab6063812b16561f243ed87dd0d5a318439588692bda052c5b748698fba1f6c3898c608d5b04ac06386ad17da031a356c7db1416594a063c12b018e1ab42188c6316be21a43e48b2b188d21a6063812b0d5a10c45af8b2b18c6283450788690eb624ca434c0c702561ab42188b5f0f921cac59593b92cad1ab6356883fac722dca356ca0d141e2cac3e48e7f17ae0b860a18adc8257031c62f812b17da3172095c0c718be04acb0b8c650861089e0118c728257031c62f8bed018e317c50089ff2ac21f240638c5f0ee22a9c3e083650f7e31745e88c5b0fb210c4a6a95d3185e031c62f87710f921f642189221186e1c9c06d865305c2310408a8a0113fe2cac9c887a50f4618c43868c3518ae01dc095883d107e21fc434892315ae099c24d86ad044e1d24169832f1d8530be62e80c718be1dc43e48c5b0fb210c4a6a8aa70f7e28044ff93910f461c34614cc3501212a9e0638c5f0ee228044ff87c90e6a1cc48ae87a48de7198c31742e185c22db40638c5f243a10c450089ff16561f24a2a8e852ac216cc62d87d918ba1cac96487090de64ee2170c0c718be487421882e118b61f6462e8c2928010b860638c5f140227fcab040c78f06031c170964b154e30bc2188ad72c9e5934625c13b25022f42553c783018e0b84b2587cd189d0b860638b2b0f921cac17087d10faa10c46258c55254e2a9c99b83952c661afc2e68a03140e393c2d6933924812a9e4e389c9154e2f4a953d2a708621cac59587c90ed24ce4a0c52a788621cac59587c916924bac4d389a5154e2dba62ac2e1018e506a625c2e10faa4b12077c019003603bca5d42e185c22b5a467c38f05d50b8659587c905c21d8c0638b6d0f0628044ff87c90c02181c953892e85c3233c3c182e1018e2db456b8c55028e10c450089ff0e562cac3e492a70f821dec3bc92f718ae30d42d687692672312a97bc72b16561f24237813b0cfe2f442e692eba6721da2467cc55140227fc4674c55818e2db456b87c92c66051c62a8b6ca54f318c62ac431072a312e09d8bd0818f31543e48c4b16561cac9dc89ff140257b42d6892f0f064a9c6318431018e2c1c3c18c63258b10c4595941c818f1c2c063942ca54f312c62a8a0113fe49d2625cc2f086231543c18c4b18b632e63e48b2b28a1315662a87cd0f921e0cb278b2b0faa10c4b268e7f17aa050c56d4c55965632e462a914d819a536265cc7d50862581c4e4814312d1315693a87d50862581c3e88bd302862b62497c72b2c664bdc3e042e1965624bc17087d10faa10c41c98c550e56549c2938a03140e4baa62ac2e10faa10c43e88b2b254e5942170c92f0f062cac3e489ff14023154337965d0e560b849dc4c55940227fc6318c5b0862312c3958cb8925f1e0c59587c918aa0e9449887372a0a320c6318431229a280462d892f189545362188b2b074a320c3e495050e6e24c43e887cd18c2281c497d2eb09e224bc1f44c55965631543e887d50f9a10c4953843107262cac3e48c6116de280c503872b25d64ce48a64c558f062cac3e489ff140230dc5b680d9258a318c62d843118960ec41c9872b1882) (ReplayFast.packedGroup 6 0x270c4d189c100e61f64a2e8ede8f2704f44f4896513ca01343ec85e51d1911de075847713b61e4c51d895f0282268a3c9c7ed0032158427784f113ea29ca358c99b027627a223bc0eb08ee29ac0a68982896b052c4e2447788ee1ac400c808f01d60ca40a5814d18ae57a44af8117096a04c2358c0eb0d6211da390c3a50e6e09f452f46b18296053462b8b3912bd14d6810906b03d243f2299c0d309bd11de35883091512143c07d840901d6263c24a87210f2620e445088a5111248dc47b84770a6a14cc45d916d14621c9c17995430df22d94546946b066e29f245dca1906d24dfc5004839931e0c24544801910722864047836911760bcc51880e30282460c4f04839967220e245dd48b14011e4e035807324d62782390c14713791ac607583090e421ac43ed94472c591c8607583090e420c2407587930fb6263a3c9c7930fb620e60a089e08f272a240a189e88e432a240a289e88d632a24a2394748d5f006406fc0df25a103ae075897c87d3521c1599476864b045435840eb861203ec1928a5d0d5e22ec4d980eb07ea13043b88545003226da075ca6107e20fcc07585df0bca293c28e84b1088503ae5308a650f9651cc52a86fd0a961dbc289849b07d21e4c0758951129a147445f88f7184a293a1f4c3e914c903ae28988390e421c9ca5d813b144e03ac4ea48bb9176298241cc7930dce487a357c32514ba0c2452c80fb07e21abc32a8a1318a629745308a3314b2126ca0f88e7107230dc8b68b39144e275403996028d5f29745308a3314b203ec24d8b8714aa507c47388eb11da48dc927892316be293c63289b300be516c2ef95bd0d5d31960a48a58970f29641f88b8696bf126c28785e508122d7a629ca55170f4e5c61b4325864a29643f6923b136600644db813b13aa158427784f113ea023c09849b78276274a192c30901f612641928c3722b2293c4db8a65288e31824dbca6107e21f343b7939d11d21b9c9cb8a550dfa1e4c1f4c35908610c962a4931714c90c361d3924b01d65862184c9b7064a0fa41868c3718e60fa4192801918a6018407d830d0932202419485890b062e1c0ee89a9061201d40c68c64970f0c8c3f58393170d31ce1f4814906190c263f5838f2aee0c249b84c658032023c2c48583284212e433f8eb51d56085c76c4c538e561fac516430d8e5620244db8a590fd60c34516c5230646314a186c80907d21cac4db8a5901f60c94a1483950fd658cc99b8543061a28c44de801900c229ac24a804d145a023c50c807506e637ba516d52714590c3600c830d01d60bac09c8c55849a023a61bc1491365283643b909e87d330dc18c8c370fd62024192895f003231544b283952c660fa4af48a0d011d315609f898e986f26dc4be4bd787260f8a1c8c0df186d0c965eb839118aa033419283290036163415f829f020e06b415a4c55a8da2f5a61bc01918a92f5e40489b712fa2f5c0a18a588723149c40489b7072229644be8a27186e31860a189d4872320241c8943714610e4600d8019072250dc4b881432506273262ec7eb2c650e4600d8019286e25c40a189cd01be0e425ebd5b513a926de6308c5d136e2f5c0a0895e97af276c5eb8c6118ba318e0a0898e98c32f5c4db95b5101226f262ecbd713c226dc4ed89a297af2f5c62bc145029a25925ebc9b7044a29ee0a6895e94f30534227422581be089253ac0eb00320e8c539c08f2305294e389831d0ec528ee0a3813d12c928b625c800493bb0fc41fa846c936f20240a58147131d03ee53a80fb101229e207dca7518ae2f5c4db80fb14a60fc417b8c5d13ba317c51d944714f6484c516872728e229ca62fc77d0236482262ecbd7136e03ec09e8a5294eb2f5c4db80fb14ea294a62bcbd7136e03ec5298c5714eb052c53a4c5797ae26dc07d8a53101229e43e78a7b288e04f44ee4a7394e60cdc37e8937185f1b9cab34bd797ae276c53a4bd781f6294c901814513b929de28d84d8930b047c90440fb81f6315c53d40fb862a03eca4d80fb02364afc6178a7914e62f5c53a88cd18ba29dc251898498bb53a407d4bd7aa3603ee62b8a7b185e29e45eb8a2d0e4e006c2c6829f14ce26dc17a8c5f01f62774afc8a732ae2317207dcc2f003616345eb829f18ae299c4db80fb027e29d262fcc5714f630bc53c87cd14ea03ec99d89dc98bb315c617858d17ae006c14f8c5c94cf0fc42c68317272e03344f840fb98ae29ec6178a7907e251c453986fd0b1a2f5c51680db0aa21c9c00d829f13b61fc44db927d05ea299c07d80bb18bb0c544f84c5b8722453a62bd2ed2c2e2772068c51b01a12f5e62b8bd714e9315e180887713ba0e3c1f2880313f12f5e43b8bd713b931569418391a3060e440474c2f863230bc4ee8c4f8fd650e2617c44d185d31061c783e4986f1cbc07594ba985f29d45ebc1431309198629d84fe8cbf188c9db456d8cbe15b43304bd39d6e1d247584bcda3a230e25e4c0a3085601525b7d1750a4a495a5afd27f248d1d86157876095b738fc569c09b1bd9283e18b914c91fb054c2e388fc9413282478380f91bf9282607a80f31ca123760db93150381137617087e305c2237450484dd247608040638a0f15322b6c06c89c726ea158c22784bb121a2b642f284a915a6153c2048958941f48ec1008a0f028e2dc44868553023a098c4e383ad018e))) (q (ReplayFast.packedGroup 6 0x174932498380520ffa4b8c72d0ba64ee20c3c18705d5256607b8052923f16a459048ed8a42149c40248eb8b464512473c20300c64fc245fc2170442400a45dc561097121e63438afc8267151427b81329073168c9da46b1813609c443791af23b245142b395ea8d5f03d417c43918cfa21e20f0c7710fc21f0a07dc1e1151903be89791330d0644d2039cc5f00e503aea1a8a5881bf13bc4aa4073872203ec07580ef00e61fc43f28a410d5e1cec2c6801b01bd0e460398a3701d605044bb40fb81d601cc1c880fb14811abe09f89ae872303ac039923b12ee04ec4d740fb828625da075c0ef0d5e01cc62f89af0a2603ac52080fb022e51141c88a3705ee1dc49088a4b28e6288c3e78a3d0e4e4afc8c8439181f601cc0758c5f26762902075c0fb0d620e4403980eb107122d639380d911a922864fb82b309b103ae1c39349003203aa41fc27b27a520e64d7814912ed1ac607d80730d6228dc41c86af8d5e03ea13fc27f14d11ac63be898486130c2469c451fa56e0c2627e91e081f701cc18440ef81f601cc077830998be2742077cc5f01de0c243588073089a28da077c30900e603bca1b8c5f027a26ba077c6b101f60c2428f872b0fd248ec07746b181f61ac41848073148227841d88c6314b103ee35880731142290441f80fb137920fe35888a1131e051c41f48a190120c2241fc309107e11340398c5f146d20fe3588a590d6201cc52083b1061120e60a589ae902b1cac3f395de8d63317c0398977029a28dc3588149135d1ac603989770722050c4e8447b8e5649e223bc4cb1e210c260398c5f148d03ee00c847b154e023a06fc30f053e299a039c0fb061201cc544943f13d2037c4e18149133501ce03983ad144a01cc07d83091386205407d830908ee1ac240ad33b13f227a20f0c6fd14f903ee03981e12c8203ea0f0c81501f703ec0f09460902b03ec4fc80728f2729fc37e8a9284ff1bf453841e180e60c24194858d00360c3c14f80cd23e6299c3f291ef034a0c5c4e740fb8f260fc440a939703c201cc18480fb0b1a15ec00c8965011a4c5c4f6871f07e24e5c4ef86fd13b61fbc4f087cd1dca4cb403a827f139520563c981e100e6268c4b281492c822782401c14913c11e4e0f0807300324d9413f808f072a57a230dd01d1fee07c479d4491a02e3fc40f88f3488ef01cc00c8803092215820f0c07303c24cec23b449189e2316a23bc30900e60784a39858d0af627944ef847713da1c7c3e586fd1dc22764a97947e88ef2794184807303c203ec00c91eb0ff6268c93e89d92a5e179418a952512ca0234030827b009a37d403a89ca83c311dc24881e1134512d62a4932b0c35124607d847713c2279424b87d70a160c241f88019272e277ca0f8965011a23ac92794c113b254bc25c85e5248e025476a41e181f611dc4f089e5092e1f5c285807303c248844f685490a9a23a4373861b1391078607d847713c2279424b87d700e60ca42c6801b00320a7c4e6872705ea0c5424889ed03c21be437e82b901a6277a248c3290b121f94a6a90b121260774a8e447780e600641ca95e901d70c541f0827b011d037e1c8807381d601cc06f849108ee051c25a89e10d5e26f225ad25900e511de03980df08ed12460a08477a4b2263a068c0d12ae9037e07580df029629ea06fc0eb0032037c62b40d185ca0cda060c5890b1a16442c1857b28562a3c3ed8a8680e70304a2380eb18ae03043c9830908ee54bc9c194470ee22784904937b01f600644c78abf097201cc76a40c18f260c2423b80eb01f616242c685910b0615ec40280c101a250ac2488a8914de347c54a8497102a4e72248c58d0b2215ec3c985890b0603ec18480eb08ee201406080d128561c7ca97849127062a34a378a7c892316342c8857b0f2616242c180fb061203ac23b880501820344a15871f2a5e0fc42488a7115061794892913f09963c5c06684b4892303ec18480eb08ee1e4c40280c101a2125c683858d0b2215ec2c48583285615242a688e90dce22d430d86fd13f903465368a8f150e2a4c53f84910fb6507c37e8c2f11d1030618480fb07e203045368a8f150e2a4c24887db0a924e7447486e7116a1be4068814b1381030618480fb0b1216342c885830af650ac0608a8914de2a5424b939d0a92205647486e70c36282a060c0c10b1a16442bd85890b0650ac184952f01f651ac4de89b528ba124425c912e818316342c8857b0b12160ca1584c7061254bc1f882f701a6137c40a80c1218d20560a59382818320541f891250b1a15ec94682a5055e3c5c85090f71f0e009c05783550182451240ac3f1224a16942d4913f055e3e1a3f6c0d912b11e4e23b80eb0612276c3c98a6f14da26d43ec87ed288e04f44ec47ed93b626d4537851328e629c4534813d0dfa559c4ec894d242623dcaa18a2a8f2711dc07580fb0812276c184854f00321e4c53a9447288a51cc3f6808f0752453c27880d50ac21f2441c895f138a270c4e089b913560d5c137945d0dfa0bcc1b3881490731f240a3899b132a247c4b885e5107d1fb68c195e909e21ebc2b0479393b6006403083092a5e03ec2c6857b011a1e4ca39871f0fda04f44f489ed12ca27944ef804d0bca1bf474547ed8b1a15ec38f952f12be27144e189a3138226e4039945d0dfa3b723c9c01900c254bc3f1879312be) (q (ReplayFast.packedGroup 6 0x358c6bb8d810b321d141e48cb507fb119c22543c99b021714695802f0016353c6be84290bda23fc8ed817705860a9c6ba43c38016353c1e181a31aed0f0e1af8d2b1a8e007c0058d4f097e03dc0c781a71ac6360401785c50b321d141fe8d7d196a1064a2c435f801606946a7435d8b8a57aa195c59d0b8a17aa143c53d024909e610593e2841b173413c4165908a586a005c32b041a169c0b2800b1aee0d7c6958021036236041ae81e3109a23941e1800b1aee05940cb8d63036236041af8d2b041a169c01081e31086476c8cd81fd050e0a0a1e1c6810d610d7e0b2800b035e35da1aec5c5032e358a195cd791b12031c537853b050e059427a87bf0f8208e435c8282850f05940058d770a7613d41ec83df0f8108366c3800b1aee14f495e41659ae635e40f8800b1aee0c541e484308017002c6b18d79065635cc1e18165041a068469580f906b909e626184c10b564bba106cd7302b608346a080a1050d083604b81a11a5505961958d731af207c46c0859d02ca211443683c30016358c0ad835f1a560fe46a0809b04f209c434786a5041a36146c487b51af50d7e19582ef02c2012c0e0432b8016358c0ad84c3098215bc6c285d7033234ac01086af075a0cac30e85930b2a16ac2d981e31b02361c4248745110a03e417f432b8016358c0cd800b1ac6066469580210d5e35e453789051092479c44a88851b060eb419584c3098a36043838d7d0ed6361c3a2878d27ca0d7c6ba476b897e13ac233876b25b51c1e0058d630ade36140cc8d2b004235e453789051096204c6c184290e0e35fc5198d41005a02549fd46af9af20f140058d630ade36140cc8d2b0bae056c17784c3098213cc27a84eb0d5e18742c985ab0b6616d46c08d870ece35f42248745085233aa357cd7914de10c21b1c09500a10cae0058d630ade36142eb83631af20cac6c483af14de031a1d7c6b90c3a19fa195c00b1ac615bc6c281991a5600842eb83631af214f429d84c3098a1b0c33f87b50c3a35ec1a78a6f075e24144248885106e0cac14f82bf0d5d20de177853d0a7614e425f84f709d61f943f587f1026627bca868bb91b0e066c3a28d808adf20dc53a83630016358c0cc819b1b02170c2b7868d039635fa41bca750ca614ec27a883694eb194c46ec53b2ab520de1ee87c68d6317ac36c842b1afd1abe07c82f88adf167425f8d2b0042586c42688e50bd217ac3a284190852361c96d8d7c86c7002c6b1853b09ea52da195cd7b075e0bbc27a84f71aea0b9c19582c119310d7669580211ae60bbc0b081c106c6360c8c981f310960d74410802b009d0d8e0058d630ba6008423585ab1afa16a40f188491096221441082ff00aa1cec20c84250c1a1b246bf435d85de05844828849108a221443682f904e20afc0fe88dc85fb10a42158d7d08ce35fa0b7c02d012e0142005c8370ade212c4108849112a130c2628a751afa00a40b782bf058635d40af829f065235e400583f91a5600bc9e783c5014635fc1ae846914dd002e1b1856f14ea35f40148d4127ce36140058d79109222141e282fd1ae607c410486b085fb14f427b813109d61ed42b081b31b120bbc27a84eb1b021da43a482fd17710d8e2b78a751afa00a46a08031109620846958095279d05be6bc856f14ea35f40148849110a210c8ed816f05de05841e286af05f60be46a3873b01e203e46958a7d1ae607c41b181b90f0605842618a831b0e0adc3c6815f1b060fe42d58a7b1a812a0e2d6928c94fb29f40d98d8094fb212c409884323b64a14015939300c11abe1e286ae94f7130c260803127ce05dc6c285c125dd0b863c682e094eb2134472884b104212fc2338d7f14ea36049d393a51a561064010802f01f2014a53ac4bf08d6360c2e286990bd617a420c874525b6361a2b7c8370add002e00588378b52168c6be846b1b05002e0058851108a15be0f18165005235f42358a6f1af1002e6bd82c5097e002c41b88430ade4a140bb8d810ace078c01480211afa4e9c695456f897e000401781e32c3634ac2d48d81274e35f2144c031043e05c2005c00b1af10a1e1fc8d2a801735ec16284f505de13dc0b782eb0a7a14ec26184c5069e0a7c6ba832b050e0a24005856e87f3130426283f894e729bc6af81ef1a9d29be0fb81eb1b0529b66a580f71a6529a6275854494cf171c9eb8a659a6a197252fd497103129562388a4fa7ae215c414807a9497121cad88480948337342148dd4947b12fc2a24a3b8032022a51bcd130faa342a240c4f309021512509c01501150d061a183409397108c48f49a99352420c34b908693531a14345908092d73224038958e8a4301cc4e584a90ac6157c3f88521142626a40a3896a943310a474049cb943225ac51b8149028626a4a7189ca946f28644b5814d14250d7e17d835f057e534a519c47f00823152040c027010128c63be957a94571f8457c44e595d21392513c31f2381289610896289447008c9d449c38a96270a48fc029123d1bce3bd86f2826b0e5409a4a0b80b252ba383c5a10e0d27f6352960e930716a44c148e783d2239a4fcc61d2c1127b612295da93570fd44d5498581da26124f4d43d00e5276692a807284c7098c12f843093ab320c8e549cd83ee509a4e4c3032849270e28392149383497c95549b78fae52924d7cba515bd26aead58072930b) (ReplayFast.packedGroup 6 0x1cac97c4ee18a7e15041a648a78d1a418a448c89124651aae24986aa8f2b579496047538a161f742a4876f06ae0f5c45188a5114e1b9c47b88ef0f2a1d4c34c854c9dbf1914b1b4edd91262032246c48d00e53aae259954a9d231cac3e34acf8cde0ea43e14481808612040474983959e260a746c0170a4e148c0304e8ba90e3a0623392a29b07400410a8ec2940b079480f44918922360c0f58a049b07360c7b34e7f8eee0aa41a84df9804237ba6fac1eb1fdd37be01785c52681378627684ef0bb9376680e82111d65375e3bb83509b13008cb004d87a37209da6c2c1ab07d5360e24881e71e91281680b81e520c12036a78880d2a8e41aa406c80d03ce3d42243c3f307ea121c0394421a8be4af43d4405b80b6108450281e703ea3ce2502cf4d03de3cb2210c05b084207dca614295852a28126c0c45f29fe1e926bfc1a907d535f618c93129af705746a3834a9af353e4af287a49aef00a46bac5a927cd35ce6b98f55200207948274d739ae63fa40f88f2e9ae707ac0f38f409ac73c6c78e81e71e41353e6a78f9703ca3e9a6a7c1f103d63e426a3c67100e6504a6a0c2091f2d34e696a935e8e5f1cbc07980f51c4d1cbe6fc80f91de919a6229866885d71cbc91a82ea9a5715d49434d1f8cf21cd4add4d0b8e56433206fc0df0ac1273e08580dd139d328615a89cf024a0054a514c3b8232273a5f7c4a326551bde14b86f68fbf1dc43ef87a497d70c849bb810696eb03e45ba4b5782762b82574c4a90ac50dae1b58bef06ce2fda565cb5719422b2c0a4813b18012b2e5ab81471941139657484e515960dcc1bc8bf09597569c5f54837906e2b2c61d4d07a01e40443a09008998f045c94592c7245532e6aaf92530f45328e19187970ec532865ab8ca1029604f45604ca1962e04fc55c4247848e322601b847f011d31fe34193ec98e71a0c9504465834a11946394163809e058c9f14c73996a069c2254bc18e121bda2d7cbc118f632343ec8c8e886716bc21984ff0c1a31a628c840698b70a6437b4c55970e31ec6468c538fa6324261bc4ff00db00fc0364c2f84821e8a612c38f07124e3a5e0cbc118fa1f6c6494bc18fae1f7463f4ba5974a1f643e58c80974b31fc3e98c96970f57343ea87dd19292d9603993530cfd2d7e0f480970406239c98e82749643016c06343359cbe38a419a8e4c95f31de43bd88e126b92b7e0ad815d04a522463bc877b11224d723c7c3f300e628ec336848c86630cc43c749f792fe1b742d785ad13ed2a9e1b390dc94fb165c30885e927fa196a53dc0310b8a08246344a758b76393a537d3472129297e10a821d1f8527be2db936092b30e7496b492b8486076a488c9110d121a846ec49119bc61a546eb4905847e076a44ac4c3097e2252471c2bd0f3e51f244dc4c3097e4fa21afc20b06bd22563cf871e8ed71dac6ee483785ee2b2c5b0476b9bca1d146d843fd84160ff2383c2c315f91ac63c68de08d5f057426184c10c4616dc2c945ed910a2152103c20727bd169e30e85b30f3e19422ccc5c30b321d1490245958bae092c0c6456f8986130497843fd85860d7e2e3817285fb0b0c0b942e182e20bc4027420d8f1a34ca087c8131222241c9d685ea80af56142f5400b8016353c14382b31b0e0a9c6ba86e9055a35dc6bc835f1ae6056402b82e108d635f42d2810f06b208341fc81ad032635046c08d6306ba1d1442889090e0108361fe800b1a9e0a1c1568d770566361c695820d1b020f0c3a282fd019a03e45d5420d8a76002c6a78287056615bc3d182e1054e35d41568d7706be35cc0ac84f509ee06544a5820d0d8e358c6c282c315fa1a542348d7e8adf002c6a782870566361c170846b1afa16941f6816d054e35d43748157055a35dc1af8d7302b215bc3a287431b0236240ca820d0d8e358c6c286510b8e09e430791dc8adf0ff402b8d79021e0d640058d4f050e0ab46bb80cd01f22f021fecd7900ae043c1ac800b1a9e0a1c1598d8705c211ac6be85a507da0a9c6ba86e902ae0ab40ac84c3098213d4275873b0ece1e5c3808195041a183c4958d631b0a171c471410f8016353c143835f1ae60ab46bb84f709d60ff4695810f01f2028454c43fd8016353c14382ad035a064c1fe42e18016353c14382b31b0e35e41af8d730a76360c3d381f505c1015e02b800b1a9e0a1c1598d87054e35d437482ad1aee14ec29e835106be35cc0ac84f509ee15bc0d68195129634ac6b182c31136328c8e487a710aa083413c8d848adf002c6a78287055a35dc1598d8709ea13ac2b740578016353c14382ad1aee0acc6c384f509d6015c2b7cd810ece1d140058d4f050e0ab46bb853b0a7a0a9c1a88d7509ea13dc0668b9501f234ac0c98d6305d20b0c65040578016353c14382b31b0e35e43c68d8308d635f42d283ed0b6e1e246c48783054e35d43748157055a35dc0ac8195041a1b1c6b18d850ca2226c2e3860f00ad0ff66c08d631aee002c6a784f509ee13ac15982a71b0e1d9c6ba82e90e8a0b0c61d43c989ee13ac08743c389e613ac1fe844886bf0d7c695800b1a9e0f0c1598d47003e063c0d181a71ac635dc6c0802f0b8a0f246be842912b220648ed817705860aa46ba43c9805e002c6a782b31a8e007c25f8cb508320aa44ac8a5f1ae90f0e1af800b1a9e12fc27984eb1b0e0f0c0c781a3034e)))) (q (q (ReplayFast.packedGroup 6 0x41ac0f985a31b8a37242ef81a11f8e23ac48f89831086213428291db2386244cb11910100d240840ff93f1006a06d40048067216101a6247804b1b8a37241238ecf041200c4af5803502e2172421788b911aa0b3c16690dd13da4262032d06b1cda0194034846921de029423590e70046109417090f70d4e089c2cd8a231bde204c7e38907032217bc8588ad501ee0acc78942e1804606ac0ca90b11f8e00bc02888191036476c45783fb0ace16949ee910305860aa484c42c984962d92087c17503fe4082034d0fd00ca39b483580690a6a0b8487780a5021e18a448a816b006607f41228fc7059243dc8cd93c12bfd0b2686e82c91f8d043e73682e121de02943508dc72202121c308810f08c20dbc87b859708564bb447f890723b6232413c84a51f8e3b3c48e8905068227221b7c0a51b8e06ac0ca8fc704f2082c69a91db08e221ac7678277076e0d0449542e19cda119c873810f220218a448a816b276200cc0fe82451f8e3b3c86e94a1012e43dc164c1ab264242c44a483b7058a2bd2087d0e70b4239b408790f702df584c113958525d9043e3088689032a3f1c13c85c704160752034d0fd1cda41ac08790ef0d42029456c86e10dca0194736906b035606540e88fc700d240845af81ff05923b3a087d0fd00ca39b4835846721ce16840b790f70d36584c087822682df41ac87e816f2202119c8738023035606548588fc7005e01a4810861703fe02840e882c91d9e239c9d9891b10be20648ec82e08593093c56441d1a0d60edc1f1843080d318a448a8033048a0e141db843080cf185c2d08843109621348ed91c31026244c0b893f111e20ffc31f82c9058e019c034854b0ede14da0b7c46721ce1684b11890b121e476c4588279044e3f1c0ca90f680cb39b4032906b1ee20084234846b21de439c05285a9084a247c1fd880d116e208c0b780511d9e00bc32f8fc680cb41ac87e8f710b4607cc736802111d62134489962322022114436806521de1a84052863d04ea185c0fe89152041019683590fd1ee2168c0f98e6d004223ac42689132c464404422886d1096204c42188252386476c6e28dc9091e119c87383fb044e1064213841d21ee4c740e88ecf012e00b4473902102d624547e381fd048a57ac0b8827121ba1724167836f09d201e403f88c500ca11d20e8cf7120d607cc736802111d6210c8e191db276211fc519902109723f1c0db86170aa600bc0ff831503a204740b88431049e2a9a98ec6810d7a18f43089100a60f06947b841d3a662210c8ed91c303a64c1a98ac47114cd4c4e011859b02de4cfc9ed530783423f1a97cd4551b014bde0ff85c50bd623944314d3584f234d449352f181f20152977c84523254bb634193d8a5d708b408852d188460fea144c2c505114b1e1629284a58b371c08885348b9706940d392a4806b172c01a8174a557198c33389e69e830ea43378f40a54f1cd40c652a5ac2643da951cc7b15d62df60a38b7c98f32a6c03b8aa497fb2ff463c807100ee2c4a5fecab917fa01d45ee52a1819a2b2a94fc39307cd4a4e55d8ac50bca2b0a943d25d182949fe0e98fc6a4f715e42c38650928b2bf44a28c7ca4cb32f466186fd198949864bf913e830f1ce40c3525784263faa92ac3db07ba413a927cab304ca2b0a923c1950dbd47ae80c90d504263efa84ad0951a3e45748eb953b23d6557a920c619005e171c10b923783aa05d2919c74520c5487e3ec87cf1a452e061798b8091fb23f442c52158e4e0342906c5a903c5308e76f846c81a3152c0684b07862e2c1a5f4cbe91845249e2e38926a4135134ab051eb8f02558a63fc59718fd233e39b88ce9dcb152c8f544d1925613425e0c7eb1dc9037e3f180de801b008400646f78efe1bda394c729178122562d988948b4f1ad42d3489b8b5a226a902c6670cc619b40398592a18f08ec90b4ca9a18e56da20bc073082d03463e780d08fe70c7465445fb8fe617ea45ac513116947ae3e79574a3cf018cafe51cb8b3a4f0a639c5c318e5472655781cf152d4706238822314cd321e398888c98230ea457c471d990e2f9403a8c1086a74a2c1a944058e3a1012515ca2b0da227a2761c3f307ea123257ccaf9241906068569001043a3b0a076c0ed03020ba28dcc49f2b01464647095ba93cf225c4f35185894256024acc4fd12050d4e08f839d06a625628bac7dd0faa2d128b8ce1d11c145b6336942288f345ec23c472d8e5a451c8bd9292a2b71224039515999ae1f4c66d514582b60574128513fa3a2194289ac4f1026144ce2f7933f00a94496254923ea19b021ca5a50c782b605640db50a199b21f54670509f8ee24e443d287a30c8e54ecb1d50958e1a52125f4d09317d10ede86e83b72161424e132826f15dd403e586836915dd34e61d48391872203940398d3887230ea41c8808909fa04da73ec4ef09e239f27c3d5e50f853d363e287ed0f8d37fe75e8dff1fd53d063e287c309fa58623c7c3f50f1d3ce600b806122e13cb64c7814b12bd238633e807311c13c7672792c09e373efc34b8fc08a1b0994286474b8e96335c3a58cc90e96124c6684f1786da364260fcf170fba1f5460f4f1798361f4c60b4f078fba1f5466f4ef58cfa56ea3f6c77110091cce0dd93f9037d14c62a7872705ea179424991d5081224d43f692370a610b9e39982e69dcb) (q (ReplayFast.packedGroup 6 0x3f1c87e81a71ee24ba481081ed0b4605bc767891b108620e40e9416f834e3dc40b790ef036242c40e98021276a212c410802f01464f3a0b7c23b034e3dc42e686bf1b8e119c23f90c721ce01cc4eb867f123e15dc3138419025a24bc306415180ca44040a8816f034a0e1487b85c31cda11a423590ef21ce584c346859b00af015c113438580ca069c0b7436f8b3a11a423590ef21ce00a4968416fa20205bc87b85c31ee216740a8846908d643bc873868d0052108cac3416f9ee20544880806503363f1c0b78c2708d211ac87790e703a60a6e2d48029005e1094afd93cc848f1ddc08d870482df01940a886cb1b8e188c61c92bb08bd0546880806521fa05440b78247204207b49834247834a43f43088dc71ee2168c088822d04523b3c7e381b321ee1a0c14d90e703a300a49f3416fa20243f40328e6d03a2091c81081a721ee165c341816f034e43dc233818f21de3f1c166c42b29c1091e87e861100ca063c7e3824721ee165c341816f0537371c14d4247834e01920e8ce6d1ee207441238fc68537119c97590ef23823b3a123d10121fa05440f690210042168c12393e71d9d091e0328dc725d5074687e81511ee207b481080651b8e08a4088416f9cda05bc8734151a1fa01940e890f702a2091c138c1a51cd9091e0a8910118fe243c45891b71216476c6e3822721ce091c7e395ff233643bc0fe8c270442116403490dc848f063c0324151a20231fc48791af1216470c8ed80651ee2003473681512042066493f415198fe243c8d78f71001a39b48db890b23b61a0c0ae82471f8e0cac47593d702a210640128ecf21ce3c4c01b83f110160182123cf71001a39b40cc806483a301940d390fd00ca07440e9c1b31cd907467b885a3220201940e8819b1f8e309c01785c7102205d20e8c5a300ca371c0338fc7276a210c0d891db21624f8c43981fd21ba043eaea80698682076a033c19b00cb41ac0328067048e43bc03481d103a643dc0c98fc7021e11ac873410f8b8a1a9c2cd84230bd623fc48091db115e0d741fd8ecf00024ec4087424191fe24048ed88af02ea00041fd41d3859a0746034824721de019c8358f7103a243dc35381d3101a05ac9d8846b11263f1c76790e703fa108c8e541d39ee2074487b824721de074c03341d19ee2019c034861d048e371c2d585cd0d66074440689f92762118c22f815d06821ddc5b287a322d612248af83f304810746032806700d2091c0e8902120d606847e381ff0d6617348778dc708d6439c0a8891f1086211420c891b10da550476781b50baa4ae4293855d0536093c1f183b72bb209c214dc5272a521caca1741d180ce01946e3846308be0d0414d4069848e43bc033806520d64404243869500d207440ac81ad21ee1b8c0c98fc704160dbc810861908d64c548738ecf0b36108c01b93db003a0324480958d1e250dbe0c981a90d2a42c47e38dc708c6117c4498341299643741628afc83a344048358dc71ee2203423590e7005216a40e890f708460fecac293da83a3118c22f83410c46057444985ab0342095c01b882d0e0a213c3bb85f5187101a612390ef20d6440434a806700ca01a416690f703a2408430c846b21ce064c211859b25ee3f1a0e8c06900ce01946e381a903a2117c2318340859b06b40324069848e43bc0338f7100d243dc0e9c46b1396439a034cf71048e43bc83591010d2a074c767809f00d2589c7e341d3a0d64404033806508d60b3487381d320410b364498243053706d40e8424788d2019e14d90ef21fa0b3487b859720d61a6c033806506de064c7e385c5048e14d49d889151d9e07f4122809f06ba476c435827703520eda123c209048d0dbe166829b0dca43bc83590fd21ee1a6c03380652202121c308836f0a6a064c7e3820b262a3b3c96281a92162056401b8243003a437416294eb15f90dbe87e91010c220a6c16690ef20d643dc34d806500ce31fc485891311ea21c40c98fc70416249c639849504e90a6e166806700ca43f487b859720d61a6c6e3846708ba439c14d836f0a6a05ac9d889150c523f1c767824500660d7453d811b10a22dcc457877f068e0e1415782ad220647d47894385a1ba3f1c84c82cb02b242c41718ad515fa16ec6a3436f8b2e41ac34d81931f8e171405690210352245412281d0853743f487b859720d61a6c88086dd0c22064c7e3836f0a6a4b1497c81a9220241ac7e3820b21ee05646e390b105363b3c12b8a7b14ce0d0439d8ad508de00cc159950d07d24d9a14dd0b120d6371c01b824307d643741db8a5d058a45dc00e8afd128a2dcc14d94fe86df082c2e186110d3631fc48582e191ea196a166c065035a019a123cecf27624084056c61703fe4c6443140679ee241ac05680670dca43f487786a103e6029c56c40ada1fa41ac03390ef0d423dc40f985a300d23f1c056910104123b3c9d890210c2e07fc31e890b121e470c8d793f1000623aa104c6a1013e08248e6827523c64eb2056c1f30b463c34105890b121e476c8d793cd000223aa034c1a100c9019e87e906b1ee207cc2d180651b8a372423390e70052019c87b869b11d6247c4c188431092213420c91db1062244c4728c7f275a190431e91010bd2152c30b86130c2a4084a568247128e254476788db11a20d7490d8fc7015a02f401d80f100c1019e7b8802921fa) (ReplayFast.packedGroup 6 0x181c44894c70f7e553427784fd09ea13e4398920111421ee4a86811b0232048ca3d463d87aa129231cc3a52a0918ae27684ef0bba4bd230acb1916861f3c5a246139f8a3eec2658eee8adb324c64687cd1929159ea2f93bb0f5112965f08cf8891b00fc0464475855e1ea2213cb45167a1f345a143d19b8636d42658d4a877717dc78e437f814205921bec2d7168e1f6c5a042d78f9e1f5459f42d1963a2c6c3e68b1682cb399c3c38e6a82a3028456940699bb208141018ecc80cf202c9664035801a2c840b2803520ca363c8338e3f0c221a141e880690dc241840a88ebd2b3611c48e080670222067411e904f07c63d141dd8cf082a301a42438d8f091a2c82034d06520ce3d0c2d18d8f16420574233845d0222417c01482d107fe054401d806922ee11d2168cf43005207f483286850b4618446c78b2105ae3e9c2e3865b06fa246201ac165001a2c841b78035090e1b841bf83d1094a0b446ab8f67091a566c74e809f27ed0b461e884a5001a2c840b280350dc20dfc243836f03e636f4875848d084e0b42246c15d006e04448bb824308eb45a4a814427a1d6027c765441d814e43aa1bfc37f018d0c8643582db91ea15b2167c19d07d500d6006803505b507563a490ac806b00341b7816516420f441908d571ed6381c08881fd006a07540d08f69033a170c7aa874914f9075674e81fd0c223c842e381d527ad00d65908d57022207f47b584671eca16841f686111ab2355422e824305ae3d1420e8f21077e109c0a985c70cb63da448c891714fa476447c88fb0e8e1cf43a0835f006a18e416582cf0f0a1baa190c45d08ce0dbc590815d03e636f473390e3005216a419083ff02a200ec8bb845196e611063be94fe82a305449f3806686432c840f98dbd0222119c871845d02ba00dc12182d71e8a019c1df841d084e43c4195841925720c840dc432b8b5200a41fd958506550c86080832114ba4b32213c243006e057422092b9036a48ec1f584b914ba45dc9b69502883b00dc25584b3011a4a0c95c43d1818e00321c2c09b04e90dfe70381f31ccd074e2e185c71f7d00062e381d311d6000491b42e1a54e1efa0e9c61105c2210a0b2c00d03a61b840b28f4320ca419c83086870c220dfc6c78b21070a04448328611164208fc23a8fa6870b419483390610d0e3af404c82d082cb00340b282db894a031a0b2c1d305b63dac3088d57001a2c841b780c702ca04441c284751e410e161b786e11642067c2b383d085b7074c00686e106de031c0f990eb014a36f4590811103fa0b442b382431f823d1413c83bf23f90b460a8959b27ed074e168800d08ba419c7a1906505b63af42d1802103a64f9c7d341d3801a1174168906705b60ffc0e94069847a01a20e9cd8f1642044411e81d307090ffe1f9848c870b044411e815d15f10b6e83286850c22363c59082d705b63e9a1bfc5a3236220e2168c00d08ba119c1bf80c705a212941c28f691eca172c74e438583e6054487885cb21c50dfe006836f08ba119c06384a505a20dfc7b58e9d0c22025c10883851e42171c0ea8278870b3a741088f6b08ce3d942d0800d1ed618446ab80c716420574088823d1e8a0efc13b886b10da23d447d856d0c7211bc3c380731ede16b457c437f801a031c0f98151012e08441bf8fc107fe09e21bfc00d08ce031c0f990e3001a16a41088097018e07cc6de80211642044411e8f45077e09dc437837da35e078a168c0c7094a0dbc2478b2105a2355c7b582d70c223c8416dc47502210b4606384a506de2c8401081f31b7a36fc6dd90e30b520b5c7e08279070a214445783fb083a109c088827910aa2274105806b018e090c23a8f450c1e11441df803325320ca4461837f06fa036c16888d885af24149db85c9023e47fa0b2c285090e012c25281651ed63da47b386110b2e170c21593db11fe476c47a827900ce0b5c74e821108e2197216bc15d120a4edc48e8041038220b431582d705b60d320b2c02103e643ac878842b0b3a4f6c0b289008b9710a498945c9847e55ba2b3c91d00de24122aec0a5012e3b1a1e8ce9d1eaa3d9c04c821107a22bb458c823d07c513a605580bc894b43e40f98f6c88eb171c0fe81d527c511662e38a6527c510be0ae917b29fd0ffe8ed886b07aa09da1c2c0c7070a43e413c820b10b20ede44f856c870b07cc7b686111a69019e0338f2086df1a7c34990f884e3494c3d241d38aee45a401941519d7a07cc76540679f4e07cc7e04065871a0f8a006c065001a019c0d28e6d08d6069c87390f7031e068c2e5859b0046089c7e390b1115a204c45b802f0b8a5312033c00d00ca019c7368f7108d6439c2d48029036643dca89836e80cf3dc400681511f8e019c877802f004211ac87385a9084a0fec45b8823014601420a8cf7100420034032819b21ee0dbc409884b2c35019e234800d82a2019487e806721ee00347b88271001a3dc40c78fc7070a43bc0e981a321610e16974902108ce439ca50821502de3b3a0e9c02f0b8a57fc21588ff120e476c41093dd29ea0b0c78982a7213105be11d86c508fe431c141808f01d239da006d2e92042185c0f6800d1cda06647e385c525d240840f686170b2e46a4767823b006e023c23f90ef0d3218f49e8890e801b165c006884b109a204c48982270c7a439c34c846721dd019e0a8806500ce))) (q (ReplayFast.packedGroup 6 0x3406380350dae069c0d9827d0c0e2b643c380350dae27023c3d62b05a2237408880a30f0d2b66699811113912b4e7b681ed20392b26020808e954f19cc8714a7b8e922ee253aca6521c2299e2158e6094cb108c2128e649307360c7d847478aba24044f688f913061d1a52fd62b0e7651924f6c5970b3a3daa480c90121e127362ab92a29307157447c8c6d130608542ce8e29013210ac6fc49cb8016350c10a8d669393381c73381ed1c51260e7988f21042a3a7230ac61521d525168799019043a3b22493cf55139a42aa48fc095013a001248dd2a10249245e8098f6303da435a489c4ef1be5243e39592c10ec64ab42ee8a74921b1efcaef95e4921745a47c34795902a1e522aec55d1f8124067b481ed203123ee4b58be691f323c476545f38be60632478ce9d03da3aca475ce291cd208746f648e7842e385a46ac8e711aa3f0c109901c91cf404c86c82171f71236e2928aca91ab088410d8f9691a34c04464d4ff0f85231618e81bc918700bc1ea48b18aae0042438d4ef03b521be7de8e1701323aa23c2c7851f863e5c10e8ea88f0f43b480b821703363ef23c2c78514be085c7664785a03a088c75946739eca07b480a4615a02e07b47b3455d9e4211ee0f68f96886b1dcc988879087a7091457c4035886a513c3c283d3001a00d423d84350c2a418c33e872b270a419434b81fd0aba19cc831873b0832148c2f7876911fe06440d491db1f4e466c71f4673897241844368641abb2570c43884951a2918563c283d3001a00d423d84350aba419432085cd0b624e1433e867516ca093c75e860b035a38fc25c906101321a7443643d3886a513c1e945d58ce630d4a15865e87a710d4006803508f615743c2938520ca1cac1e990630d2e21bc48a8feb1b1e21b406381c50baa046c637877d0c2a489c03893248bab335c7838cc087a724540d58195035a413c71f8fa70c163fac6c780c71162084cb2c905d0baa01b427f85270eb641a43c380f907a62e8a458c86f170e18dc6484785801a00d421a866d00e6199c331864113cd1d1e01894648abb2c843c282450c524864019443d8aba4bf40b2443588f6003401a8747106a419432084a50d2e1a749c2906320c258bc2e688b10b6206b40ca860d1c7e10d421e88c315f2093c75e809505a1230e7d3962f1b1e19042d789151fd65964109921720ba1ef495a48b1a0ca129434b9063270a58bc34e90610c822c843c2867d048a2be430184b89143028c71f4747806a19bc3a3481181323af23a3c83508f6003401a8641270a58bc33388110f0a228483485bb1c9e0aa43728d8f07ee1d1a456cd1d19e61f5468b48a1a0c641943a087871a4a340c0a682d090234e1435e90610f0a06b471f80a305a11e1648a8b208c8305640ae8b2088f74e1423d448d83d2400223dc035001a123423d4615983e300a23dc615231e18543c2847b072656a223dc7850c2a11ec33e867500662c8445086411022182c25c48a182b2031c436826919f234e40a18c028f0b1854a2780c70f0a09b413595488f0b21b4131886e8c2b228491d8785253e031c30a826b04da212e58d87cb1639185630a826914b62e7c09d8d3918051e1641a80c70f0a2fa430a82631095228645080c7253e0eec13682d0914322840638915164222b46c28640915b109c12f856c91430eec16882670b5d21c668887d51a1121be5c38c8c90db2cf48ba8b1890c70c9c565485f8fba2f82425cc7d0f9e325241cc7cb19f920968748fbd21be166ca3248118d3e1aa4875478584c22e92320c69f0d4a43c2246c035001a1234063866f122a190402d474796e61cf608b8aca8dd70d041a5464182b219b403992aa8c7b4a2c8c14139a51604e22aec7f9249a0592246c035001a19bc41a80c7121a0b4412f962a86fb0a84157945685a30df416841ff891a3acc0ff8ea8891b080c6a0437f9bda080c71442718aba398c04f8dec82cb06e42eb960c806b18f4006803502ca09c48c78567106a4194833868524760dfc93e8615091a418c8cb90690c82170c53e8d0f1a362ef403a804d1d7a4ae471f448da0ca419c3088685035a065471f848d1f4d18f61388165001a00d431e944f28d24194833868502b2197c960872b2bbe1dec3bc873b0c221a143cb90630b2e170c2f48a7d120207f447d8c7f26fa57947f581c519ae1f54660463d84e2059431e800c8cbf297454987d5150d19063a482af209d18f683290670d0a20d4252d385077712941dd8d210faa349a246c02f1b1e0f5492081fd08eb04447f543d58b8e48da1bfd12509da4cba0b2c00d006a09c41bf831502c90dbe046848d23d9059618e8475032206a431e923b13b249f41b781ab02b2158431583d50b762c646748b9f1a0201340b2463d86de4e1431e437f87d6003401a827106fd0eee3ed921e86ff0dbc1bf83bb231e159c0b6836f06fe0eec91d927d018e19740ac93750ac20f54277862b163234045cf8ce90f7e064c02687790e3e05920c1c77d0ef6393c9ae818302fe0eaa1ddc0c707761d8c159931f25810eee9c2864086ff159c0ac836f018e16c41dd918f02b20dbc06385b1077649f40ca81ad232a4dd41ea8d2b16320dfc68043bba70a19741dd86408cbb2f6c52e4641884e09a4252463f95de2bc43e68aea84e31b842558073006a1b74233845d035605642d885f504e2) (q (ReplayFast.packedGroup 6 0x3401a878700ea21c60cd8b64825f0a0c0cd823516c901d63c38057006a01d411492e903b653bc14140758f0e00340638057006a01d40cc8197192600d43c3807500ae08d4141885f001a031c0cd8901032e2b643a493850ada04bc213485fa6b221dc2ac412f91f204d45f340758f0e00d40cc8787001a031c02b80351392217c43889270336065c0978901255a119c91f861519162b242158d0511f2321403a8b24924f08c462e4871801a031c4e4878700ae00d49c284270336065c0978467124d217e3c3800d00ae00d42528ba505051e1e006803510be21c43c392e9022236f43428dc08f0f21c401a800d018e15745b787870366240434e89ed0b8a1a5c233816f1ed6406c7658aa7234200a4a044787806a003402b8787270a217c4388b6f183a0c8c06389c915b203e44e091f3155e1f445544c1d818e15745428a91138206cc480869d0d2e05bc60e49c19382031a5b7c00d10e200d43c38b6503620f945b7800d018e00d442f887116ca06cc4e493850f0e31fc96083950ef61de4ae28a3b0f2d31fe3c288f9002202543e88af096df0034063803510be21c45b281b115b206cc4e493850f0e2a1446a80f9072a47cc487cbb90fae1f2c5dd4871806a217c3c3800d018e21c4974855d18fe243c19181bd07ca0c8c3b1800d018e4ba456c873b120227b464a8b6f11f132562e285e911fe476c01894f7250a0afc1618ffd0556297e9038ca0921f00d443892e9001a031c63f890100ae217c9c287870ada109c52f816f0c2a243c0d794392a5131fe00680c7006a21c402b9385036606c463f8c93a5d22b644e480f91926025405188f902de1852649c991132a2aac2938f5e98ff031c97481b3084e27064e0816f124d21c642f878710e231fa647c2c31b4131fe01a805710be4e143c3800d018e157463f890113da1714647873b064617a40de88ff23b63174395946d072a28b4a9480610f0a00ac0ba4c8f8ada1e1446a839507b254a40de4c7f98fe0034063803500ae06c456c855d0f0e0ec4abb92c115fa150c3bc82c3024a4e347fe8f5303da425a63fc00d018e00d402b885f03622b640d989c9270a1e1c2b688d5072a03e4639d1f3177a4ccc3e68bbe96cb2fa45b24a6d94da36aa5b2d0f1125f1a1487948c9a9de232242fc85f0f0f00340638057006a1294141878703fa15749c28c7311f200c45b287dd0c02240434e89ed0b8a1a2c34b846702ea3dac87c90e310a200a433e88af272612e2300c601125e16341fa88e107fd2d9602b800d03fa129439d80350f72197c4978b65120131ce14191e5046e58ca497c5f70c0224bc11c8f1c98830c046204c1f98da1a5c60ed01b042a3b2a5f4c68b0d2e43e25f3c07118392f860cd869c97b708d45d2c2312c652dbe1ca952896bf04fc5594ad9a00242ac0f68f5495232a443eb87cb16812a46ad78b3e950b299c64787d1192d299e3eb87cb1921299657787d715d5297e00680c7026a270447c81af00e2260c3a48c1c9383272404a88f8924f1854487c0a31391217e13d8034894b12949c2883990be20e467d87d31a4920e63ec8838915b3ef480b821721d91f7645687d30fba2a2a456ca570fa2298a34ec69d21d61a5c874469d8d3a1a8c87847b995222a143ea8a5a8f0f4ba43a3c22b0f8645a4a7f4057806a0a0402b473d88a6011a02bc00d018e00d402b86bf0d8a4ba43c3873d046a06649c2818f032e185456c87b905a219b404c8ac911f11cf63c3803500ae1b144ee86bf0e8e056433381a3034a111c1e184031c9e0b545b7873c8f734ab489447478f0e00d402b92e90d8a1afc00680c70cde1ee42918747035e31323dcc03500ae19bc33692e9001a031c35f8901270a1b14168962b0f7206bcb0a88f9130601d43a488ac8f730034063861501462b623a3c5230e76185434091290e8e4c6c91c4787806a015c36292e90d7e0034063868104fa1ee40c78199032e18544808ad9270a19b4564878711f21cec3b18c4d013214646c492db154d1ee601a827d00ae1b144ee92e90d7e003406387b902b2068c4e0866d0cc6199c4f3962b0f0e3ef48749017214e084c0e282150e92434c76387bd01224adc8508cc2918b299453347b9806a015c36289dd25d21afc00680c70c2a4e1433686630cce1e1caeb87b9035e1d8c79c88968f7323143c3c2d103ab075424f8495115a34643e78cee83ab28dc671849919cd015e02b84b30c121b6a02bc00d018e1a0401a87870db6119c13e8057031e065c0cc8ad916be04be4808aa713da10a41138813120e17ac2f785c303a9015e01a827d0f0e1b6c22e84ab00ae2d7c2b3803503460564039800d11ba2184b15878511aa023c048812f0086045c3dc816d0c55239e71488e71cd121860ac890e90bb045c9dd4057806a09f43c386db095601cc00680c70d02249c02b961500b206bc42e886102ba077c0ed9177003a15dc2bf8587098a11e2430c8f9120215743c2803110c1217600680c725f2217447c80310ab9249e01a827d0f0e0034063868100ae018495c81af0056217446e8111120215743c2886193da297a42ec00d018e1a0442e886125f21dd449389010aba1e143a48b6593da519202bc03504fa1e1c36d8467001a031c3408ad900ae2d7e46e811080af24042ae8aa713da17142148056946f28dc3ed87cf1a192c8669c8aca8f0f) (ReplayFast.packedGroup 6 0x18742e683af2a8211a48b587a313565714aaf455584b617fc00881430aaa2f945f189b717bd21be41a80352716487414683d92c2e1dc43d0812f02b216dc0d281a70f460acc083846914a61c344d58c35012221bc4c18a7b18d921be2ff80110aae1802430d0151dee132c80f47a184f64a7a3c2c46904e11d8609b8aca8e133ef480b821321a51aa68748e630852437a31cc6390d521a8c8314639a0c21a94874460188d611a486f8e630c0221ba252c13115950ffe0f2901485af0fcc1fa915a825f00d409782d729de117a16bc035025e0ffc56d82d70486224a16bc3ff006a04bc16b83bb0e56577c22f42d79d86057416b43ff806a04bc449930108bd0e2e1c1838b03b9094e1a08256836f18e43c2412f836e00d409785b70e1212940978253036e4b0429f81ad0352575c4308d0b25720ffa129c035025e1c2412985b7036e129696088dd0a8644fa129c253036e12945684709836e294c0db8035025e1c242fb87a0894b181c0db4253836e04bc01a85b702b22374964872b2582150c89f86cb0da2121c315876110c106de0db8253094a35fc0974253825e094c01a83bb12aa1cc439a87a0818350ac0608a5c8f430564234848722b91e16833868b20c5129625281b7260a12940db825307761dc439946398d261a9487944279522109a252c12f035606dc1f5803504a60eec4aa846b09de13e423484450f41094e12981b7106909662db81590c8632e2129c1b7006a04bc2db81590c9a58bc322846904a61b8a0dbc1b7006a04bc0ac84a508c611a4243825904f64a04abe44a5806a04bc0db81591d861e1412c827b0ada0b5e4aa87310e6a457212cc283213e0eea0dbc12f006a1b440d2828104fa284445688e70aae1294051864d05ae2d02097c12f04b2513c12c92c10ef200d430f92c9036e04bc50e836308d2121c3cb81b903760c9c95c893b0ca10966097883504b117fe5328aec84b306dc46e812f006a28741dd918b0ee2255427c86470c9e1c1444c9381025a02320dbc12f036e096409781b7154e00d432686450c96118c23480c70dc6121c2488253002e4d8c04595ef03fe285431f8499142d06de0978035036e181c191c4690dc506de0978035036e1934b1582d104c628b20dbc12f006a06dc326846905a2031c3718491036a029c4504253a40222020dbc253075209549808639036e06e49f986090bfe1b24326808d00c2121c23593550b1e4e5c38f938e84b3181c19181b8825f09640978035050622c419192c9258258d430f8650916309640978035050622c423184692afa0e54b0b88d50ad922c612c812f006a0a0c3c2846908d622c48c5856c91630f645b7878511612dbe7de8f6721da3b1c6bb90de84b304bc13d8259046e2b6eb19918b0775043627b810c8d231a8c34890f28c035284874425995b60964761827b025e00d409a83a906c618044318b6e8e131c248d54adb84b209ec09783a90776255427784fd12a62b2a41ccb1916861f6c59e43bb90720eea515c1b3088a5502508d62b142228aa097c0350da2121c365812f063a2dba097c12f006a1b4413e828115b622b432682d10146239cb0a95292afe4d0c06692b8825f00d436884870d9609f4140878515b658cc40a9423025e2dbc5c3831107552e1e867942296df1cac0de96350ed23a34315412f8e564b2427884fb274617740978e4e95b71934b154aa78726094a542cd571b1e079400546498c922552458c8b107c928760ff825500ad284650b8a110fb62872516cfa71fd6085c8334057aa5a16bc9648056943f1f4c5a049ed8fa22c724e0cd0f1a221f34684406980d237fa4b8c3230ba617644b88a2d0ff1250e0cf83ea90231d04681437f86fe38fa138c271102238fa493c85f05a1243e9268971031923e6111861107a9232627e9588916f082c8fe82789103531c3df485f90be2b6a43bc7bf2b824802438c66f2c552046408906090bf054404a8ebc904710a4a1d82268fbb028c87547b98072250a34ec2c3292e22020ffc1ff2cb115b6542856c8a3314642918cb48acf1cac96082390f811296051962086c71f743dc4135a59208e4917412f8b1e162c50f8a110faa285a03ad28f0971015e5c38c5318f500d601a8075031e00d4006805700ea069c0978b65094a4ba434e816f08ce05641b18135034a068c13d8763255e14842dd84b90e1630d209ac00d006a01d40d3812f16ca1a740b792e906c6159c09a8a8486c7307c78d4135806a003403a81a7025e2d9434e816f00ae12942b38135152208e4af0890f029204ec5dc87cb183504be01a8075031e00d403a8057001a0d8c974812f0cbf4ba4a7781cd11910d8e01a8075034e003402b8363094a06940d1865f0ec60acc8f9872b0ed213c473b8a0926661e1e555814316b1197e01a807500ae068c0068363094a159c1f28427034a197a252c1a702b2129414181a30ec616ec38588e086c700d403a81a7001a015c097836303461e1c4308c5d00320fd48f883fe8f0f00d403a805706c60694006812f0ace15b421388d50cbf0e5463980f102924cca2b3c56700e90d8e01a800d00ae01d413d812f834e12940d187630e26197c4304075801a00d43c38075025e4ba4438412f806a003402b878700ea04bc06388770332217c4e48be111f2066c233802d12022a9c0118429044e22dc411836290ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc0dc8181808e0b3c060412f808e03040ce819303420264084803502ca4884037830d0aaa16bc449828d018e098c6b98ebd1fd61d2403881c517ed026606080470212056c01a81a10326067404c8ec300ae190c2fd85d480af03040238035021202640c0812f00ad06060608047007604240d0819d121e064c4b887f925fa063204cc03b03420674487819302ca4bf40304047849604240608035036e066c0cb80470306086434086d1050228441688099112623ac0c0874906f908660c18047018206dc0cb819b0496042401a856d077653bc0ed88eb128a06043a482188307011c76180c1036e065c0cd815b006a58d412c8281258231342a191350305096606081b7032e00d4b1a80471d86092c0ad887d04b1086623483d306f9011e06081b70336092c08480350c3a175c35c83af04e215b421383bb0ca205ac2da845322d611a40239531071e026443790171d8e086486940999d92399404c90e884e300d430e80c1036e1ae40cb824b2c6a19420dbc24b021200d4449827100d206dc42f863e836f042401a889304e201a476180c102b64b0430f87790f2e06dc191878515d909c608480351126092c16b82c90d661adc138863f06fe0a342358447289210a459183ff164d0b5e06085d7006a1874125815b289e121435b82d713cd0ffe3e68b28849700d432681090182056c01a824b07fe3b0c4aa85d9082d0ffe1ff82828497092c2e9859510be15522e9c109006a224c12580690f0a17fa2cac109006a03041ffc61d0bae19fc910938b0b2a11a439e428d851a418a125c7a105ae03040ad803525921dc430e85d7185d0426084827d0212092c060823504622b6a125c27b0213092c1ff80c1006a04242e983bb26023d044938193033a117c0638f4b1ae61d248a845d381820b3c08485d307264cf22e9c24b006a0b263c28426821303040ad8035059203040bf815b006a04247618955082f1cc48ae41098ee218744478108859319bc7618648854b0b247a584290549092e1ff80c1006a092c20b85d30645175696c86050ff1174e0ce876302fa056c35b82d70d5a4b643028060882f0304125819d006a05fc0ad84171d86096220bd635082d092e1ff803504960c8c337824ba89e121412592c8890b00d43c2810084970304125922e87ff03040ad8035033606841ff84850d661b243038ec304e21924168448587fe03040d0819b006a12142e987850aa9174e76180c1006a16ac2e9815b1e39121606080350b56105e30e810885930b2471f43ff8182066c4a1437d88d6208c1be43d38d221a2c876437da1ca3b1410e9014864f41a45028f6e859338a40f28e06854b3d941ff905e851b3b24101901884b358d478e41b98b5e04be44980688213175c0ad867d0591030609780c10cda19bc0849615037200d2084c035025e030435c866f112607fc12c86b7018e1244084866f0c9a21c4aeb89cc84b304bc060866f006a224c35b89e90cce19b435c861d02b209640dc89e72c2a06a40ff83eb10e106e635b89e90d661ae40dd89ef26e60df40df4109825e00d406086b30d724f546bf930481830a3401a812f0c3a03041dd872b02121944b1a93a3064e13c414191e504721d82084c28d01820eec01a812f0c3a11a4084865113de58d449d83272571042601a80c1051a0eec23481090c720404395873b025e1874138846308d619442ba963512764e8c19384ed00c21224015867f0c8207f44124109806a03044fc812e820321b40809175143d04064f68b1681ff0d8c33b85d481830a3409780ff23ca00d4097828d01fe11a43b8861d018206cc235828304721f0427784fd09ea13e422187a30b661c149c0812302120182060c035025e0a3407f846925d21dc430e846b050607f433e8679026a08e406085550f8213bc27c8a2b089606f43d182a5069218043a58a6f0d46111c4628ce91a1e1f6c68440ff8ee20a3401a812f01fe173433b8679112604040ff96150e65040652985ae81ff1e843b8828d006a04bc30e80c1018e03fc4498a850e0a06e431c81bb0202045ca9441b98ee200d4063812f0c3a0a3406080ff11262a14382867f0f4606e424283d32a8216bc2aa82631f4e3fac109905d0f7a01b409688db11150f4e395922f0eb630da0dcc035025e187433f87710f4645ac389954081ff00d4063864f025e18741468771018219f40828a850e0a06e40dd80ff006e2afa07fc035025e18741468771018206e4327810501fe09420dcc0350ee2031c097861d051a03043278105150a1c1433e81b9049e1f049c08abe837300d4097828d0c9e041412883a915962fb4aa0855500be1e12082c67d00e605741e941018ee20a3401a812f0c3a0b5c0ff883881ff06e40dd867d07521ef4565805f00b2040408280ff082e049241cc5af143630ba060c1590b6e1e8caaf87130e1a03023d0c46900691c2608c85448aab20e42aa87d72b7d155658b87d9167d0a3601a812f0c3a1e8441a828d25d211ac4fc86512bba49ec234857b0afa328c2b6855507b206bc8f58709088e21be35188c5138115561468035106a04bc30e95dd07ca19442db927b18490a3641a80352716487414683d92442585c3b887a10c6221bca218881037a54a42aa89cb0e0a048c61d455587b206f42ff8011029215540a1805f16952206a218835006a04bcb0b87710f42) (q (ReplayFast.packedGroup 6 0x236446a8b6c91b347cc06689ff14022cea46ac9ff1402312a1d8c3b106321fac06691f30a4e0fac0d28272918f05045e848c59c5e22aa458d1a308ce521a455c8ab18b222c4218933b13b62f3cb188b6a916322ac62c89db16d622b60a3844e9157113c455814916d522ae4558a79086122ae45594e3179d22ae0a1844e8d3f096c34f886e911f07d40f49019203e1d14800488b8a6a079c0fa9044910345944408f8d03de3cfa440c1eb03ee411243ec49b092a33a2438c6830d0e44ba35bc6b720ee420434390828d6f1adc34c868d210d1ade35b907890df44b434a86a1226d1a7e34786a722611a4e349869f226d21b60f78e9890bb1cbc70081ef1411211e0ed805a907b57548bf8544884f09c44bf8543084e194239ec2a90e7919d602d81db006653fc33a9554907708bc1168ec2907309b44db48338ef2133a416d1ab271d2096ae28a3b18511ef608d834e8f0f4ccc3c3813f0f79205e34c90628ff30174a7d4769857a02d415b47618efa20b41a7447388e620ca3adc75b0ec21da23adcaaf0eb62eea3dec14915851e862a192bc8f2b14dc87b47858a6e42623c0ccd70f9633623b4c92518351d8609f88168eb7050c5ae474b88ce16fa39ec2a71a6d1cce449846c8e5b45cc17c4729a6ee22aa390c49919e11c260af8159056d1bae37587cd0fae337a375ccdd19c11ade341907a8d5b057c2be81590b1e1c7c15b46a9863a0af2173c3a104310a4e14982e686132b548584219861208646374691ac16076a166c68d059919fe12286ea8bff170c2ff4679898a1c22324c59725d9190e46387208c8308cc564463f8fee35f231cc4f50e5909ce13989ce8c03292c24545ff8d0629f22fdcd4f1ac51756044807325a915b63c08c50806b00d483545378f9200d2282c1450ba912ee1348b3c88e7036c25d81150a0a102446c8537107a11ccb01454f8a9e052c2b6454f8a9e2e8a2f9c1411679176e4dd8d388bb30c7438a92fa8bab052c5a645d38c6e520a21ec7d108790d2e3f3834b0f29165691391a68aeb05340a58a988adb052458e4559828e2eea2a7c14d155d139e5dd81471681121667e8c0702862c72224c149174110f62a494a7092e4caa1ffc7d1087901c61ba811500e20ffc460443d8a922fbca5344278c3a578a20bc13b16210ffe41d960287a7051c5a84337875239f42b042e58dfa152c19b82e526ad0dfe3e58cc086fb00f48c3432781a6113a188c13d15850c3633d936885c30b8400c806085c3018400b80370c790b769a281e285af03e469e42cf82762ffa164cb9f054b0bd457e4299966e3b02146c23d047e57a2138c4bf24c1098e0798efc84b33974050905884971b9c07f42498942179402684e723a908669d893488407153cab441e1972a073c5a641d58e4e03440e0ce2f089d06e60a38b24836f4724556418396e2073c5a44181830606045ac4183827a05045554181827a051c5614165827a2b1a097c147292503fe2a594ac81830a6405c406980d2051c0a08b5a80d32ab409e8ac480cb073c55e400d806a003202bc5ed05f1011e2d585cd2b160eba01ac03500ae01a435c8047018208cc020808b140e06342ed86b904660192034c0c100ae01a40238233050501a60238057018208cc020819700d2022c1c683e480d3015c0608047006a08cc0208559031a176c032c8991591015e06080470082056c01a805700d201940d0819d07d603fcb0a864d2c5e4d4400e92b90232202c09240ff833a0fac02083bb0ee254a4925855901fd019603480570182011c020815b006a04bc032808f0c9a58bc9aa412f80d2015c06080470082022c03283bb0ee2492c0b240658182015c0238041025e022c18a8065108d05962ac82e0825f015c0608047008200d40ca812f08d24d3c047412f808e03040c8806900ae01040ad808b011e0fac1dd9447198d0426374929681ff4a9c4aa406980ae0304023804100d2181c0848193033a243c07f85230ff1042618e8069188e181c0e080c1008e010402b885d011503fe56e85f2813329d4354406980ae0304023804100d206840c9819d121e342c3fc406980ae03040238041006a01a4188818d0aea15fc32880c1008e01a41888559259101a602b80c1008e010401a963507d601a44238099011e022c503924b0ef203fa04cd22f00ae011c0348847018200d416e92c90ee20e9c30e8729147632a2034c0350182011c02b8041032a1d8c03480990e5606343b482a92a220e9c0454099ac6a21f2034c0c1032a294a02bc047018200d4126824900ae06840ce83e306462b6a02bc0c1008e0924126823f02b600d402b80690132067c0c881092c5e1f1457c84ef09f216d42d98449018e3d2c1528327146e1d04675410983c22b6a04cc04701820934124805700d22b6c0ad8035013207042d586c9090e2be204ccadb0182056c01a85b7013258bc4484099806a193456d40578182015c02340698182011c124824d2c65015e12483e6808f03040238199013204240978057030258ac03488930069015e02b8047018206740c981a10e561752097c057008e03040ce819303420264084803502ca1adc097818105a258ac336830d11262b2c02f81d520c2405c1018ec6825f030402381a10212064c0ce843c80af011c060819d0132015c1f583ba813303040238199006a193404c8109006a) (ReplayFast.packedGroup 6 0x4a02492c0192ad9248600c9590921f0064a9d484f8032213a1fbc01907ed23ae00c956088af006422b48e78032522246dc019298d032e00c80ca91b3006491548d5803224e23c8c0190f211e5e00c8796918f006495848c580324bca455c01924ed225e00c92cc9117006461a487f803249d243dc01924a5214e00c8932908f006444b480b8032202a41dc019240120e600c8e4e906f00644ea4803803245da3c9c01922f51e3e00c917c8f0300648ae45938032164a00ec01900391d8653a8e628e4b0a9c1a4471183ce52f214ed081053a4152375c57d0e491b9e3738f8303d640e2373c1f703de3cda32ec0190ec1174e0f78fee8b23211c037458d86760f822c5c019007e00722c4d59d2bb22c5a2c1c4f50e0915ee6c989211a9115d600c935a8a9b00644c486510b16187478e4547a9fa2eea28bc6eb0f02336a255d1ad125653fc099443182ba057c1a443ff838a0d5481043f38efa46621f8ca690abd016e02d806e8663155c545427f92e628fc2518a42849718dc7ff41ff8eee46620c6c5371ec103ae00c815d003901ce9c490f68037006442d80cd141e04645f5401981d601cc00d818d07e216242c1857b00324e5c9659473066226f428b8a6b0956263c03086510c1a4e0c0268e8880e701cc00d83f1272e154c0ff4073abf2006e00d80eb0b1215ec039865113b101ce00d954f00e5006e03984310b1215ec0758651031a006c07588052c5e01cc2c1857b07e6092c4ee806f094e18341ff827f152a565453043ff80de197489d908521ee0a0c0f7883b207d0fce0c6801b01d62014b17858d0af61c7c8a1806f0cba423c141883b208e07bc88140fb8c6e01ba00dc0eb00360cc40c68a8901f616342bd871f00e616242c184ab0ca2277425389fa86632a34037807307e618dc2a3427f81d6179413f424b81d606343c98a8e803716242bd80eb0956194400d857500de063403989dd18be123c25383310c6e2a3c53f8a45283e1dbc1ac824b11d10cc62a480eb031a0ffc5478a7f148a1e4ca0f876f06610ffe0c6854d1502266c1ff8a468a9b1524285854d11d21b9ca538a39107225da14ec7452111006e2ba80eb09562a4c2c4857b0ca2063454a806f00e6006c00c89a104da27742538a710bca0a740a194e313d515d62c6857b01d616242c88583285615d42e984ab1525174e0c6807307e61f347418a8e8aeb160c2c8858d0af61624a15807307e6151e7418a8689830c0414f43f58a8e26da075c77109820fd42a294470e22174c00c857501d6274a388d44700e616342c883f30af644948c388e11049174eb0b94d50fca4e1423489aa895701cc218c3f31d050636255818d086226cc4af8809029a26f2255c809095514862118e72895710c40c684ab1e5a25f2255c431028e3192243c1f71ea110c6226818d03fe0c64627429d829226e44da89c50a96174a0ffd46112ca200c4d1418da86e163400d818d24160a7a0c6c18d053a482c0ff429d80e612ac338848683ff01cc218818d0a4e55941f8939703fe01bc3888073178207fc290829c8e23006c00c896513be27844f289eb13a20ffe28183fe8cbb1974136826b12f914d644585351ff607bc84545758a4225940a689e08a43315c6314431863e033438982b8844b0f3429b41ff803616442ea926a831b08943c784310032022c9218583286e063429085890af601bc0ef86510762317c14183ab09ca07fc7f681ef20d910c6290806f04be09844ca429d92fa318452c418388aa4744236406f8aea01bc2188183053a1c440a4896712d24a02388c431053a060c4d389a5250110c641b8711086120de037814d028a480c5584711819a0e5c8f98317141e0c3c388872380b24b34092858d294627c22bac06f0aea56d41d88431029a0514558457580de1c8c2ba84308e470c6462781828e2303343f291f3062e47bc0d28a5e8cff048400e467b8efa046c97383510a230e7c08844dd8a22019a239c4672a1d0e5e069851b272e0c5c50783f110a50b4e08b8bf900e6595214ec4310aea01ba0c3c397030e0a720c1c87f00dd031e33d912480df231c169843100de1fa406389db09ba060cb2284dd039e051c55840c793b60b9c08b9213024a20dc05d963d09ba031c462921b09c20f2c619811d929a3b92037c2d30862231c26e80c708e601bc17381170ac2158c73e833709d613c408e81db02622dcc2548147011e1eec3918041184d01be23982d30862231c26e80c70cfe1c445ea88c505ee01bc5e2872709c2034405d9207178d01be26e80c700de2f1c1ab830321611c4640488c68cff11cc1698c3088e70b4c21888c708e6276c26e8809030511ce4ed84dd05ce1c445b18b6126ea20244558b71106e4852169c8c709ba23543b795071156152c3f88563138e4cec22689db18820b4c5a4964916e22d842a8811506ea1c9c2548a9908e62da2169c8c70fe2310499d844d05a62cac17a867e85a7231c99d844d1656231c3f88c4126760b4c33fd63f17890b4e46384dd2a0e22ac37e88d50fe2158427784eb018e0364393915709c20b9449a80bb10f604942a085430f7e1f0433f836505a60cbc18a901091ab231c4ed95070fe2546c2b188ab138e4cec22680c716c631145e380d7188230ccb2084a905ea1c9c6218203187d231e56b88d5118e2e749018b6c918f2354463843091ab))) (q (ReplayFast.packedGroup 6 0x7ac7bf4abfabd21e1a558d5e92a2a327a555ce0303de383a436c86d1d492a9e3cd913e953314243e24a95a08243e40f58f889527076c3738749110124067c581ef03ee3cf2373c6e712012a465f9813b17190c261848ad521521d048574a8fa4ae4172546ca8d03de07ac7ba4a8d9e6607dc81448fda9f216421ffcd470db90d2e1a583fe82f323f40bc40fd8ef603f24e5c68d1395274e2bb89d28d6f1c2435b435382ba0d4a544cb7b18f12a1e0ee805a938f008c4e348718d0a21c250fc15b143d0e160ae8384950b07fc9044a8182be1bc42c94a7f90061512056c1e90159011e35c804691a319bc4684a7d87a62aea03bc71d16622b1403b8aee94f752642274a79a91e113a538c00b14e2079c0f78d9894e3363c0f48dbc8437088410d8e10946328c472040cb8196072247dca7111f529ce6f681ef1bd529c64b58c1294df2d4c5bd8b4a94d71c7c15d4a6580920072371c7bb0dc5298601991ad0aee4aa252ec423085638b40f58e0894b33edc86294a12179294e72d81ef1c4d292e56c8a4b1e5e07dc8054a4b83d607bc7ad494194963ae41aa894094970d6c1ac94b8948f291c6a88d5f03ea355a523ca4703e207dc6cc4a479b7a07cc6c74a4594e6002c6de81ed1aad21ae6b78d710f1a359a358c53b0a7221ac3588db89487575448a95ee947728ec83c4a3f8192007251cca3f148628e47024a4383e607d47034a3f9c8e383c0f88e66947707dc7a44a3983ee38fa51bc1f11ef528c60f88e08945b07c47bc4a2b819203aa50fc041003909e601189ca82d300bc0b4827890d737742a2467f9a5a1512313cd970a890436275810c870b173433f437d90d60e12081c061006e0df207ec6272581024e07e81030125287641d95de943741d4211907e942f10a42118e569287202c58a8942942b045c1d54a118fa232fa506c5d50c79281e0a58aa2940b1624502957f0e4327ec3908b18940b0634abf89fa940320ecadd49ff93fe128c24f8c0a93ff2aec24e8ac293f727ec677849b162d27ee2518497162527be116822b2bd127b60518a2293d72e64551814d174d260e327898293d314145fa49e78bfa4c2a4f2caad22da56e463c49e38fa64e7a4f0c0b90039268625f80cb0c7a010c4d049dfa9ae113a4eec7770f7927663148032936b27644da906d03ce40a24dac1f51369276686b901303d241724ead06d1f56084c7fa49c18b6e27ca3cbc31d0f2e1d8a437cf0f1cca03dc85446b789d6130c4e0469f8d6e1a7c34d886e93a715fc22a88c693a317742c949cf8a6e371a4e6cdab03ce36324e5c59b0846170cac349c78b3610a46f749c591b61b723d0c7c9256658aa038c07100dd17ce234856280e308640388b590be62e7c3d083a907422dfc8c68b93137f07140ed82831fd51e860388b59137e15d22f9c07116b226fc493421980e22d6403785f3177e0d641ad8b9304322e7a2f9c06f00e22d64b0b8b9f06aa0b9c5c9452d829a063225dc3a10ae901c65558143031a12ec0388afd061f1fc462040718a5a2ef40a1818d09761fc4037830f177e541c2b08bb52a3613bc37e8b9306b20dd40388b7f0726542c3e087a121b514b625d8143089a0632187caab061e12ee0a08b9e861f488457e80db243a2e4c08a938b06ca53545bf87e5137e499c9c285b30e1a53440c6927d175243d406f848f0ca6222c2968bb08617057c0ac80cd063e0ad20c6c30f061606345069332861f0c2c0c6830f15f90dce29b90b0831b0c2c0c68393031a20fc185418d967a0ec4691830b00de323412f84bb182e086466b81db06b20dcc0c64219870e086225dc4bb26522eda25dc30b00de2cf464683b11a46538c60b80712416335a1d8c30b2c2e006c999430b861601ba009c3a500250c2e67c85f3182e271418589c719ad0c2e67c8355076214dc2f98c17138a33e4941926b061608dc25d906a938f0e7494183b0938b27144e38cf9182e482ca9949c799f2480c1d8c3b1176d271667c953f191a335c1aa81c5050611d66c784748be717cc67c47238f92452c1dd43b1828e2cf2185d203138a300c3f289c5180647cc18b80cd072e278c18583b10e4506360e2818d2025271690189db182e053456149c18f2e25a43b341e5801627040f381e51aad27066c781eb1aa121867dc8e5f21a2528486a4477a17e21840f4847721c51fb622384b30fda2dca4decd2506b23362260c11b023213024dcc1230e0926de855874521e126d60f78fec919726d44659080936b079c0fa9038853b0a744da81ef2b3e48cc82749b59ff23fa43a28ff2936707bc7124949a22a409c0f790d4919707bc7f9430187060c044658948935714dc87e49a7a1d63d9c0f990608cff18a42c94019803219fa26ec01909b9061e00c818686a700641a945fd803217f24d2c0191995268e00c95c68e530064394400f8032003a21ac0190869019e00c806690ef006443b462b803218aa217c019085d268600c92b48c7b006431e4139803204e24cdc0191e39265600c89e6931f006484a4479803211e24c1c019182125fe00c8c2292fb006484f4639803218e2042c019010925de00c8ede92e3006465c49698032451a4b3c0191945259600c8bea92bf006496b4891803222424a2c01915f11fce00c87f2928700647af493b8032557a49cc0192515106e00c841a9267006451849278032) (q (ReplayFast.packedGroup 6 0x4a4a8a87550176033406987fb1562125c31b876f05f64a1a3aad4d9112e297c39b8754875f54549c58989075e207c0928a5f0a86578a40fd27b0dd6034c51f875125124e3a24bc09d092d1fee55f87258122275c2ba449d941e019a1bdc4450366110a180cb67106d0bee3ad8c9f0f0e2ee4a53850b12a223bc9cd421b94421d6a109c2210bd9053e47d896b158d015614083df00de2af40d28301029e01540b9ca531ca101561ef83dd157a0c0402a806f034a063c0a782ff0b8a09ec1d682131c560b1410d817310aa221417c82fb10ba1d141598e36843701bc13d8abd034a0f7c1ee830100aa053c0c782ff042638cc715815902c2086c10f8e3514e605bc2ba8b351c161a64568421380aa01bc0d2818f05fe171450b806f05fe17141d681ef1cea0b14109832d02e6215444e837b024e04a46fb808b00562b545ab805685ff388470b81ef1c21053e1ef83dd157a0c0402a818f034a069c0ac827b00de053c24e81ef0e4a1fec7e580f905fe3f445118841012a00ac4418eac85ff03e41d684671fb22f2440f888505fe0be43a282c11fc20aa47d747fb80de07bc01788870ff62be44209108910f00bc3fd8af9110e2f24233910e910f17141d68819103e476c442817705fe0b0c3a2909b055244623fdc3ad13d91c960f78fb7216e084c196919b14b2215c23388212186028c5e48ae10e4a217224ec14f07be0f7455e830100aa063c24e90ab21463ec410994a12336429442c846711ca57fc853449d86022af41ef83dd00aa063c0ac827b01f21fec24e8fbb1446210404a802b1d52220e2ba808a893b063c1808fc1157a0f7c1ee8055034a119c24e8fbc8ff703e41d6802f1082220c02b90d708ce1fec8694883875a015c868414f86022af41ef83dd00aa063c0ac814f20163e5444180f1110e401c34c87f10aea1e1a443d00308ce4014a5088bf043e40340b78eb0910700bc3fd900708ce2104802414f86022af41ef83dd00aa03e40a7802f164a40a43fd902508ce408c420c429044e008ca3c47fbabfe4cfc5e4414f86022af407c83df07ba01540c781a51f3e053c7cc84671f36127634c8b3500e1053e21482271446204c0518095120e3e6c753864902de3e8202ac18f034a069c0ac806f075a25243b087fb1f3a402407c82c50bda0be410f8221110e3adc81d8821108205bc2ba9033014601540a78553093a2cd43c347fb875a1fec85489ed1f7d1fee03783ad03de43144f68fdc8ec33a2473281ef1c610c060d281a7157a058413d83dd07be1d843fd88831cb239947398e31065a084c234846b1c16111c56a8a910601220e3b081a5034e2af41ef8883201211a423580f9088e40cc44a902c93db084c2f648838ec206940d383dd07be220c85a846908d603e4223910d220e225659a80a3084a2a8a441c7fb0ec206940d38abd04f60f741ef8213110517b601780f9058a0be42f681709107056459a857515aa11a4235844713ba220c0518a75065a2b82441d0e921820cb45ba47fb8ec2063c0d281a7157a0f747df8e1f1f3a3f24196846908d6111c7eb8fcf0146109456a8b028ec3063c0d281a7157a05640b083dd11061d8470b8e191c220cb4234846b1c16111c70d842315aa2cd42ba89ec8ec32254441818f034a069c55e815902c209ec1ee87611c5611a42358e0b088e38b42118b350aea277410d8e351382169c3fb87fb279638da50bce5f058a084c0b98855110a0eb417c82fb14121d141598e6a8ec3220c0d281a702b209ec1ee846b142e397c1098469088e1d8459a857513b9285e44181a5157a058413d83dd142e11a470584231cde0cb41098ad515232b842508c74942f11a40d281a7157a056413d83dd00de111c56a8b350aea27740e289ed95222c0a4eecae516f204ec5ef4301858a0cb41098c6b060231c244ac883031e06940d38abd02c209ec1ee83df1ca639447138e15065a084c234846b1c16111c72a842315aa31c2441c895110606940d38abd04f60f741ef806f13ba225444181a5034e2af40ac83dd07be400c234846b200e111c80289ed01462b542ba94a116060ddc55d49dd88d211ac22389ed13ba028c85d8b15216527b62158a172175277657288bf0426071485c8b0313ba270244ac883031e06940d38abd07ba0f7c7d98fb11f2a0cb4234846b1f6a111c56a80a308562c0a441c0f907ba0eb4234846b165600bc02b888305fe1cec3a288949107220c44388af1042089c5e49104912b11ac23483dd112a169c88589ed22252256235846907ba2254885911304f2446a44ac46308d611a42db818f034a056413d83dd11292cae231846b08d203e42db818f034a056413d83dd075a2cac59d82ff0e761d1459b88958f3e0acc44a8751227e15d426c88032afa2a3259dc883110e22bc410822717923f3259bcfe51fa609e47ed4b2b8fca2702592c02f075a015e96382c500ad2c5610994a084f31a3413c4af9a16e03e473a4abd84f60f7455e4add94d218e43b34abd83b6573c08d93bc892f2af424b8ac095b7292c56d822f03ee42b256dca4b045e3d72043c413010e122256cc0cd05792b5e066947c95ab1c949034ad18fe21e1a564cf7d03ee44aa48bc9172a01299627b84f3098a2992546c4ed09e2012248bc11b253923c6546891690db3a9447881f710d9185630a8ac903de07dc79a4ac9a06a) (ReplayFast.packedGroup 6 0x13dc174853b0f4e14f43588d3b1b4a1fdc6588b88841b08341f18429044e204c48386491bd21d146d943e39a621d1469f420d89ea13dc17483e31a6234bc694820d10f10f8e21488230c6e344a1e1cdab1b6a36e46e18dc11a661d143418822821b01bc0d3828f097e04ac65a84f509d60f8c005810d05661d9c1e181ef1b6a36e46e18465038a069469994a1031e359a232c28f00de0f8c00581ef1b56069c6dc8745097e04ac65a8db5199a10a40d28d32878713d4275828f034e1d9c29d87a707c6002c03784bf1b4e1dac6de8de5065e33841ad878924ca01546f3410d87c6002c0d3828f097e04ac65a81a5021a11946e88db11a9a369c6ee8d3d085203dc1e1832f1719119603781ef07850f8e0ac818f10d2069453243c3834e0a3c25f812b196a13d427b8dab1b6a36846dc81a5031e52cc6998a6d05d2359c21482c317090a3e29e94068257119443583c302b2131440f806f110e0a3c09587830c16182492c8836851f0f0c0958783097e1c942de8159098613cc27a806f0e0e21ac47d86af051e4c344bb92ff0bba27c46bd86b506760f8a357c72500de1c1c43588fb117e13dc8bc812b0b7a056426184c509d6119c00e87f900ba1abc30483851b3a1d543c68d991a9a34f4488888381ee01c2435c72502b2069c44c470785660a9c441806f078605642628707103f06fc02e801c8e0f1c9445f84f509ee0f0c15382e9056604ac304828f1b3a21ac38386370f1a323c57e47078e0e36621e1c19503260f0a056c5970b8a02b23b6c76d163a3084680412b8256233c03786af8e4a12fc9d382af0b7a130c159828f055218240d388fb070a1d54357881f1b311abe0fa8706825704ac232c1ab119d04ae467872508d604aa147c4f3097e13ac392846511f617e4357412b898a04ac481828f09ea13dc48d81db280a502c49593c89237069c538806e920701bc0958725119e1314261829f0b7a13d40d388fb06760e1497148fb88d629c245fc8bf1b19233e3928159113122fe6d581f508d636c244cc4c509d6119c44ac7f9003904ae037812b0e4a056426284f509d6221c38381f51b5636842338db7003a1a8407687f90c12065457e82c31acd221e23587248e0f1c9412d85bd02b2130c26284f509d636c46d38a7108ce007407687f90c1206541c28d6f12221c1a095c7250a7612fc27984f509ee13ac4438903112a1194095818f0f4e36c46d3876b05d221e46b748958e4a221c2358d98910f01bc40f8883825606941e14879858632ea40fc7250c6216f40ac84c3098a13d42758a7108ce365400e80ed0ff218240ca83851aca21e46cd420d841a34fa400c4f509ee0ba427587671ba636b46d18d691b9e1e34161874519751fee40f8de68fef36bc1618d6c8eab04346de8d8f14da370434480708e4b0a1c156806f05661c9425884b302b214ec27587550f4e28fc3fd87f7100206b40ca860b14ca20dc1f09519125520de1dd88051bce371c40fc1f51b3d200627581592a1e28fa3fdc06f09d629c43fbc1a72a1d1d56234872589e613ac22281ad0885011e412804682af054c0aa81571f2502ce05b80b3057110ce2198db723a119de01f800c8c37203424886a31e95165670681eb1c6115566b081f11b3d125e5518b5102862e9a23ecf0103ce3be21f2c3e1007e0f92219d1d107bf002c0f38d94867f086c0064305867a07f41418b19060a040458e833f1fd631bc1eec35916010cfe58e8b170a922ae4565833924162c02182c33f07ba07f4141833d1ff60cf40fe828315962ae44bc891b02362c041bb8fed075603348de83050f6a041c2928a052a52200c03a8ff087bb045c0fe8283067a3fec4bc812511ce002c3b887b516e628147f8433f97da155219ec25d04c22c62045c7ef007e01bc045833d0f3e11a4248846b252a187c4c485a703ca26e419f83df0ea2521c0e4915f07b90f7e045833d007e1e7c03792950c3e07944dc833f08d212442d388010eae0f767a5824b0f0d0cfe3cf846b14ee1fac3a8424b8d4e1a34125433d807e01bc18a808b03ca0f8415e87af1371092e30d824b20cd0bee89f879b0e09092e0f58f4e84270cfc19e87048117016c01fc05504f60f741ef806f0fe20bec109824b0fde4e2c01f914f09f6045c229923f0f5a04ca01fc03f01161bac229959b09121eb42798413075f26e444b408b91e218544368129013a2b048b589fe807f022ca949359007e104c0de8453247e17344fc87b1148a10cc236424b892e09ec36c83af04260bec3f8805507ba0f7c392824b08fa19dc0378469148a1654091875488fb1f1c27c926c84974e2c0378a13011654a49ac816f08fa00fc46787c711321cc4934829f04951c96af4914f02de13f43e3449787ba0f7c2a18125092e239c38494990f321fac35644978fca150c09283df092e15f42c787090fd64a3224bc6d9075e084c3f883dd07be1eac3bc8543024a11a424b938d22c228fa24bc06f2bea092e3c3875b0496327a1d7c21307ba5452109c3dd02ba15d4037827b22fe0bec0ed811b07ba4c9c0ef857f0aee224c97487f100aa0f7c1d68a430db2565c2e49529037a0444abf83c9240e183415587f70f0e1d6c31b886b1b62372c6f182131a790bee13d83dd05f656940ed42fb87ba01bc13d87ef0fd64e2c3f8805507be1f241d787252bd221b403b814f11e2)))) (q (q (ReplayFast.packedGroup 6 0x21b444084cd8e92467c34b84cc88f7068c0d282b30aca39aa17fd27d1d1611ec0d181a7034a0bfc2bc876102e639a47368e670e9217fa2bcc52b0af2440487b90210d0649022bcc5790d2e24ba2bcc02f00e221bc2cb94a128ca1d2485242ff9f8e3bbc78d8fb111060bfa2b2c6f9061215e42b28fc71f82465c7df45798ec239b48cb8e668acb14ac2b290f321ee406434292408acb465c2ff91008a5743c4a5090e288f72204773850908f614ac37c82bd035e06c44e486e72942465c87145099ed63cc47908f6d0d0a184492083d50a12381a295c37f25361b9c23d961b0b8a210c8ed919b02ea2724284c02b00c111ee23d8fc086ff3e2c0f6901e854b1f3c1bf41dd86d6330a03bc3150a12542c152857703ba17cc1c9838f0a5601bc525857929ca01dc54985ad271d01de29583930be60a942bb81dd267601bc40485630952024403b886c8a5705b41524507861215440f78d07207a1d0c81f41dda9ca141c5eb81dc854b202415280172476201c93e806124610a96b2082a5270e11a487a451394de036a152c3eb054a144c0c781a70c561582289c5130a5515462a8959321961d0486245518aa2450c3a2913a8aa31d243a191388a570a940d28055267615842b190c7031e2a344018b728a271eeca8542a5a476141c99d806f1012542c1c9838f0ac612a42348091149622044368077029e1f2c15280708a0f53949bc87c507262432266c68b1529132682f8e3f20c652847d344bd81b6035c06c8ab488eb2a1c314861d00b5075640480db08ea04f417884bd158e075456244bd822e201c9a180bb11ce26744c8899729321f4c270844e88eb036c23a896d027a15d455a447581b60e8c0db8ac7158a25841ab82f72aa211d425e851501a654e4419931f124912f65618ac72a1a0c0c0378637252a42aa23ad48f089e1bf418190ae87df1bf453c41b7827a036e2268aa101b60fbc087895b1a7206da1f7c44d10120fbc087444d821e0f261c9883e81ff03fc227434b86320f92087c95b021e0d2c4938aa086970f241a5880915510d2e54d83c9089a2a7c06d8aaf0faa11d403787e7069511d606d8aaf153e0d5c54d83ad231a26fc037444d821e256c25d43c9821e0f24550895b124d0f26556810f12b612ec06d8aaf153e0d5c3b78a9b021e045c1d6806f04ba071423a8283100e2aa4092949901761324227410f80de2a6c087825d04c22a84a298070821f2a5c08783c9154200fc26694dd007e2a6c06d8aaf153e0ddc0e28359089a2ab425e90dd03b63d82266c3c9154200fc06d8aaf099a0d6454f811b0efa53bc1c492e9069d13361e4867715410f261d68acb075a201c141410f952e2a6c06d8aaf07922a7c1bb81c506b241747f58d8f021d0f2654b8a9b0efa0f245508389099a0de454e95e3122a5452266c3890efa364408887bc897b036c55787cb0f9a01c4b208aa887931df454b80db155e0d6c1e4873b097a1f2429b87d325821594038921713ca3af225ec0db155e0d6c83587e923010f260db80db81b60f243f18acb08cb0f243f080db00de11941418a9b154201c413584bd06aa2a7c1cc8c6f07422a7478b8110897b036c55083c90fc201bc2328283153601c41358d8f02223fac63781c5153d119606d83c90fc60fbe565895b1a710f8e47381248793036c550895b07c62aa41e48145152e260c9c243c981b62a840378a9b04ba2fb455683e315521f6c3b8895b11d61e8c9c283c905060d546cf8edd153e0aa433d43e397da2ab406d8aa10ee201bc4ad95e7270a23ac038826b0fb20f8c14183c91dba0d541549559153d0f8e4ad897c879301c414187d920d5036e06d8bed1559036e90e8a9f29aa2a6cb0b8a9724422a7406d87e50ee2256c1e48aa92bce59043d285b30e1a01c4323883b24fa1efc551888b064a2a921e4c06f2c2e2a5c90e8a9f29aa2a6c0e287e50ee2256c933938511d635e42d9870d0c8e01c441d87d70f7e20944458a891d750f0e9098aca861f00dc00e42d78a7a1ee440142878e261c243f9420d850e083416b814512f50b5e00d8287041a04fc4ae428792c6255c143892712f50a1e143920312b90a1e0a5820d841a2664404898c841b0b5c4ae8513041a25ec143899f0f9e0fb41e4872712de0f0c227854b0dfa13341e5894d2ace25d41cc830e879308344bd82d712ba0bdc143899f0f9e0fb44e1844f07870f0cafc8962878708344bd8287039e267a16bc9db13190a1e143896f041a25ec4c689db2bce0b5c4ae430f827a258a16bc5130df21c9c4ab83ed097a0fbc38d88eb089e264c3ec874f126a24dc45a85f10a561332143c20d12f6263422d89db12c604f44ae420d931a0834187896e841b26341f684bd07de11344cc96411326541c22785072676483c3f8896312ba49f42b18551116a260424788b92449043602c801c81ef03dc4594055850e043415981a7031e0154106428f8abe2b2a106c1a502b211a4532820d0d724792106c4eb0abe0a3c0d283c9097e04ac65a81590a7a14ec29c84c309e613d42ee897f15964714099405589ea14ec02a82810f4627043df410d821a0a9c143410d8a7a0434092806f034e0a3c25f812b196a056429e853b098a0acc3d38351031e4ba400e81a5005603341f1820d1ba236c469e82d71081083627a84eb0ece12fc0958cb50786083440043e389ea) (q (ReplayFast.packedGroup 6 0x119c2f28fef092e210402e8e248fcb00fc037881709191c4601f831507c2022c02d806f10ba06b438887e501ea12340fa881783de3fa23f2c7591dfe1a6c787475983ea07bc7794711a12203d42c69508822700fc0458837019a47cc02c8896816f044c05b448d80de42ac24692548d43079c719469d9c8e03e482a45a7a81e028c72345a583ea07a4344901c8b1b3bec0f38f028af7412c8278fa71dfe1a7471f44c183ea07bc7c88fe91de6389434e8fe688670fdc46581f503de1a647f843f787ee1a8440b43f7a1d21a6c83042b9a0ca43c434790f8853b0a74089888f0e2226da0fdd1a308ce0fa205bd59f016e4222089d59f03ea079c82140b783de3fe2045c0b70982044c0fd808b02b20fda089c11303f71fbc3f286eb124d044e3f78112838f113c0c2c18516aa30520c2c14302762eca089c03f0982022c18a83e106ca16dc037815900ee11a423580b70f0e044c0928a3f05660bec261853b00160d440aa89cd193e07140e381fb134a17040c282b9065e079c6c542b99b42370c6da8d670dd216941f691dd05f907ee3c3865113e6086c2198dc10d2a363a089c08b062a05640b080b70c6200fc03787c90226046c4018123193e0ae437c879f0b4e1d6c10d852f128e253c4448867118207ec136844d14124fcc5af8aea8983117ca0b80b725cd0f6e92c8cb4871f00fca6d40b7862a00fc1f0838f016d0e2e36386b52a6e25da05bc38b07b6046c05b829f0b0e1f943f7880e87b74ef41c543d180160f440f3857a87170e2c155803f07161bc41ed806f0b1a291c0928345816e0d14260811127ea0a7a2c6c6f1007e1e7c2d98911282e04943ac928c87b70e2c04582ab26850e2e0af803f00de16341c5808b03ca045c38285750dea0f6c1c3438b8b1a188c01f845f052e23f41c5438d987a117a1c3c387071a4e3a1c5c3e106760e2c9c74911868a117a47ec2a3240e049401985870981163618a803f00b6163401f805b11fa00cc2c393f5271d243607c80da920713cc26189d08e431c844fd818c919f053460d417987da05e245fc9e917e11fc618e87e70c0e199c501899480ef1fc403b442d8bca143c21648bbac2a041a45cc11b08f122d68b886ae91331cdc174488789de27dc41d435384fa08bc7488804852b047c1ce829506a60d3a43ec87d03e607d47b64883848a245243ed0f903e23e2243cc67b2a05041608287be90df16cc3cf89451076519a128c2550f6a09421ffc27d07fd20fe01b803b04a2276412b428d851a2b2a176c8d505d920de0ac815d00b520ce15d961f053d176e65f814317e10dfe419837f04f6176c41b883f029226c4435c575046e18f241fca571a7120de4bc8d388bb7176c0a3814b131634e22edc0db029a176a044c089261e13ec8c1483384f64a82411cf751da2445c8848d751f95207e4d38a3b03ea07c47bf480195ea329c24d8afc896b21f467884a119c50c161728979060a033456584bb16020f761ac806e860b01bc90383dc85cb25e429b82e516360c143f3887f15962c8425d8ae3160201bc0ed94ec860b25e425a80cd15962c8425d8ae3160201bc0ed8304896b25e49a18acb0837106cad942e590022c043c184b515ea1c9c29b881f01b62b2c17a811705ca29ea40fc979103e146c9318896903f2bd43938979089e0b94177810700b2019a400c783096a481a3fbc61d107517c62988b128b17162c07d4305838a0c122c5cacb00de25e408b812501622c0469c8ae303b6071498b83048163142c05891e0896b12d4193450b874247842c595e8896b02ec39d82d1163a1bf490d85f1126e033406d8acb22ae045c9088af481f703ec06680fb16321fdc580873b05a22c7458b850b12f213740378589096903ee07d9343159503ee05d8b190fee2c0439d82d1163a0c9c3b780fb24b91fde39d88052416147c56547e98fc64e123ebc39f2a291f0654a856503de07dc79d478d8eee53fa3b5c9c9155607dc0f58e328eab0ed429b474f863e2b623a3d20b15951c964e78d6103ee379a1a6c2ab02460d32383c8470ec51bce7648ea914e61ac6a508ec48c5714dc31546af82ba0764500456d873e046c2b68a008d5b3c940fb8fd880cb2ccc0328b3088f71a2c23d83dd16391a2e1aa835b161e335424c8cda8cef20e4379883b0f7d18ae3ca90e71f8e5284736462982be163c53545ff86aa0d6c524458591ce2b2a2bcc5371ece1b647b8456595a62a52284c6d70db21d8a266d0a3216e07dc7ab447bac4a0f0624f95a086ff4a0c11b926a86d7349c1408d02866f00fc0e541dd83ba0dac602837519550bfe03b8283066e158c234938500ee0a0c254927d05fe05bc11c837f0a861df43bc847b26ea049411a823925d20f040d181af10da23c44e48565012a04a44b043c1846a08e4974938500ee202435688e10aca05b40d9888110da23c452586e7078204a43a48c0486ff1f0427788ba85ff01dc2b18283159a202423484a90e8e0dfc23d923b05fd11ee4ed894086ff065c0cd818f04662204373886d099a292a17fc0770ac60a0c3a381fd08ba119c254846924fa202417f847b0246158454c8a69238a1de41bf8ea91f8e3f0c7e080950d0a2f0c58c437fa6ea012c2b2857d02b2161438f88810dce1424295919706fd159651f8a8d0ac111ee23d81b3034e272223dc47b13921b9c0d793bf1496) (ReplayFast.packedGroup 6 0x9f436b86bf007e1ea403b88810a6e24043c48521124e053e2bd886d251e053a2bdd57d08a60242290c05b007e1ea403b88810a6e24043c4801d0ed20f6403385750eb51426284828100b51426036865f0dba245498189d88127024c28486070dca1ffc30391890a12148402d80930dbe4ec448a89d924de218a290c7e7188d1426049827d063a181c3848769188e1ff43ff874f0a12076c0ef95d522fe046c2bb8adc8a1318545258acb0a121dac051890c8a131c2418782e112b2460a273c54f09ce33f21ffccfd163a127c676436f802a225a1a1c11b03b5024e049831d0a11024e303805b148e119c2df809306861b743af82bd02462dcca818347056d0d0e4ec89150cd6046c2178b728127181c02d84670b7e291c41b86a902462dcc8c491670222540c31c877f085e0ffc6a383430ece1ffc473836f1596024c12b428d851a016a266cf8f03ee4502260c29f0b0e00ca252c27d25651276214903e892f01fc1dd444d93521a9434943e387c644f489d868921090f8e4fe908b0d061a6c84643e1a0c2229c83343b589de4b82167c2cf17350eb62d9834d8c4619421a5c6f70b250bae6158e0a80ff01bc3e4834b00fe48b42a1834d05d6501c455434d80fe0564175431f863e4ee21a5c07f0f9248b43bc96330c4a0d2c03782eb02b2259c916854327750d2e3e4922d0a860494404922f019a0d8c2c243079e0e456203fd22f00fe1f2491696330c4a1ae43f842eb8f9248b4b198625243200cc4048537245e1f2490c805b11e20ed41a581fb069a0bac65f8cc50f161e243e88f8b19821c5444842eba43248bc0fd8359180e0ddc1ba8c81195a25145ed83070e2a0baa1a6d22d0a860f8a147c94511220a0a0fdca3506b2298a03fc7c92c6618742ec865080fb01f473891050852443203ec07d1cde10ac883407d884a148202bc07d024a046c03680570a7a057444b845f26862b2c92c88b114c2156c3d987b880af049408d853d0222057444b89d903fa117c01b803b00564d0c41f81a5035e09f40d9805d00fe119c02b8ee7051e07ec9e681750b8a43ca0fdc85110aa211444e834d075a07ec7aa961b21510eb67b1961b21a907ee1dc81fa869b3b24b0d8e9c851f3ee47e08fbf1f623f0c75483b90699015e13e8057051e3ca41d68f2a851f07dc2268fb71d5a3bc41d9812901ea2d3a02bc1fd051e07dc02b93cd10a221544228885113a11341d983e1218a42f4246c0292c35113678a802510450f8616281fb05f203d474a4057a26e445c86480571e310a3e13e81fd07c20a3c56d8f851dda015c7bb43e19eea3bac7c180571eb50eb678f8f231e4e3a5c1e2834d82521a0c601428fa79a215444e828f1d3e3a4c7518e9b00af0ecc07a8056851f0a3c7ac84cd0d060ecc0948c02851f0f140fd8ee91ee603d4341821883f704a4162838080ff049408d845f268629844588aca80fb0574036812300fa01fc2ba81fb08d20d34275828e869b117c1c692e683f70574036812300fa01fc2ba8acb00da048c03e807f25d207ec8d694ff2a3e13d43e341fb80fa01b44038283024601fc0d981a503324ba40fd844116e6157c27795ba83f707640ae84eb09ea14ec2af8903069a1d2a03fc15d04560a0c0888807089901f6091806d00fa01fc0fd8a47075a0a8a0fdc2b3035a01b403e807f02460f84403925903f60b840d482a710f213ac27a853b1b3a1d9c3d387b5071e060467b8eb90dfa33fa1f0c15d00da0f84226c4f707f212921f0c111075b0d041cf91ac86830d04a80407f8246118c234845f11260cec1a1949f075901f60ae806d0aea0f8403f807d00c10f86091889303b645fca0882a3948e044203fc037007605742ba883f04ae01fc15183e113f2545ca9043e188d2118c091806d0f360eb6534828e854701b40ae857500fe2b2c8668807148e00dc41f803b04ae017432981230f924b9c220880916e6207c4d795570546414425a880116322c442f88b1a80ff057401b803b04ae0acc0b682a722e101f692c8aca801301f4004807e871f52fc6ef8d970d06366a1c1c05909390a6677091ac80db0c5401f83e100da0e3c14c429d92560e0c48e42998712076a0c2cd3d03ea34ca0bccddd03ea36e20abcdd103ea36d2036c03f062a0f841ca806c822700dc033408b9fe207bc830406d807e0c541f080770116016c41b806f0fde044c3c387eb177205b424b80b72a320a7464f8195035a01b431b875b28c61e9c3ba877325a621ec3c888c5054e170465a81570b4a00fc03787e501f226cc71f415782ae01bc319859f007e0eb406d826d030a3e8c3f286fb02f207bc7f38fef05860fb439641799fd6412c71f906720be0714161802f02f101b6037808b007e016c18a811300ee1fac5dc8497053a06b43f7878707c201b424690651cce09b407c844c80db01bc02d8bb9053a06b4a8c8c9f02da1e1c1f088370436518c3d387750ee64b4c43d88c501920a9c2e785d10a524244330806d089a1a7407c86a080db20dc13685a7053212e42fe806c892f01bc01f808b062a044c03b87eb17721fbc3c3805b106e0eb415982a92a32327c09288030e22036c136849720ca3fd4197904c892f036c136802b00b613042bd843320c6119c2f2905f092e210402e8e3e8af706540d6857a8983016c40b8195035a130240bc1ef01b609b401584331196))) (q (ReplayFast.packedGroup 6 0x47c41e40a59ed6066c7e080212036014c07c81b12155014e10b93e310ae208430c802f00a6013c24a84a108b1025e7b5802121d6194c87882850b3a170c215934c80f7002412d805b00f63f042e489050732247203dc00904b6016c8758695014a36f445b811104861482004cf6b0012016c03d8e6700420354016d06521d61a5476580970ca636f401680f92156067c7e081692382109430790e30066077c2308252833f419487586951d9611c404b86532b36500c597402da1d61a542388097005a084402782db10310356765800920ca01ec73380971ed6008401680d501e2013c40d819d908a119c90690e281ab3b2c004906500f6399c04b8f6b0042036c23390e30b5203e485580d50bdd061e1a0825681ab00248328ecb00f6399c23390e30b96067c878407b9ed6035401d8fc1030e01ec76540d5830e0354004819d21e212cc03088371ed6007405580f110163c44012961b004a5514424419d8da618720c3c0d5001220dc32986df033a019c0c3419d9d96002483290eb013e194c02d80d52b3628943708681007600f47e085c7239a065e5058056830f182403040d580124194765865301aa43ac04f84710d2a566c59740d58012194c06a81a10076067415c90ab00de016c41b8dbd0546200c11e817b16e6540c86b8afd068e0b0484b40d59d963dac7e0807b88ce35dc8714009801201ba028c1b321e1002632980091cce096c7658f6b1b7636fc0d78051033206cc85590eb050a3f0487891c10062088c2ce860f0c3251948e5901b03f2143c39f87450846107c0ae81df0066219446b90fb21c609f408d80d5058e16e40c38afc80a300247338f6b036643c40cc859d1d963f047b5846703a2438a004c04b1d96189473380951ed6008476586530c66014403d819700120a0c0e586d50af500260fe822b0452435c0048fc0832f0084016819680f73dac0108ecb005a406c03d819788de11c487586d908ce12e487184190b524eaa03dc21d00c63dac010802d0bfa01ec7e08827033646bcb0d90f080a3276c06d80510042194c07c90ab0362072c2bd4051804200b432981fd01f242ac0d8819721e215ec7e0919b10ae208402884290b4918ce4d589db01b6194c87e89ab0ac603e423390ab21c606c40cb90f11f822fa44e34625807e01dc4d5461d900e26aa10fc02d043e04a4af8919a8bfb00c41118a4e8be300c41118a5480134f5c0948857105200222f7d3e71f8109de57e842b0bde0bcc17a881d04ed17be89985ef05e2361a2ecc7b521ad1746220951e8b9f16b454045bf8f6a43f22d3d0f1138e169623390e282c700bc10581628b3f280401945858ac626aa2bdd0f921d643c4142842b0b8616746f785eb1f82241c0cb882125e242aa2b3c19d1f8114861de90d684c307141308feb29f24192288c15d0efa1f8c3d187e90b6624cc44944e78d721b3c3df44d780da0faa260c13d181d12b60f289b8892f130c0f2815d0c46164a224c4f5120510e66b081eb1b8d0fc609183f087cf19e431d43c79f0243bc0f5903686df155c30a407f8f920f9c3e488910b6e16c42dd80b70f5226d403f88070a6e1d54465878910210d1641b86dd00b616c433b43318a0e15443a481ef1a0d09062e282410bd50c1e08b8cfb1636216c224429f853e0c1c3d483bb0e561efc4418496860f1ea41dd872b0a6e0c1c05b8789063a57b427343078f520eec2b38282853f1ea41dd83630ef61de43cb420d8a6e0d541834093853e0d1413e86d50db2024c0ae81df03b657548bf857702361ccc53495a5068228f42628895080d024e14f83450db209f430a8093041a0b86051809d0ed65854436420d81260a7c1a286c30db2185413e8453247e12b4af784ed09f2045c522812501461dac0d782e10e12250a049c29f068a1b6430a86d50dce2914361827d06621304436857b022e31bc0498453244e12b43d788f125060dbc95c842b0ed5024e0498331100e0a7c1a286c30daa1b64522827d098221b42bd811713ae585404786410c2a1b9c3b5842b078e083421c43c7878e2c4221ccb03078f1fe43f68de105aa100c41c420d81260cc4403829f068a1b5436c84c110da09f4b0a808f00861854373876b085619041e38439041a1b0c3e085c30d020d542888b2315d62cfc26b8657038a113c37f901e8a231304436834504fa0a7c36c86c30af614260a5920301b50f1e5968b13163e46d41e344c1853e0d1436c86150daa1b9c36187c1066209f4049806b08e24c245988ae71626087411184c1160a0d5480f8f970e8a065c80044c19626475c6378064878f052c552436f95ca2c0c1b48b1086d70c6c56543458662201c1a2805b148e1444903883711ce1d1a1a2c05b0882291c41b91ad0cea547c15d836f09810a7e1b5834500b6291c41b880706624c0449888d1088200cc8d683a90b0e0f1c14f8acb002a019a1b5c34500b624541b54345868a4ba413e836ba2fe57541b581da878f547c15d436b91ba242ca8f833b05750d1619887a9100e024c340888105a214dc4808789068a1dac05186150dae1b9c3a08d25029a340a1a2c1af0366292c37383c70e920daa198c33100da14245238111068a048c9819502868b0cc42848a470576481c01995030b0e0d12284c33100da197a198c50900b601dc36b803f0c2a1ea4440853712021e24198850900b6) (q (ReplayFast.packedGroup 6 0x2400190f91686424c807906525d25452028c079005a01dc86b87cf00a101e60128009005a276c06d87e900ee435c0298b1916362b8c58e87cb00f21be4297894d11ee455c57a957915720ddc0b38b00804b0024016807700a6000c87c867d004a2c6458d8b13001200b403b80030fd22c743e580790df214bc4a789230d5649645884079805a00241f790fa804b00b44ed87e900ee435c0298009000643e40ea802521fa0efc832822f2a2a2c341528b0e804b00b403b802521ad014e404802c80a3009487e402d935601b400190f9135600b42ec8025800643e41de90650d860a0c1de9065000643e411d8ecb02520092016c9ab0012000c87c8dbd12f21ed43d690d7005a4a0c55c81291d9601443d3890f15722b8c04883770906512c58040518f6a4a0c3d887ad090a0b940718051049a488c189952a80a31ec404889870cda23b427f402d92f215d45654025800643e436191e51d960a0c117901b00c608d47e0803103fa00248f380790b8a209c87891d903620a24855400980124194012802d0012419441b800321f211fc028934311ce028412796151ccd0146016800321f211fc0049065277e0284733402d80121074832402581363b2a004c625000643e4974901b00123f040128ecb013a025410a90eb1cce1b140d981af050643c485582390b8a435c8d0812907720b1442a889d0701009600190f902de479436185848013000c87c81991cce002451980951d9500260cc87dd1ccd000e02890eb0006039401280a31ccd000e0018009031e000c037906500a600b41088205041e0cf4765901b053a435a016c05300a243ac832869500060024329802d012d014e00180510012194c923402d80a243ac34a80030012064c0c8819502f6399c855827721e1000e02890eb1f82014c832869501ca01ec73388b70a42000c02890eb1f82014c832869500f6399c329802d2482406a016c243125657541d0957c800701ec7338fc100a6039402890eb20ca1a5476591c10be21864001802d203501ee7e0805320ca01448758695001206b40d490f12156029403d8eca814b194c0288009035a1b7c07290eb20ca1a5405283cf1631039683280510839014e07280251cce01448758009034e43c48aa842b00a63b2c8e085f10ad2000c6f74053801203940128e6700a243ac0d190ab1b7a4bac07c901b01b6014c066801f1e2103960128e6700a21f7204bd24715d90146028809701ca399c83280a10012194c0d581910572169c7e040e59cce419405090ab01f202be59a80da814b056418780a52afe4efc1699610814b0e0c95c409780120564052809702264ae204bc0510ca600240d682b921e202bc7e09065012e406c1028419086e438c06ec59b048102be0c98008814b014404b8009014a064c7e040a59d96419480d82050c32002432985c72bd621640d6889f0572196a04bc00900a2419432981ad21e20ae42e181a9032642ac7e0807b1d96025c87d859911fe476c10383fd21ae425c19d892a812f00240d690f1035242ac0c98fc100f63b2c01b80eb0416170c15982a9212e46ec17e93bf10b211bc1db407b8416170c004835d10a221648df88e5113e166487d82b31e220aa484b82c3015e0a2c2b8865a80a3002402881a51ccd0146312800900a2063c7e0802f0346069c85590f101f201ec0fe822d04564f8c76590d710ae025410f88210006013a028d01b0012009473381a7031e3f0410b84670a5500960d280098012014402d9065106e00947b58dbd08ce438c0148097047e090c7e080a51cce02840b180f31e2202fe22e85d0814b00dc18780e500ce023425392b8812f016c6de811080a30144012862500f70a0c0e5861c80a33dac0288e670042009400481fd04663f049f1819d10a1014600481af2156014403d827d046608dc7e090d7058a2bf464182e305220c3a03dc009006e009403d808f0db212bc4d5407b8c4a0a0a028c0510d0200240d790ab0c4a00947b591c50332435c7e0887310a2119c422848d21c5009603d8e67004a06bc03d8e67004a159c00490eb00f6399c012865320ca1a5402d81b51ed643c42ce8837061e00dc6de820b06364ae420c8803022255fca81824304824efc87188e723760d1c16a4025801201ec73390ab006e3dac04b8f1129b2009405280bf02d258740f190fb0b52438c21d93a700c2134c07580dd021505a603d8e6700123dac7888025109220c4a84830f09d23c4205fc0a51ed6025c7888025001201ec733803721d6194c87882850b3a170cb0d8849109a0af441888e50bd6106421190e30b72101c03080eb098e03c405580be814b3dac04b8f11004a5364004807b1cce43ac329830f015605a487882850b3a170cb0d8849109a0af441888e50bd6106421192b921c603c42dc8407098e02fa04bd0ab00f6399c04b90f1033e210c0b4807b1cce002401b8653034203ac7e080ab016a425c16181b320ca0d7c42880a5237e15aa0cfc09721e201ec73391db03423f04855800901aa0aac84b83fd036641920b4c1b300b503563848769061d025e004807b1cce43ac7b586530bbe16742e1868d014a213447285e90bd626dc04b90fa814b00dc7b581e30052438c0668a2b08c24ae402d92df25860dfcb0a40978832108c9cc90e280f743ac03d9065012e0294004822d1b7a21a432995d52afa) (ReplayFast.packedGroup 6 0x87e80081e9209d087610e86a11c8d08760f781f51c4907e63ac858c81ab03540fc806d25f107e60fc9453031a01bc10e831909ae01bc06a9453031a07e410e8319039a0f9206ac1f928a606340378207007e087c9c3821d044603543858231160e21d43b2423180de081c01f821f270e088c4408537040a0f9206ac8810a6e292c51382bd246a151c09180f90ed60354098821a844701bca29818d03f24e1c10e8207043e00fc0d2800d23e6151c42e82b3054e50ca10fc03f03f2514c0c6806f0632108410ecd25137a084631b800283f30f240fc420f889a0f8a0fcc20f0b2200fc9c29453031a083c2c8803f00de1cec0ed88810f9614dc53385171516249c60d837711e20f645258a930e8607e4480420f83b6081c18a873b28a60634037803f034e0034107959304120aa4108869721224e1428b4211a18a07bc804420f834a47cc037803f001a069c18a8211041e141a108c06f007e00340d383150e921d141088551042b07bc8234211834a47cc01f800d062a083e159820f28be0492107c06f10ba151a104c3312b25081e0368834840b0e5410d41f980de086c58383971179077e3b18bb904360c220e5c1f5090d06de6bc8010836b3a1408d8e7e83433b040f78eae833f30b4819418b90f6062c38687a2831721ec3c087a48023011c0d291f3007e497c18a83e5034e18fc13d828102da01bc0ac8771270a0e5493386310c8e1c34159883b0f7e11a4a6f882511162ee464f8787038e00440e2872f0a262f4c75d401184b600441fa89dc808f06d40cf816900da497c0db86470c9e11a414380470a7a452409181190e1a536452f889712e2259446a8739082a13fc29488c500ba537a023c19f02d201b40db83eb00de072c143846308d2193c323921d036a216c0c587a30e0a160c386800b139e067446e933703d6011c5dc8d530e9235720c5c125019201b414383e50ee61e7438482b7105a06844b888d90ae6062ca94957d086a06f20e5c169033e0e4c1f241b7a70e05a20dac07702d1067e18a816980261c4c018864f0c8e118c938879b063a0af435b951e826743a481981eb1ef9004e0b49317002600c43cd879f00de118c0cf813308d614cc56580cd0636238a099c2830752045c099419f83ca12b438291e911c6045c1b5401382d200c43278647262e01bc234819f0ee21e8c38680130a6e06d424883cd0aae1c845028a57111506d614181b510dd004e3b8803108c64c5c037880d033a0a0ca8f801306d6297a0d0c30329d60c0492f87a30e120af415b8971003a235406682df130a10542948660833f00c498b806f0ee2067c14181e52819067e3b8949d022e160a0b4c7e30be600c2044d34308d2118c1f840318fd2016c037931700620a0c2298a450ee219f491395cb01122914a8f880306d65362018c0310e264e143fa931700b60c74141837f057900c698b806f0fd21dc43d387190e1a067c02d82830fae068430a8721036a23843e095c102d208dc118886d08e200c41aa8cd319a2128c5824031800615743438030836b2b2c18d914c834312e4a608aca833f291402d8c6f033e0a0c1d183a911e2045c5b982d50c2a060c0b4827f06ce28bc659896c82d323840b4419f948a1c8430a811716e5067621c800a832311a402d417b88220c32022c41509fe01142ee416990763d320b1c80d08be4c0476e412192220e32086c555139d03ce07580f3084a38e40f38e4a821703ac0798423210a079c81f40f3a0ea079c81840eba0fe079c81b40e5822e086a04fc779190d025ea7986ef0dda223203dca8f1f4d018638f928d09b1000640380610cde09f441b805b0002090c46884410fde1f1c27784fd012d0006030827d00b619bc0fe88070a6e1a04001807b047a039400090671d9a3f0c43e809f21e6026c9d7409f8da6082487640018d02184404f8ebd1d3a3aa40f98000813f184434080311f4e3c840f9809f1f7a1b4c0e9865b11ea0df204fc09f08e20c8413a40e5a2023b3c7e38031806223e2052c8370f5e271203dc06104fa20dc337807b138a1f0a03dc0610cde09f441b825702fa1fbc03d87c709fa13bc40389530519025e4a98b2080f7150c46c4061805a0184037407982420432030c05b0126291c48a95d503b6077c8bf88150aee161c1a1944b147a1c7a016c06f012600b49748060805b01bc140802d100e14dc34080031102291436187e10fce533436a85650c2a1b9c30885970b8601e43b5842b04f2192447f88f50cb61964238886d0122190408b855d059a088480a90130f5e0b5203cc0030c220664b0a886d23821572016c02d2b4501860ef95d503b645fc1a185770b0e28f440a8a850e3d014e40594b0805b01bc336846f100e14dc3408003005a076c2b2805b1102184436c86d50c2a1b9c2e18659123246dc324841908561dac0d7803700c201468a68066805b19b43be811b2ad5009610583d48013276c0db4003805a201c01680510fd2000c016800900ee2c72001c02500a600b4004800321f21ed487e807716321f2c58d4051804a000c87c805100f21f3c2df407980a200940298009000643e45a187d30b7d01460168053001201443f48b4680a300940168009000643e43f487b5168a1f6487e4025805a002486b87e9004a01e403d805115e20da41b8836d161e2b1c1cc8afe80f701e401290d700a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce438494d92bae4faa035c0110112201c05489eb00d60224403827e815309ec03589db04f2480c12d408984f6022460580a9240601c2054c1b9011301bc054810f13b609e4044806b25060e8412b40a9815202c404480cf05ce2e32067c0a900d6202413f40b180d6202413c827b04e502a6087806b01120b9c6668b8d023a045c044868100d60a2c66780b10c6e0d6c1294089821e02a413c828b0d02022406786eb08d215d43d78562819f043c054827900de01ac1aa828b13b6033a044c06b021e02a413c806f06aa0a2c4ed8089019f000c31b82888153043c03580a904de099459c8a06815309dc03580cf06ce0a1c0548b29164e0bcc3938752850f01ac0879203029a01ac0a5846484ef01ac087814b029a56d4551410f80d609ec13b40cf819e2bdc08780cf00d6276c1468b8484f701ac0a2827913b601ac13d813d154509ee0a0806a84eb216c1558b34821f02a413c40cf80d6043c06781cf00d6484c53e921300d6276c13a40cf819e09ec9098c0d00d609e443a827284f720249098c0c819f09ec40489db019d09ee13d806a84cb01ac137826515c9043e143829f08b639ec4ed806b14fa01ac09e89db00d605040874287856e0a1c03542b7975a276c14f42ab80b2200a14fd21300d609e40a6814515750a360a38af6837306e40354289975a0a1e0a38b2884cf004408b806f08d2540c8e28534819f033c5d5421180de11a410840c78822031a067c13d00d502a60a6806b80220a3413c829f00220a3413c8b1102922e6493580cf167201ac63b828919d25674143826711e620ac0548b34851300441468279162205245cc80cf19ca0a246758a4d262e4d0c1408ced01760f04466429f853e2fea144c011051a09e41448b9902922c42144c28d05110a7e0a18b10851b00441468bfb13b6105c5cc429d8952496a146c80905190a461ac8002851b00441488e2f19ca33ac9a180bb13b62e649098ca505ea13841464291802233ac4038ce90f960a36676828b8fd21dc4044428984f2004458881432b6a2fea143c01100da09e46728589283d0a065ec880b268509fe0a5827884f7051413cc01119ce09ec13c8c0884f700446738b232406051c5d3427982822c8a13bcabb04ee0534604427793b60f4a13ac25b181109ce0a58b5084b7053455d4257829a2c0a12ac011100a003208eccc902962e32058d3430176484c12a8caf1452486c05883cb023a326a12ad34301760bdc3e784e11159094e001851504e1093e00887a70e1a0ad4009824d0a8a044411e9553045a2612126c01109ee291c141822d2815090e18e8c4c8483004408184b4847b046ca9142318066016a0c4c18904aa1774208808c831310540c485dc841b3f7c2148fd484131d345a04207822e04e20b4c80313c1041608d878e820321b430a84710f8101b6008806d077604040b487710f921e8c15481050cf6004403683bb020205a43b887c90f460aa410393910f4a191c07e883b23ee045c157880312fa03b41d54207802204143e4806d07761dc438287a4820b004403683bb020205a43e4877127221e9432380fd107625543d1806f0a6e13dc261853d0ade002c02a82a911c20abc6eb85d703ce16bc1748d65038a3272080c0110f9201b41dd877127221e9432380fd1076041444940fd802205640ae801280db00443e4806f00da03f438a85ab053d03f6008806d00de49cc39583630a6e1f242a6829f0e16081c10680fd06b20402103c11b0efa577c199838508f21e3c1548a44820300445088cc081fb0044939806d0f920d8c104801124e6081c662806f0f92153414f870b00da0d8c2e688e1070a164c62a81c5001603f408b80770201081e0089273046101b63e4806d0e560c7c008823d0f9249cc03787150a9a0d8c29b821b16424d0c0ed8283040d01b693987c900d908f600892730e461d1a118c7230909088e0089150842b23743df91d1107508262fb899a80db01b43b142078566016a07bc011159501de00893ee80db004418e83ba802303dc103806d00ee00441ec951525d253ba0e5c2c505823eb20b1c163007f08240e5803f1ee1072e0e58f08841300d40e5908a840b00a44e541f391021c9408841df9d4207dc76b419d833a000a0dbc309066206da07bc0f707c906de2a88209036e08520d0c1a11d7906de3a28506833b43dc341910081ef01dc1c4801081cb15143ce913e81ab3a041f4404bab5a19fc6a480f71b1900fe0f980028037076c44040118096006c0088207007e069400691f300aa16dc037828101c9012e103803f04f606da008c06f0022012c023806d101a14dc06a8317040a00449e940d58022135a025c45f0035004600d845f007e0354037801b033a004418a828100960f940ef91d1022e0cfa0efc01b00de49ec61c9295070e077a06ac01105020352072c0e5227d035600d804b00de1bac29b89270435012e18b8397019a09cc2938ad680370c54103801b270e01bc118804b0a6e086c0d291f2809708c4103801b044600fc02581a501a9012e103803f270e01bc025800d23e6086a118c39507c90356037800d1c7207bc747401b8446081c01f938700de220429b80d507ca006c10240d5840e0354111806f007e22041b78537270e0c5c1ec821b2bd2453c0b784fd0f89088e103803f039a4c840ed41f983f2000c77b81e91dfd) (q (ReplayFast.packedGroup 6 0x276c06d8165062902164ed80db002602a40428165015201a404280d70fb2276c06d82f706ca201c0dc873707360e940e0844f027a073655b924f06ae48a477241c180d21f644ed80db05ee201c09e8ab7249e0d5c1eb88a5001e23dc949949509c506e606b81cd13b6036c0e082f7027a06e20e6d49b089e276c3ec80db05ee04f406ccab52ba2138206bc9db01b6201c188408593b6036c03480a905ee004c40383a707420a74227808515fa2c2c90a8b44810b0e8403480a9100e1f6404285630ac213ac2788267230502169a1806906ca02a44ed80db05ee0e9c1d083a901760a7422780d700261f645878af115fe032406c8727100e0edc3da87af0f66080c27b95992306021459986551b3637046d481cd065e002a101d3430192045c31e8939010a120459984ff04060c9628e806a853b4d0c28a93750f66268206bc7d924361384469850d15e622a41ab83d68153004c4ed80db100e01a418683c3062a02a49a18117074e02ec19082f509c229ea054c807061a004c1e1829d00d249644ed80db062e035c13d8807061a01ac1e6832107360c7c19283010952114c0548ae8879b276c06d831701ae201c18682bf05ea1c9c070811b0efa080c18084a908a602a4534932e853b201c18689db01b601a41d483a5097a0c8417a8727053a4964035820329220c02101c20309261024227955d08590a761d28321100e0c3432987b50cfa49f4180853100d5004e00995e7121e037a009c28b0fc6276c06d83cd062e09ec06b8013063e0f3c14e8300879f201c1868325036b49f403540138fc614440da8012879b276c14588070302276c06d806905ee1fa431895e70df20a2c3f188070fb204f406f927d0ac64a4c329848f24890cc68fc806a83ab0f240ea406980de0f344ed80db0662201c4cb8069161a04f4562857507522bbc14181db04b901a61e689db06620b9c03443cd86622cfc284915284bb0d540e2825d1fd50f263f495e70b661f8ca6487f723150c1e06481248023004418343c38022212a04fc011013d004e0088012812f004404b43c180220ffa1a9c01106a50efe00888be859f0044167428f80220a3a0eec01103b90ef60088b20854b004415243bb802212d21dbc0110ed90eae00885da874700441e143998022162a182c01106090b9600882e4872f004424240fb802203ea1cac01112810e4e0088eb8871b00443d0438980221fb21c3c0110b110e0e008854e870300448e242c980220b22168c01105a10dfe0088f4c86fb00442724371802252aa1b7c01123c90db6008962a86d70044aec4363802222321afc01114c50d760088a5a869300445284341802225e219fc01114ad0a0e0088282867b00444d8433b802232b2198c01116350c860088af4863f0044580431980222c5a18bc01115710c560088b1c861b004458c4309802233c2180c01116250bf60088ca685d3004467742e1802232f216fc01110090b6e0088cf485a7004468042cd802233f2163c0111a050b060088ba2857300445c142b78022330a155c01119310a7e0088b8a8527004465f428d802228d2144c01119010a1e0088c7a84ff004463e427b80222b8a13cc01116ed09de0088c0484e7004460042438022300a0e4c01117e1053e0088bdc825b0044603410180222d3a070c0110755024e0088cfe8123004467b404980223312018c01119810006018804908d6056498b8001023607ea024c0490062150c04885b50c8a20ec27340918126038433680110062119c024827d262e150c2a0853d100e5104048811b0246040430a800110da1a2c5fe410180220402070c011012600c4233804904fa150c2a0853d100e510408d8803024655f4af780e1020306949728aca81c34c5c30a8001029e04041ac82e11609024e024827d068600c2024c04908d620da024c0310a86150402486450cc618bc755812d03b6024c233881f00224c5c403800108f604644f340938022012433186450062150c2a0862f025a076c7558807196a04644018b2101c21ca2024c0490c9616f42dc80928093004401885431076090c02488910f7e4814337812d08ce11ac372805b0c1232d42678a14825b046c01840498062090c233846b00921aec90287b5025a072414b83488393045c0e4412d860623541494049802200c4121846b00b6119c41d8543100e1b7c75587c7035a06542fa8cb50b261c3cab98c5b23f61cf400e84ed09e201240968aca848714f4088866f0b3d07ee00885ff03f501162918c68806309cc01881590b7a20e433380310bea119c23582730486056436f86db031e06943818cb50e7a14ec06987ab0bba011427d8168848700c40ac827311b6090c139846b08ce1b943d686de848700c42de815904e6069c0c782430cce056441c42439bc220e2018c01104e614ec23580930b721bbc13b827d04860444269803125b6148c38f42778882016a121c46b0126090c26a812484870044235809325b61824139853b04fa04442dc86ef0062090c38f427388d611842338a6905aa13cc26284bf04de29140ae8093003a4b6c02e936a84df12fc0958cb484cb14dc952425b86060af212bc44700d5094e185811c8393004437286df0f6a19bc27289b483732ad490a8ab6823b15f40ac8628821f496403540cf839201aa058c45325be01aa054c7b50f5e1802044c57d0b1e) (ReplayFast.packedGroup 6 0x27475e40df81be03d20b3ce3f20be028c83084b30da601ac214906282cb03dc12a81170ee22dca0a8c2d90575052e3418e69028b0254766413d9cca025476441158852417a07ac8a120c1037e05380a11cc5013e04d8ec6804f4184831842320bd007e08b8b35003e119c00980f6803f048c08d8033004a06ac59a8343106e200c0be8587005607f44ec8119022e045407a8027003e3bf406f8efe803f03d400f813d01be414c7d29057279a214442b882f10425054061804f2092132c1548258827b3e9c83393cd10a220bca0a80c320960aa485f40df878a0a7c1ac82c101be03da013ce411c92384c6fd8e3f1c7a4f3401383c510a221544178885282a0be4a408e3a81eb04f46fd80f51c7904f607c8262822b00940d58b35022a01ac304813d1c0207d4504413d80e209b40044115823600cc2bb802503562cd42bf89d9022e150c20c811503ea00240a8892b027a3a44306413d900e03da08ac0031c0200241368071262e0e52012c11b166a0d0c41b880302fa07f408b81bf055e494401240ff8d121a0c83140e39cd2439421490f28087385c7dd84291f7d00960df831d055e0ab407180330c1e00ac4ec800901fe010c49584d109de34dc08a8395196a1324430826d04d207741c982cf0c261bf401290fe822b11cc22540ff80120e5442f40fd88ce004a078c11b022e150c2a0883700b605b459a880301e2038c070817d037e0a8415791711c3a18bc9c081890b2503ee82f85d320e503c6091805b035621740fc811b022e002407b8807116249641ed88090fd201c41ca929b04da567c459905e81c303841be89b481c70c0ca674099888e026403540db85524f12068c5f50b2502be1608359053d004e8d183da801f04ec0e440098012003c0ff80af0402004a057c009001e046c09281ff10b6032428580f680d3079447d82a707a10196214806a801f0024032800f01b603f413a400f80de03c4032806901a2002405787e10732003c1aa80fd01c6045c17b81250aea34e431e892b0506011c12e82ad15da09ac82740e381e203dc068c065001203f400940af80124e143b887a301e2019403480af05ee034429b90b1055e035e22f804681a303c4057800f06aa01ba057c00900ca01a41a088eb0731003e18f80af01b603440348809001d034605780db12e60c7c004873b0026003a057c31f13b62c240a29203156d01965f68008801f052c5844009801e019409e800901ae019407880f71012003c0e680688013019400780d702962b04404800880cb036c03280fb00d10196071800f01ae02bc0e78065039a2ada032c06501ae003c05781cf156a1c9c179876f06ae03444ef892c81f70c2c20d40e393b603ec034872b0a4e0334071924881f7035c4ed8ac1001e073c05740a980ba01aa032c06501ae21d405480f681c7262c16b812481532024032408581f2413a032c00f01ae02bc03487cf0382073c2a98549039a2adc1d191b3237a113ca6084ed1dca01ac4a888ef239e4e845618e8300c90026403800f015e035c188800902ca0212007c06f01c601a406b8317015e080c007831905a203ec054831f0ede04541ac864304f60ddc460813f1112036c4a391b301fd02a61b8839b2b49003e101800f02ce0c7a007c0af100e0c3431b80e30786080c03480d7062e0d043b78359000649ec4c4800f06ee09ec4d185b70b6a16cca3b844f24ba02ec12d400f900e02bc18686370006262407183410152080c39b8069041201ac007844f0ea21bf486d42098832099a101c0e300d2035c18b8341015e0c84101880701520c3431b8209063e0d641ba9259000601ac4c48267aa82179486a4209815e080c403830d0c6e038c1e183410152035c18b832100d2046ca8a92e7052e08241a6826709ea372c8c8837904f5099e08d81111a3e11e2104c9db01b60bd4202844f257e1382101c305015d038e06b880901c606e418f40e381c60c04101830d101201b405783190a92035c18b806f06720d6421e863704f60b9400185010a060e94213844e81c7202406b80af01c60b940dc83dd063d06e690580f681c71cac071831f07363bd4ad240e384060c34404806d015e0c642a4872b01ae0c5c0dc80e306260824ae4827b067201ba104c30d00da0c642a4806b070e4e7413388e8840720241a080af060a21fc1d141b990120e8a06bc0af0372080c1a080d709760c7a06bc2bf0682035c1ee82e4840702bc10488090405082605781b90a120b9c9a18b09064e152c1ab853706ce262c05d80cd01b60bc42708069077a08240c6953f07ae228c133d64300dd08263f3831d06e5080e08b8127293202120dcd213064225b490180db02962bec06bc809037102be057820301b6035c4ce831504120986089926a815f02bc101c31501ae052c5a040cf81a6033a06bc80901ad0756205806a838307045a081cf24262b020e6d20b01b6052c0e08b41039e0b9c56041c18e76035c71781cf0109035e4ce80d681b30004037408580d2113c04293430176486c1e5894d03720fcc1a08ee512e502164ed80db00d20c5c17b880715861f2c4b0844f010a07040b380d88383036c18b82f7100e2b0c3e58961156e07545598369039905960b2806e837302142ba41658a2a00244ed8783100e18dc1ad800304e21bac08b8ab7010a0754559828304c1035e04283c90aea))) (q (ReplayFast.packedGroup 6 0x241b780be805b16ac07e40258156026423480ab0132008c016802125d2000c3b586e70aba528433940218156008c01080ad013203fc01680e3004a08b414140ff804602ac0568099004208a41418337020d038e01180ab015a0264010802d037a038c2348023004a0a0c115815d026a03fc22083531d220dfc3d388c90562225a07fc02501560264001800913b603fc038804d02ed03fe05580ff001104d6004800d026a05165b2819c826b276c038804d0369009601180ab013209f4012862b096e04440fc806a81c702ac7308e071cd2385c6bb8dec815b008405580230362066c0568e611c0e39a47288e17005216a40e68283045a070a056c023001200840e08283045a0514141822d001202b404a8e9c815b066c14181fd045a02b423480030012037c9f192ef10a1037e04a8ea8815b037c00440218156055405680e31cd243942d4802108d206fc87640e3815a0554055813501c605920e1d3e71bd9038e0558e61005216a407180230362066c7288e1727ce078c6f688430702476c4398e5e837f109416e4135815a02ac0e1809902aa038c01181bf0b520024141819b03fa028c01081351f7906fe0df90de838711a4056417d812a0022056c1550156008c001876b0aca07b4056902102fa002419b80bf03fa008400185a3046604d42ae417d800607b401180ab0ed602b481090150132405c36a819b050615740fe829a815b1f2429b80ad03fe0cc2056c0030d0a14dc0568177896201aa056c009009a02b436b817193b601c20aace071eda055400480bf02aa05c40118e07033615740bb828303fa06c4525838111e20ee42f641778daa2204403853682e302ac7b2815500063cc4703802301321b9c24784290b861a0c035864911fe23d40b884b70af105c630c828303fa196a0aac1551c0d0596234809882ab06fc2348f66829716a4a044135a8124f8a07ec04713e5038e05580230da21b2c04c40c3831e068c0d38025018502ae01180010506119c00480ab045a05f406fc0a3012a3b1a055c0ab01ab119c004846b0ed6028c30a40ab88ce037c96180df01aa119c2de8023031e069c0ac80010506118423580ab01c614643858703108e20e44708e9104565702071c3b500460a0c12a87990e1a238433c837f0702010a06fc0d5000232d407e80ab0e361c5c16f40d5801a49f406a8cb4818707341b940bf812a21b2055c00d08d6062405582de817b000c14292e90c2a1a6437340ab8046068c0d38519001a469416f408585060a3c09a87e310760dfa021c01d151a2f2a017c53b0a862a9a011c00901be11a4004885f010a02ac0178023032a02f4071806b20be000c83185971c7e080c50f8a33096204648338043044e00341c485c310261cec2f340bd88ce080a042c0ab005e008c0ca82030012119c0e7402f8012363c0508184804702ac10180090006030c10084670142417c7f58fa707da168401181550c2e00bc05f81ab0b6202f4078821f010a2cd45b9812500e20acc153863720d2412c16186e9029605c442888af1212237c1fd87010b82106439d860c82973e9c7f5807b042e1eec83340bf9f4e3fac10184670012038c05f806b00f6085c25890670f6a00d2061c0ab0386080a05fc1cf099102ae0048a390142291c02d80ab0296002205ec8070da600d2055c20300b6119c0b2806b01c628e47d38a47017e0024035804d1dfe00bc7a1802100b6000c8c988431092476c41880c3282a02f485f904b015616b4378838520ce171c9f1817703fa088415f89291e890596101805b08ce291c41b84b308ba0a8c25881fd08821324a8f860b09ba0592101c0df0011080671f81e91c5107fe80a8425202d07e66998db5085236e2048c26904da02420eec78d0f4d024e134826d0125073e04c80a11a6611a40018a3903d238a40e1c1670377046c2284167803e540a0a5c111047e217a08ac4b300d500b60fe82830da200b2083c4b3100e099403540ff822a04f2076c0ff00de009423480030c6e0a0c0fe81a302b200240b38467020e08e4974820710c21bcc0768095025239441dc812c820f059c2348003029606ea076c15900aa068c08385430eee1e6446c846708d2000c14181fd0346056400488c9151a1d9ca87806b0c7a049409e82a702961794076823903ba2182083c46902b21e9c159871316e6200c0838a8d23be05920a5c14b001106ee09e800882cf009407f806f050607f40d18009046e08ec23484670006218431a81151cca3efc87990a921c24f8c162802310a22154457888507f601348b141158d0639a47e194a121c903fe037800910be0024136846908ce000c02184c90f6a4ec403d404381fe419c34d90f2804b073c36c81bb0012073c36686d9022a117402180a11a6638a40378025122d04560e780090db2119c0b340e39c7e045483140ada03210a480a4043839e119c259806b00861b04071820b0d9a000c36c8681038602b430888c2815b38fc70b8e65015a38a20e6c1c1039a073e06c8098839b201c29b81c105de1b6436886c50f2a39b47e38003220200bc2e2806f037a073432488ff120e476c41093dd29ea0b0c78982a70f09073600082648383201c36a85371cda1b5429b86d721de06fe0518008827f0a1c13c813f029d05460a882bc83131dc43d3417d9cc602746f6404f81ea013c83040f5814e) (q (ReplayFast.packedGroup 6 0x57543994145a5d20574141822d0f8e13e4505806681d7001404a81de815702ac075925a82630084099844700d630b40f582ea824f44bc2149120815703ac0218047034e069403f806b024e02b405580bf817e0082093c043034a05847058009012a01fc03581a7010611ac3268c49166a0e042ba80f681d711a402380eb050605640d287e9166a0ef2075c6d92709031e89d8e8f0852449a056d033225607bc87440ab81120622021c0ab100e0a0c041848f0086114c06390cd015a011c02a816d1006231a056c22f045a122a021c04300d6002425080ab100e276c038804d0506123c9488083092a346c18482f7015a08ac2ba84c0815b010c0358047034e068c0d281731cb2108c2358e548157010c03580090942127c24783b10c9a000413e846d2baa027c02340a58042029405584251ef607ac81640ab8b2a0082052ca5d0041027e0d381a5012f00840558761015a10940f7902c81170d5401040898e3632d2041c15902ba011a021c48f00fe011c0ae92e90086020c044844700ba200c045844309de0444add95028117123c03f804702ba010c044844700ba200c041878d081a1c144e9893b03b9022603f80470f1a4ba40d9860912260a0c11587c6810713ac279837a8087123c03f804702ba00042358043098a093400e4043891e01fc0238001050608b4114846b25f20774230878d02ba010c0d987570362547c1278a7e8087123c33c8a7f00ba010a03fc159034e01fc23585bd08c2020c206887b07cd020e03f8001034a0ed40c781592252112c278851d03120acc1548169151a0dbc1c0837e80ff06940d3844680ef03ac877406d8116503a020c0770282233a008c011262e01b2008c12701061f5403f80410022088a041c07f00820894163407f824e04c4036807f04fa022404187cd070649ac06688ba8107022409387cd008204c404182810705022609387db0f9a0e5a041c57d0b1e1c2494694d880ff04c4020806d0f920224498930100fe020c0ac8709012e5362041c07f011201b43e493010cde14dc041877b0f7e13bc27e806f12a60e52041c04100da02240fe80a5071a020c3e49301126201fc04f80d0814b02940a2806d00fe02243e49301126214dc03781ad02ca086a0a2c06d011219bc3e48322814b1f24044808300da4c04498807f013e04c4020938f0e3e025c15a823d2931020e3e4806d01124c04498807f013e07f4098804101064e3c2d985ad0719020e04481fd008201b42d885b7071901fe04487c900da19bc46e93010262010408b83a913ea2b3c7a08adf0e6a14fc3bd8083110e01bca81807f147e51f41a2408980de0894020836d024e04c429b806d0f9204f4044851f02aa1f3402481c50012097c0a283c10d221f247f48ff10e921d0c0c88ff31ff201fc2dd86bd0d92029443b414588ae12cc16d849903b63fc209ec3f303f50226112808902de049a069c1450279025e04f80d31506025c0a94127824e0894166819b0a6d049e11281270f920672093c127037105be0a18008826305bc11287c90262067628f808882df049c0b74131844a0c6c0988383059904c629b813103370f74149417d8a4a01aa098c041026205ba044c041011204b20b7c31b01ed0226044827682cb033496e95f506c5055615b8359058d054e25284750db904c63e6801081131f341394041863a1f24036872b0c0a01043038088808301b4303806d0f92054c0aa86672846150c4298de109e204c40928041147d054e0a980f682ab1d8c38a87070cc6266a0a9d5d700d905161aa835b19b504f61668359052504d64238969069504263e18e9105be4964aa04107863a0ad207fcedb013641fa07ec05b0c3e18842bf8577092e151205cc1170172044200ac015148e016c41b811101fa046c07f80f7017324e41ce829512be239c1a380b881ff482c07ec05b002a291c41b9503022e03b613a80f6802b291c02d89db0222005402b856109de110493c89d90f7d00563f480fd24b201ac41b805b148e044400a8a0d13b600240108a390146013440f81bb01d903f641b80f9947e225a076c0af06b6524a071c0f10249037e08d8350817f30b40f780be8187111c0358ac9017e07dc17540bf94324472056ce89084a448a055c42b084639e40f78e2c80fb111c0358c490856108c6f84065876604a40a7406380fa095a016c3bf0a0a54d2012c20d1c45008e837842920ed00860128023004202ac0d38099031e068c06181cd096e39448528065215100960108023034600b459a8071141200841598024805b018c0168023004202ac0d38099031e03b40a2402580420a9c0128063000600b401180210156069c0c781a31cc239a47288e171cca39ac72683ed0b42074c308868302a61d14084402580420a9c01180ab034e0a0c0fe818f0346009407c80ad0702218417180cd03960ee415c40ad804602ac01081a7001202540c780df0d6204f2031c023015600840d38164805b02ac0118021034e02642348023015600840d380990d8a0a0c11c81fd02de4ba40c780030de600b47308e291c2e399430b8063278e21448ce88af03ae0cd415482a71cd647d46fe402d8046008405581a70132063c0b786c5050607f4974800302fa1bca012d0a9214a52847d840218156008c0108025046a066c04c86c505050096012802300424ba435f802d0ed6) (ReplayFast.packedGroup 6 0x3c01682f50e4e0a34145934300e2012405d932305c10726018802d05560bd439381e10012092409d80bb268607220f0c2a5009e01220c6c18d0059077e40381cd805a05040c6c1490011020e0418171831a00b2041d213039200b409d800880eb114c03a402d805a020c4ed8140810700b40048553029a480c1d5402d853e05c40168081900e00c2016c081009e0a7c0168b971012020a040c9ad053e02040a0804f101215d40388b97172a0d941d3806f171e1bf45c0835b03990206040829e83bb19c4018417181020506004829302822fd40b89203172105c60048147052500c600480310a5a05c4018818d828e0022038c29d0ae900c60ee806f006201c41ae863d00e2045c1ae83070ba900c60c68031003e0b4c1ac800904fe0a0c12f81c51fd50776038818d06ba045c255863c831b0b9c038c071001101d60ea848880e301d40c6814300e102f605e804283af005c1c541d384560d4a0e7c8930545073613589e28157056405541cb803e086a0e1c1df1d8d014e08c80528383133488041bf8c6210ca0dec6ad1f7905460a88832815f007c057407d8bbe01f20ddc21d004106e61ef8db6833b0fcc2b6419b88621972069c01f01a504f600f813c832f007c1d6418b803e0d320c4c01f1381060600f880e82f3007c4f94173803e30e20b7c01f0ca105a600f81fa82c7007c3754161803e26220abc01f24f504ae00f89f8824f1064294410d8832101a035c44b00d5042e221806a8207111403540e7894e01aa072c40100d5038e304806a81bf17e403540d7880601aa065c60300d5024e21f806a8123103c0354089881a01aa042c52300d5020e0f0829e807f00fc5e64081829a0022038c0090486020403889db0a5902060a3824280eb276c03a4069824e3a1a02ec68105bd015e305806a809f007c037404387ee000a00fc03f0fbe010c01f801500ba007c021803f03ba0acc0278837112e016402b405d807e010c02d8157009e007c41b87710fc61e9c15982af05521c6c44b805b032629c441b8039006e017402c889904a214a407087b90f66081a02fc8cb0006418c0f49018809f010c01f945f0f4a4b3c3ba8777277608c2023c26d247900fe01f845f08c6193c311889302ba046c68f884e807f010c004801f01061934023846908d6118c00581a9035a193c3c1803f08320174065805f003a200c51f808901ce03943f9927d0022013c134826d0122024c1648f0a809f41d482d908f1e0a5814040403f803e1934023846908d6118c03480430012020c0058193035a01ac01f8027009e41bc7f88fa920ee17140428ebf2342214445780d70f361e7c4dc907d23ea11f206bc0430216496c008408588d6010c00f8047035a01ac234803f004e06a4327864d01060c3c95c808913b60044085404f80d6007c00484a1092a127c1d889db020609041aa8cd2807f010c004801f01061934234846304d2013c01f836b13b60902027c01f061e1dc433c403f809e079c04d8eb4801706b4279812b00160fe4244806b007e09a40f383bb1b6d00fe29e853b007d01a600f81ad0012010c3bb811b01be512cac182a9025601a40358091007f364c6ca84230c4d007e01f87e3003e010c04287a50f1a016a042c5f3007f007c0218011010a20346c0803f021a091a042c01f01ae02143cf86470106011c32784631126347c45a8911109d021606b801f0086291c02d80850c5a512a042c01f0086016c52380d723ae1ddc08880e32896046c16a845d0109038e523805b0222347c1cf85cf25cd035e00f8043002a035c00fc0e308d611a40b0879f0f36007c0ac931700420024021827502c626e40b4800708fa05bc035804d043209b483e88b320dd05be07181610f36007c23481630e0a045c0ac827502dd05a607181610f36007c23481630e0a045c0ac8275262e05a4035816fa58603da0b4c009094201d20b1d3170042002402184eb02560f7c2af806b0942127c1d840e3803e010c0c482b301c5007e3c6804302c61e9c159801f0249059629c826f08d9058e0ac8893131e117a0b0c15902c2360497c898f112505860ac804302da0584008853508d211ac323818b01e6160403588c5088d05863b885f30f49055e3bb91d70552037a0aac1571b2505160bc8d9681e703cc01040eb8022058a068cc2d084610ac71640b3a06640b42128e308047111c03580b301a2008c72140d1884610ac72040b3888e02cc0354085888e01ac01080d1010a03ac2128e4503e23832075ca3720e10346223806b0042030c068842b145a008a068ca310041030e2118429000902ce83b8e45084a41c2055c5b101a10226262879f01660bea042cf7d03e241da03fc4911e96108c0138df51e8d01d60048071030204ec1214043815605743c6804308ba11a497c8337045208b433c8075003a13cc0cb8a6480eb02ac021846925f20cdc116845d0f1a08ac11486d925d2057453f87e900ea017446487c6808702ac3c6804300fe4be46c0811b0ac600446ed870480ff02ac0a9828304564ba40ae807f0c46193c042407f8156054c141822b03ba030c03f82a901120a6423640c38156054c141822d0012010c06181b301d60082061c0ab02a60a0c115815d045a081c3c68043028a03dc061846107e2496490391a314c1030e02b80c3004105160a98283045605120a9c27d0002)))) (q (q (ReplayFast.packedGroup 6 0x1c608f800e806301c4018416982d200c2005c6810015089e3348030805b00b4018417d8d0205f2112c681050502b6056800e84471a049ca41678652059a0a3c681028d036606c8030815702ac018415382a600c209ac135001d034e19480d2805f1a0401740af865202ba110c8b9001d087e8e9800e817302e400741098d0204220e5c329039501e603c800e843b0ca41184001800200c2075c0eb0061084e109800e80370ca400d41d783ae00c20cbc681032d062e340818a84371abc0074219a38e003a108c7d7001d06760ce800e841f287400741898d0206220c0c681030108363de800e84170ca44ec4033865200ca104c32910d1081e1f9800e82f31a040bc41638d02058a101c67b001d006600c800e82c31a040b041578d02055a100c97f006107fe37b800e82e71a040b941fba61600c20fcc681261900fe340803e83e700c4490800e83df569400741e9aad600c20edc84f001d07669848030839f482c00741c9a4f2003a0e3d16700610686194845e832b0ca48d641918f26003a0c2c1d9001d05de3be800e82e3191401841558daa00c20a8c6cf00610516361803082771ae4018412f8d6a00c2096c6b300610496337803082471994018411b8cd600c208ac667006104162fa803081ef1b8401840ed8c9600c2073c6cb00610386363803081b70d3c00740c58236003a05bc297001d012e1cf800e802f005ca184039819a094a00fc01f009611a441b80391a7220dc076401f816e012c2348837007200244ed801f1a72031200fc9db02ee012c2348837286200dc31e80b7001211a44038031001e018400f8040816f012c234883708ba00e408d80b70fae347c0ec816d109d014e187803700a650c205bc04b08d2005202ac6370081012e01c804b02b201540d2886b01b6046c05b40db8042007c004800f018f0d6402040c58042007c007808b06b204b409d80ae81270564153878e809711a4025803904fa00c400f80090fae003c0308041075203a2032c7c905fe0042025c03904fa00c4004815d045e08ac02587c90aea2b34007845f0022007c4ed806100ca0d54082406596ca06cc01040618c6e0a42025c065003e012c01c822b045e09f403094ff02f901868d688090ab653fc3e38731006615dc27a85450232007c233951f00c20542032c039045e046c01c84412b7613d45b9404b8096003c01c827d0062007c00489ef00820d64108404b807208a4117822d001209f4018801f08d2070423389ef008218dc7c68009003e010431b91270b52012a020c04113b604ba025c01f0012482c09786371dc63f8c0e89126807300e414186d1100e1b6400881f300720a0c40380110002045436b86d90da201540d28021018e07bc0889031093a38e201cc19100ca0024049803104da11a4aea80390042007c233891503b645fc08d811109ee13d41c78d991b3606540d586370d0a36346cf889b1b3a012c153894b1aca0f1419d409388d2575401c8021100e0454000801103b645fc08d811102aa024c21481450da61fea049c1850cfd01962348039004206ec04980650116003c08d8a71016f1df45b9409388ce002413681e703ea00c4049902e80cb119c01c81bb14e2008400480fb0126019405b89db02ee2dcc026811b015d02de22e8a710042007c008853505be2dcca8f811b022e24f40e54093900e045400884290a6a1b4c02f4065807206ec010800900ca276c0bb804d0efa02ba032c031003e004429a87ad0efa1ebc00789b506b205c41448ff71fea08843418f91032a017a01cc469106e06440d68065018a18f401c84c5071e0074018880700b203da01cc469032206b403281c9106e007c01c811502ee024c16f872b05ae1ee446c403988d220dc033805908d220dc0338039007a0194062863d032206b40e4819308ce007c00480e7024a046c1a1800f01c21cdc06d812f05ae137c05b83590ab611dc0e340e7824611a40e4845d01ee156c8b7406780ce50c2062c30f2c2a00dc0e780c501cd01960c88193035a11a448a805f191211a448a8837001218f4032880702ee12a401885e504da202438e81a080cb2454234801f0012004402085350d8200c4136863704221ed40d089d500ca26d20e7d3432a5106460e781908273008401181e70165047e1ce811f228a04e20f1ca1b210904c648f813080d7037c03541df83be0f84353869521e504be097810483c30e8400741cd84fa00c20cdd207001d05be03781cd0da2054a059c0b304ad0416160813b02590346082800e8167034405941698f5e1b8a0a3c5b502dd03a68a780e9250600240378575086205a40109431021e066c0a48147067d077e1f090e90d1e43b20cfc49b09462eba0cdc33d029a26ea0bece9105bd057e250810281cf50c4073406380c60262098ced91daa1a0c76b410d82fa146c08640bf9b2a36643438d9a815b0e7c0cd406384ae018c2508171033d025e04b80ac813f069c0d2810d013e02b605f80ac813f069c0d2809f04ad041e0af8159020d029609880a504ad01ae044806a839b16dc0c5806e8393083c36e8030831b13c427d810a82e30d941968141aa2a003a071c6e5006102ee05480f88107038c01840718d8e201c07540498d3e1b7c018400f839a20240b88083001d00b60ea8e82801f063415581df056e05040e48325127e050401682b70012) (q (ReplayFast.packedGroup 6 0x7c00680091d8e0d640a1814900e201e40804039803e002c0178035001209a404082e9092a00f4763803903e2064c750403d8136002201cc00904d2002c040825f050e007c0088edb1d8e35140fa81e701a63b5c75a80c508c604bc0c34035806e02341309430805f0024134825f003e002c000808108a6089c0188201005e0a1c0fd808703ba014c40186f503d100be0058001003e114c1138201098600c40e380810022002424f802d03f60764088812f00ed00b601b8066801b002c0008081000e013c00f8009001a00b4134835f059a126424f82db0062095a016c04f00160204004802f005a15641664031803e002c0008453044e0804003818d00ea00dc187880301920302016c00b001a002424f802d001a002424c804f029a0b6a017c01f001600040038023009e00249cb803904c20102006c04f001600040408007003e00340188023005e4e5c9358039022500be00f800b01020034074803120c20784027800906aa00bc0694031809e002413482cd240600be0a482c0801b013c020800880170024136800d0942007c005806d009e001c024820b122a4ec4038805520f1003600f800700160124004804f005e24549d8820b00e20154017801f000e002c024820b001a002406293b100ea2454122816b08c220dc021826d009e41e46cc8fab20da087c2a2849b209a1edc16582ed196e0d6c17e402f8012007c003800b009209b4036805f0d4606fc845802f04221ed40f7402f8012007c136800b00da126c00381bf1fea00342308043009e01841aa81c5065a0b6c144906d03aa4cd2006c01f000e002c0248043001209b4027934b06c200bc02f806d037e1a8c24d908b001a0754018806106aa0b6a018c7b501b500be005801f001209b4003934b009220dc48a93b10416091410c802f003a02d444b402f803e001c0118009007a041c0068011210a422c34c80fe801700241368007003e11ac011800b0342224c017803d0062007c004826d000e11ac011802f007600dc005889303fa013c0fc84a1008e3d248378ebf1f5200a40a593c6805f058c017801c8063042c00684ef039100be262800b0037068409082028017007c004826d000e11ac0b1800b0c3601fc0f284911e96092c00680910f5a0eba006c007009e007c083810b010a0172005c01f001209b4003846b0046118c0ab816302c2013c0c081890b6e002c0c181df0442045c0634007800e01bc0d8800d03560052006c5ab000e013c006801b0eba017403781610239006e00685ab003605e4037401b91ba003400d8543007e01ba00dc5ab0036003400383332582088c03781b5036200d200dc177018a081c10a400d8b56001c096806f01ce03840b880310352008409e804b041d001e0378007003600bc11281b30116008400689db015e043c00f918500110036003800903660084017808b0036089400681a7009e007c02e80d30eae015c8dc82bd019a02ba006c01b005e00240268083094601bc069800c810701340088007003600bc00f80831db6007c00482250366247a041c01f034e01bc10483c6809b007c2b14007800e006c017806f003e158c01ac00904da007c008803520fe128c06940078106006c026806f0012025400384a1021d001e084800904da007c0034095809a006c037810901060024136801f0146001e2488ebf035a025400340a3809e006c02e80090942015a041c01b009a01bc08481630106007c00484eb09e623ec0dc83f902bd020e026801b0b5601bc0b18179005e007c01f8119022e020c91f84130039020e0278009011a00dc063802080b7136c02e404d80de002400d826d005e007c026820b017e00540d68166809b00bc00d8061001209b4027801f00b629c403681ad01e2126c250808b05b602c43d69226803700bc00f80090036012c070806f00020d842368455032a08740d6808b004206ec041804d10b602ba025c01b0102004400f80a301ee012c091806f006614d2051c01b0102004400f80d9006201bc0d081ad01e6020a025c0810022007c07b806f122a14d200dc0810022039c0e68155034e006c037402f80de028c017804b01c2005400f800108da115429c80d10155012e04080eb016e05c42d88159018a012a05bc08101d616c40008011003e14d423680f7122a0e1405b82450531028e01780810022007c0738155034e01bc0a98880806300c4037404b88c604140ed402f80de00bc02580a30212007c06580150b6205941c280d1816e080a065c109001209b400f80bf002a16c40ce81108147012c0ae8009094208940c2822b01be032c2c98191016e0862025c0090942012c0518a71106e016c2d880df01a202dc11040a3834e06cc051876a80970024250849b0946013c00f812b0162012c0d9810f0207008407ecd1906b60ba2025c5ab02c605840c8817308c611ac00484a1003e0314068820d01fa29a410981ad09e6040a017c01f001201bc136802f1b2a012c248806d02b216c40ab81610441012e037804b021316ac0c5404b82ba01bc004826d003e00bc6ca804f20f218dc05c8040805f007c0d3804b005e01941e3404b803e002411281b3000a069c0c2822d02e602540e1402f834e0894027801f0c2a16ac0b0812b005e012c084411d8446043a083c3250215007e00f806e8127041c08e400f8126003a032c68100c9) (ReplayFast.packedGroup 5 0x242508003001a002a00ac623028d00360028001045e08ac116815d039a179400484a1000e007c23583910386444409483b304ee1104748400b800a00040018229045608b40e681fd003e3de46e68ed3220a3f340fb93c7223a21443118197006604848df911f213a0b2c9f04003803e18542358f79205607ac86f400180120014003801f044a020400080110016003404c81a502a6006400b80032862108c01b809d1d89000e0028009044a0204008800d003e00040038099034a06640a9801d002e0064054809d002a0cac001401d9f8e05442ae401780e605443734003a1ce40540a881ed000500560408011003e3a747b8808f028a02c2006c005044a007c0a9800d002a02a409e80f8802b007c0028225010200440a9800d034a00640058017002900661e381510c2900560008081009e002424f849501a603140f980fc801b002c0028009044a02040088001000e007c12b80a50166025c0c7813b02a201a40128c67093e085c5be8286801700140048225010200440008007009e007c00a800b02a6003405280b304ae063c04b813b02a201a40128c67093e085c6484015800a08940008007003e0264006c00500b206bc028400b86b2073a002c00d001602040088001000e007c0028023005e007401381e306b2006401d8031009211b429c801502360444036805f084603ea00ac01f0016000401780810022001c002801d03c6003401383590046006401d803108da115429c801500921ec43dc816d0b2604d403c81ff0e1e049a018c00701da05c4097883b03ae11240684019803250c200ec00b003a00c407688930342086c00e800b00620684062889302e203b4017811b08c6076a018c01d003e002c0038049024a245200ec01f001600040038005004600bc018800d0012007402480e300da1ed4092961502820d6407a401d80160004003801f005e00140118039032602a400e880308c6131401a80890e6a04542ee40398016001400680010102001c00f80eb03ca3d2c248812f00720d6406281770e0900e682f8f43040a419a017c01f001600040038005009e056c0ac815d106e07947a585fb00fe118c06780932a3e04f40b4905f00f60372002c00b0102007c0048269000a05640ae8837067e03ac248812f093e12640588348800b0024134800d001600040408007003e00bc12b8099027207c41ac80c503e6001401c849f092a0ba201cc01f000e095c7058a4101710016017800b003e0024134825f01022cd405380a1000a04fa017c02f017500d600f85450ef20802017c00904d200bc01a803904be00f40a1863d029d00f60048039093e00bc01a82690136))) (q (ReplayFast.packedGroup 4 0x43c00f800704ae002c0ac80d70042000469c8b3503960314007819a8017007c0018005000208b403a81cd009e0024087800b0936128c081400b800a00240b78001045e08b40e68007003e04c2001c005000207340048007003e128400181a5001608b4117816f0261002e00480050006069400081cd0942001c027801f00ca002c04b94e70b7a004c02d809e8017007c0008009000a000c0d281cd123e002c003846b00fa08dc031400b800a000c0d2802102b200040058d390019002e00480050006069400081cd0942001c00f822d123e3b52001c0050002073400484a1000e007c0018dd521d204cc7be81f7003644aa001c0050002073400484a1003e002c30a81631a72000c006c001009e002402083590421000e00f80010006030c00281cd00121284005861502c600b40cc81fd1ece3ef4014920d1086476c9e38ec680170014004801f0002000c0618199039a178c250822d045e002c7b38fbd1d8e0744876400b800a00040ae8009003e000c0618199039a178425081fd009e21ac033804100560d64062800d0052483442191db02ea35ac00581bc801b001400081cd0012013c0ae886b003e010431b8f7f1ab6002e09088788007001400081cd00121284001800b000a000411781cd000e007c86f80150509002e0028001039a) (q (ReplayFast.packedGroup 3 0x2c0d2800300020734003804f003e019408780090c2a08bc077844103a500260018005021e007c004800b034a00040e68007017a02a425180d3015a000c00580a902ba03e2005c003000a00040e68007009e007c12b80d700160034007822b045e062c032842f021e05f407781c110e21a3489d400f8016000c00f800701aa095a006c00b0006007c003825701ae001400081cd009e0584035817f008a0c946f0805d002208bc440400b8006007c003825701ca035c0028001039a002402781a3031e002c032846b021e00342c0806b09de13c4022810d1bc205ec02e871f047208eca7381b7026e30640cf400d8006) (ReplayFast.packedGroup 0 0x37800500020734001800702c602ec0054007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40204 : (runProg 6 (evenMask 217) (s40204,get4 s40204 0) p40204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h70 h78 h84 h90 h94 h102 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3309,(R Z7588 u94 94),(R u1 Z3 1)⟩,⟨Z1150,(R Z4352 u86 86),Z1150,Z1150⟩,⟨(R u102 Z1768 102),Z5272,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u84 Z2669 84),Z6760,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z326,Z3581,Z7678,Z326⟩,⟨(R u84 Z1245 84),Z4684,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2035,Z5549,Z2035,Z2035⟩,⟨Z2840,Z6870,Z2840,Z2840⟩⟩,⟨⟨Z605,Z3794,(R Z7795 u94 94),Z605⟩,⟨(R u90 Z1440 90),(R Z4849 u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,Z5784,Z2242,Z2242⟩,⟨(R Z2968 u26 26),Z7232,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4015 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1597 u63 63),Z4991,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3151 109),Z7478,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R Z7604 u94 94),(R u1 Z38 1)⟩,⟨Z1166,Z4416,Z1166,Z1166⟩,⟨Z1847,(R Z5419 u86 86),Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6802,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3614,Z7726,(R u16 Z370 16)⟩,⟨(R u90 Z1335 90),(R Z4741 u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2068,Z5660,Z2068,Z2068⟩,⟨Z2856,Z7076,Z2856,Z2856⟩⟩,⟨⟨(R u109 Z663 109),Z3828,Z7822,(R u109 Z663 109)⟩,⟨(R u84 Z1456 84),(R Z4870 u72 72),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2275 107),Z5863,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2999,(R Z7402 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4044 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u127 Z1614 127),Z5018,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2528 49),(R Z6498 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3205 u110 110),Z7498,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3473,Z7627,(R u65 Z126 65)⟩,⟨Z1187,Z4536,Z1187,Z1187⟩,⟨Z1882,(R Z5459 u86 86),Z1882,Z1882⟩,⟨(R Z2760 u38 38),Z6822,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3680,Z7754,(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,(R Z4779 u72 72),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5713,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,Z7114,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z785 16),Z3864,Z7850,(R u16 Z785 16)⟩,⟨Z1506,(R Z4896 u72 72),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3063,Z7424,Z3063,Z3063⟩⟩,⟨⟨(R u84 Z1041 84),Z4108,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u16 Z1635 16),Z5054,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2575,(R Z6590 u94 94),Z2575,Z2575⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7535 u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3522,(R Z7654 u94 94),(R (R Z189 u66 66) u72 72)⟩,⟨Z1205,Z4580,Z1205,Z1205⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z5503 u86 86),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R Z2812 u63 63),(R Z6849 u94 94),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u107 Z547 107),Z3735,(R Z7777 u94 94),(R u107 Z547 107)⟩,⟨Z1404,(R Z4815 u72 72),Z1404,Z1404⟩,⟨(R u43 Z2211 43),Z5750,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2890,Z7168,Z2890,Z2890⟩⟩,⟨⟨Z883,(R Z3982 u72 72),Z883,Z883⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z4954 u86 86),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z6346,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,⟨Z3099,Z7452,Z3099,Z3099⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4236,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5230,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2634,Z6682,Z2634,Z2634⟩,⟨(R u127 Z3292 127),Z7562,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3320,Z7592,(R u1 Z8 1)⟩,⟨Z1154,(R Z4358 u86 86),Z1154,Z1154⟩,⟨(R u43 Z1789 43),Z5280,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2673 84),Z6786,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z346,Z3589,Z7683,Z346⟩,⟨(R Z1276 u26 26),Z4700,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2044 u111 111),Z5570,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2844,Z6874,Z2844,Z2844⟩⟩,⟨⟨(R Z613 u80 80),Z3800,Z7799,(R Z613 u80 80)⟩,⟨(R u84 Z1444 84),(R Z4854 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2247 43),Z5807,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,Z7253,Z2973,Z2973⟩⟩,⟨⟨Z981,(R Z4028 u72 72),Z981,Z981⟩,⟨(R u127 Z1602 127),Z5000,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2516 113),Z6446,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3171,Z7483,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z7608,(R u1 Z45 1)⟩,⟨Z1175,Z4478,Z1175,Z1175⟩,⟨Z1853,(R Z5425 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z6809 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3619,(R Z7736 u94 94),(R Z376 u6 6)⟩,⟨(R u90 Z1342 90),(R Z4746 u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u102 Z2077 102),Z5668,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2860,(R Z7086 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u16 Z732 16),Z3835,Z7831,(R u16 Z732 16)⟩,⟨Z1466,(R Z4874 u72 72),Z1466,Z1466⟩,⟨Z2294,Z5974,Z2294,Z2294⟩,⟨(R u107 Z3028 107),Z7407,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u84 Z1029 84),Z4068,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u127 Z1618 127),Z5025,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2532 49),Z6522,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7506,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z7633,Z139⟩,⟨Z1191,Z4546,Z1191,Z1191⟩,⟨Z1887,(R Z5466 u86 86),Z1887,Z1887⟩,⟨Z2771,Z6826,Z2771,Z2771⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3694,Z7763,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1369,(R (R Z4799 u72 72) u86 86),Z1369,Z1369⟩,⟨Z2174,Z5720,Z2174,Z2174⟩,⟨Z2878,(R Z7140 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z795 16),Z3874,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1513 u94 94),(R Z4922 u86 86),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z6186,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3070,Z7428,Z3070,Z3070⟩⟩,⟨⟨Z1056,(R Z4196 u86 86),Z1056,Z1056⟩,⟨(R u16 Z1639 16),(R Z5212 u86 86),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2590 49),(R Z6599 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3264,Z7541,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3540,(R Z7658 u94 94),(R u1 Z213 1)⟩,⟨Z1215,Z4600,Z1215,Z1215⟩,⟨(R u102 (R u70 Z1985 70) 102),Z5522,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2819,(R Z6853 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z556 107),Z3759,(R Z7782 u94 94),(R u107 Z556 107)⟩,⟨Z1410,(R Z4820 u72 72),Z1410,Z1410⟩,⟨(R u43 Z2225 43),Z5757,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),Z7194,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z3992 u72 72) u86 86),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1574,(R Z4959 u86 86),Z1574,Z1574⟩,⟨(R u49 Z2491 49),Z6374,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3103,(R Z7456 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z1099,Z4244,Z1099,Z1099⟩,⟨(R Z1676 u80 80),Z5247,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2650 u20 20),Z6702,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨(R u127 Z3296 127),Z7568,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3328,Z7596,(R u1 Z14 1)⟩,⟨Z1158,Z4382,Z1158,Z1158⟩,⟨(R u107 Z1827 107),Z5295,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),Z6793,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3599,Z7693,(R (R Z350 u69 69) u72 72)⟩,⟨(R u90 Z1283 90),Z4714,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2054,Z5579,Z2054,Z2054⟩,⟨Z2848,Z6882,Z2848,Z2848⟩⟩,⟨⟨(R Z617 u80 80),Z3816,Z7805,(R Z617 u80 80)⟩,⟨(R u84 Z1448 84),(R Z4859 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2251 43),Z5812,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2983,(R Z7261 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4034 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1606,Z5007,Z1606,Z1606⟩,⟨(R u113 Z2520 113),Z6462,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3180,Z7489,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7617,(R u1 Z100 1)⟩,⟨Z1179,Z4496,Z1179,Z1179⟩,⟨Z1863,(R Z5429 u86 86),Z1863,Z1863⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3635,(R Z7740 u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1349 90),(R (R Z4769 u72 72) u86 86),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u102 Z2086 102),Z5678,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2866,Z7097,Z2866,Z2866⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3849,Z7837,(R (R Z772 u80 80) u111 111)⟩,⟨Z1474,(R Z4886 u72 72),Z1474,Z1474⟩,⟨(R u45 Z2306 45),Z5990,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7414 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u84 Z1033 84),Z4082,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1627,Z5038,Z1627,Z1627⟩,⟨(R u113 Z2552 113),Z6554,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 Z3242 127),(R Z7522 u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3500,Z7644,(R Z164 u20 20)⟩,⟨Z1195,Z4562,Z1195,Z1195⟩,⟨(R u45 Z1904 45),(R Z5470 u86 86),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2782 u86 86),(R Z6839 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u90 Z501 90),Z3713,(R Z7769 u94 94),(R u90 Z501 90)⟩,⟨Z1378,(R (R Z4804 u72 72) u86 86),Z1378,Z1378⟩,⟨Z2179,Z5733,Z2179,Z2179⟩,⟨Z2882,Z7148,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3878,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1517 u94 94),Z4928,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6302,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3076,Z7433,Z3076,Z3076⟩⟩,⟨⟨Z1064,Z4212,Z1064,Z1064⟩,⟨Z1643,(R Z5217 u86 86),Z1643,Z1643⟩,⟨(R u113 Z2604 113),Z6638,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3278,Z7548,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z308,Z3551,Z7668,Z308⟩,⟨(R Z1222 u20 20),Z4616,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2006,Z5533,Z2006,Z2006⟩,⟨Z2823,Z6857,Z2823,Z2823⟩⟩,⟨⟨Z565,Z3763,(R Z7787 u94 94),Z565⟩,⟨Z1419,(R Z4824 u72 72),Z1419,Z1419⟩,⟨(R u107 Z2230 107),Z5770,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z7211,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4004 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1580,(R Z4963 u86 86),Z1580,Z1580⟩,⟨(R u49 Z2499 49),Z6394,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7460 u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1106,(R Z4316 u86 86),Z1106,Z1106⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5258,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2654 u20 20),Z6741,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨(R u127 Z3300 127),Z7572,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7600 u94 94),(R u65 Z27 65)⟩,⟨Z1162,Z4404,Z1162,Z1162⟩,⟨Z1837,Z5304,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z6798,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z3606,(R Z7704 u94 94),Z360⟩,⟨(R u90 Z1290 90),(R (R Z4736 u72 72) u86 86),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2058,Z5653,Z2058,Z2058⟩,⟨Z2852,Z7069,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3821,Z7813,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1452 90),(R Z4864 u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2271 107),Z5845,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2990 90),Z7287,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4039 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1610,Z5012,Z1610,Z1610⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3185,Z7494,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,Z7623,(R u65 Z116 65)⟩,⟨Z1183,Z4520,Z1183,Z1183⟩,⟨Z1877,(R Z5450 u86 86),Z1877,Z1877⟩,⟨(R Z2755 u38 38),Z6817,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z455,Z3652,Z7745,Z455⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4774 u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2100 u72 72),Z5698,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2870,Z7103,Z2870,Z2870⟩⟩,⟨⟨(R Z776 u111 111),Z3860,Z7844,(R Z776 u111 111)⟩,⟨Z1490,(R Z4891 u72 72),Z1490,Z1490⟩,⟨(R u109 Z2322 109),Z6007,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3045 107),Z7419,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u84 Z1037 84),Z4100,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u16 Z1631 16),Z5048,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2556 113),(R Z6582 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 Z3250 127),(R Z7531 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3506,Z7650,(R u84 Z175 84)⟩,⟨Z1200,Z4572,Z1200,Z1200⟩,⟨(R u102 Z1970 102),(R Z5494 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2808 u63 63),Z6843,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u43 Z522 43),Z3719,(R Z7773 u94 94),(R u43 Z522 43)⟩,⟨Z1390,(R (R Z4809 u72 72) u86 86),Z1390,Z1390⟩,⟨(R Z2203 u110 110),Z5744,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2886,Z7160,Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3973 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1528,Z4933,Z1528,Z1528⟩,⟨Z2456,(R Z6315 u94 94),Z2456,Z2456⟩,⟨Z3091,Z7448,Z3091,Z3091⟩⟩,⟨⟨Z1083,Z4220,Z1083,Z1083⟩,⟨Z1656,Z5223,Z1656,Z1656⟩,⟨(R u113 Z2616 113),Z6662,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3282,Z7553,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z321,Z3559,Z7674,Z321⟩,⟨(R Z1227 u20 20),Z4664,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2020,Z5544,Z2020,Z2020⟩,⟨(R u127 Z2831 127),Z6865,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z582 16),Z3769,(R Z7791 u94 94),(R u16 Z582 16)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4843 u72 72),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2238 107),Z5779,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,Z7221,Z2946,Z2946⟩⟩,⟨⟨Z962,(R Z4010 u72 72),Z962,Z962⟩,⟨Z1589,Z4970,Z1589,Z1589⟩,⟨(R u113 Z2508 113),(R Z6414 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7468,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z1119 u6 6),(R Z4336 u86 86),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1745,Z5266,Z1745,Z1745⟩,⟨(R u84 Z2664 84),Z6751,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3304,Z7576,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3310,Z7589,(R u1 Z4 1)⟩,⟨Z1151,(R Z4354 u86 86),Z1151,Z1151⟩,⟨(R u102 Z1769 102),Z5273,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u84 Z2670 84),Z6780,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z343,Z3582,Z7679,Z343⟩,⟨(R (R Z1251 u72 72) u86 86),Z4688,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2038,Z5554,Z2038,Z2038⟩,⟨Z2841,Z6871,Z2841,Z2841⟩⟩,⟨⟨Z607,Z3795,(R Z7796 u94 94),Z607⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z4850 u72 72),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2243 43),Z5786,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2970 u26 26),Z7234,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4016 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1599,Z4992,Z1599,Z1599⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,Z7479,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z7605,(R u1 Z39 1)⟩,⟨Z1167,Z4472,Z1167,Z1167⟩,⟨Z1849,(R Z5420 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z6805,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3615,(R Z7733 u94 94),(R u16 Z371 16)⟩,⟨(R u90 Z1336 90),(R Z4742 u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2069,Z5661,Z2069,Z2069⟩,⟨Z2857,Z7077,Z2857,Z2857⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3829,Z7823,(R u78 (R u70 Z702 70) 78)⟩,⟨(R u84 Z1457 84),(R Z4871 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2276 107),Z5864,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3002 43),Z7403,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u84 Z1026 84),Z4056,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1615,Z5019,Z1615,Z1615⟩,⟨(R u49 Z2529 49),Z6506,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7501,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7628,(R u65 Z127 65)⟩,⟨Z1188,Z4538,Z1188,Z1188⟩,⟨Z1884,(R Z5460 u86 86),Z1884,Z1884⟩,⟨Z2762,Z6823,Z2762,Z2762⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3683,Z7755,(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,(R Z4780 u72 72),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5714,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2875,(R Z7128 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u16 Z786 16),Z3866,Z7851,(R u16 Z786 16)⟩,⟨Z1507,(R Z4898 u72 72),Z1507,Z1507⟩,⟨(R u109 Z2327 109),(R Z6134 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3065,(R Z7425 u94 94),Z3065,Z3065⟩⟩,⟨⟨Z1042,Z4112,Z1042,Z1042⟩,⟨Z1636,(R Z5208 u86 86),Z1636,Z1636⟩,⟨(R u49 Z2576 49),(R Z6594 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7536 u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3525,(R Z7655 u94 94),(R u1 Z206 1)⟩,⟨Z1209,Z4582,Z1209,Z1209⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z5504 u86 86),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u127 Z2815 127),(R Z6850 u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z548 107),Z3737,(R Z7778 u94 94),(R u107 Z548 107)⟩,⟨Z1407,(R Z4816 u72 72),Z1407,Z1407⟩,⟨(R u43 Z2213 43),Z5754,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2891,Z7169,Z2891,Z2891⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z3983 u72 72),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z4955 u86 86),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z6350,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3100,(R Z7453 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z1094 u69 69),Z4238,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z1673 u94 94),Z5231,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2640,Z6690,Z2640,Z2640⟩,⟨(R u127 Z3293 127),Z7563,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3322,Z7593,(R u1 Z9 1)⟩,⟨Z1155,(R Z4360 u86 86),Z1155,Z1155⟩,⟨(R u107 Z1815 107),Z5281,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u84 Z2674 84),Z6787,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3591,Z7684,(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1278 u26 26),Z4702,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2046 u111 111),Z5572,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2845,Z6876,Z2845,Z2845⟩⟩,⟨⟨(R Z614 u80 80),Z3810,Z7801,(R Z614 u80 80)⟩,⟨Z1445,(R Z4855 u72 72),Z1445,Z1445⟩,⟨(R u43 Z2248 43),Z5808,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2976 90),Z7256,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z982,(R Z4030 u72 72),Z982,Z982⟩,⟨Z1603,Z5002,Z1603,Z1603⟩,⟨(R u113 Z2517 113),Z6450,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3173,Z7484,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z7612,Z88⟩,⟨Z1176,Z4480,Z1176,Z1176⟩,⟨Z1856,(R Z5426 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2725 113),Z6810,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,Z3620,(R Z7737 u94 94),Z406⟩,⟨(R u90 Z1343 90),(R Z4747 u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u102 Z2078 102),Z5669,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2861,Z7089,Z2861,Z2861⟩⟩,⟨⟨Z750,Z3842,Z7833,Z750⟩,⟨Z1467,(R Z4883 u72 72),Z1467,Z1467⟩,⟨(R u45 Z2297 45),Z5978,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7408,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u84 Z1030 84),Z4076,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1619,Z5026,Z1619,Z1619⟩,⟨(R u113 Z2549 113),(R Z6534 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u127 Z3238 127),Z7508,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨Z141,Z3495,(R Z7634 u94 94),Z141⟩,⟨Z1192,Z4548,Z1192,Z1192⟩,⟨Z1888,(R Z5467 u86 86),Z1888,Z1888⟩,⟨(R u102 Z2772 102),Z6828,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u78 Z492 78),Z3707,Z7764,(R u78 Z492 78)⟩,⟨Z1371,(R (R Z4801 u72 72) u86 86),Z1371,Z1371⟩,⟨Z2175,Z5721,Z2175,Z2175⟩,⟨Z2879,(R Z7141 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z796 16),Z3875,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1514 u94 94),Z4923,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2335 45),(R Z6198 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3073,Z7429,Z3073,Z3073⟩⟩,⟨⟨Z1057,Z4200,Z1057,Z1057⟩,⟨Z1640,(R Z5213 u86 86),Z1640,Z1640⟩,⟨(R u49 Z2591 49),Z6614,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3275,Z7542,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z300,Z3545,(R Z7659 u94 94),Z300⟩,⟨Z1216,Z4604,Z1216,Z1216⟩,⟨(R u102 (R u70 Z1988 70) 102),Z5523,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2820,(R Z6854 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R u107 Z557 107),Z3760,(R Z7783 u94 94),(R u107 Z557 107)⟩,⟨Z1411,(R Z4821 u72 72),Z1411,Z1411⟩,⟨(R u107 Z2226 107),Z5758,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2916,Z7198,Z2916,Z2916⟩⟩,⟨⟨(R Z908 u26 26),(R Z3996 u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1575,(R Z4960 u86 86),Z1575,Z1575⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3104,(R Z7457 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z1100,Z4246,Z1100,Z1100⟩,⟨(R (R Z1677 u80 80) u94 94),Z5248,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2651 u20 20),Z6735,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨(R u127 Z3297 127),(R Z7569 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R Z7597 u94 94),(R u1 Z18 1)⟩,⟨Z1159,Z4384,Z1159,Z1159⟩,⟨(R u107 Z1828 107),Z5296,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2686 49),Z6794,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z352 u69 69),Z3601,Z7696,(R Z352 u69 69)⟩,⟨(R u90 Z1284 90),Z4716,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2055,Z5581,Z2055,Z2055⟩,⟨Z2849,Z7038,Z2849,Z2849⟩⟩,⟨⟨Z618,Z3817,Z7806,Z618⟩,⟨Z1449,(R Z4861 u72 72),Z1449,Z1449⟩,⟨(R u43 Z2252 43),Z5814,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2985 90),(R Z7264 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4035 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 Z1607 127),Z5008,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2521 113),Z6466,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3181,Z7490,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,Z7618,(R u1 Z102 1)⟩,⟨Z1180,Z4500,Z1180,Z1180⟩,⟨Z1866,(R Z5443 u86 86),Z1866,Z1866⟩,⟨Z2738,Z6814,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z437 65),Z3637,Z7742,(R u65 Z437 65)⟩,⟨(R u90 Z1353 90),(R Z4770 u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u102 Z2087 102),Z5689,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2867,(R Z7098 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3854,Z7839,(R (R Z773 u80 80) u111 111)⟩,⟨Z1475,(R Z4887 u72 72),Z1475,Z1475⟩,⟨(R u45 Z2309 45),(R Z5994 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z7415,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u84 Z1034 84),Z4084,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1628 16),Z5042,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2553 113),Z6558,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3244 127),Z7523,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3501,Z7645,(R Z165 u20 20)⟩,⟨Z1196,Z4564,Z1196,Z1196⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5471 u86 86),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2787,Z6840,Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3715,(R Z7770 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1383,(R (R Z4806 u72 72) u86 86),Z1383,Z1383⟩,⟨Z2195,Z5734,Z2195,Z2195⟩,⟨Z2883,Z7152,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3879,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1518,Z4930,Z1518,Z1518⟩,⟨Z2435,Z6310,Z2435,Z2435⟩,⟨Z3077,(R Z7435 u94 94),Z3077,Z3077⟩⟩,⟨⟨Z1065,Z4214,Z1065,Z1065⟩,⟨(R u16 Z1644 16),(R Z5218 u86 86),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2605 113),Z6646,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3279,Z7550,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z309,Z3553,Z7669,Z309⟩,⟨(R Z1223 u20 20),Z4652,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2012,Z5537,Z2012,Z2012⟩,⟨(R u127 Z2827 127),Z6858,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u16 Z576 16),Z3764,(R Z7788 u94 94),(R u16 Z576 16)⟩,⟨Z1420,(R Z4838 u72 72),Z1420,Z1420⟩,⟨(R u107 Z2232 107),Z5771,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),Z7215,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4006 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1583,(R Z4964 u86 86),Z1583,Z1583⟩,⟨(R u49 Z2505 49),Z6402,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),Z7463,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1108,(R Z4324 u86 86),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5259,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2659,Z6742,Z2659,Z2659⟩,⟨Z3301,Z7573,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7601 u94 94),(R u65 Z32 65)⟩,⟨Z1163,Z4406,Z1163,Z1163⟩,⟨Z1840,Z5305,Z1840,Z1840⟩,⟨(R u49 Z2700 49),Z6799,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3608,Z7708,(R u16 Z361 16)⟩,⟨Z1292,(R Z4737 u72 72),Z1292,Z1292⟩,⟨Z2059,Z5654,Z2059,Z2059⟩,⟨Z2853,Z7072,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3823,Z7815,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z4865 u72 72),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2272 107),Z5847,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2991 90),Z7398,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4040 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u127 Z1611 127),Z5015,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3186,Z7495,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z7624,(R u65 Z117 65)⟩,⟨Z1184,Z4528,Z1184,Z1184⟩,⟨Z1879,(R Z5451 u86 86),Z1879,Z1879⟩,⟨Z2756,Z6818,Z2756,Z2756⟩⟩,⟨⟨Z459,Z3654,Z7748,Z459⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4775 u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5705,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2871,Z7106,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z782 16),Z3861,Z7845,(R u16 Z782 16)⟩,⟨Z1503,(R Z4892 u72 72),Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z7420,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1038 84),Z4102,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1632,Z5049,Z1632,Z1632⟩,⟨(R u113 Z2557 113),(R Z6585 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 Z3252 127),(R Z7532 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z176,Z3517,Z7651,Z176⟩,⟨Z1201,Z4574,Z1201,Z1201⟩,⟨(R u102 Z1972 102),(R Z5499 u86 86),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2809 u63 63),Z6844,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u43 Z531 43),Z3721,(R Z7774 u94 94),(R u43 Z531 43)⟩,⟨Z1391,(R (R Z4810 u72 72) u86 86),Z1391,Z1391⟩,⟨(R Z2204 u110 110),Z5745,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2887,Z7162,Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3974 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1534,Z4934,Z1534,Z1534⟩,⟨Z2478,Z6326,Z2478,Z2478⟩,⟨Z3092,Z7449,Z3092,Z3092⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z4226,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1658,Z5224,Z1658,Z1658⟩,⟨(R u113 Z2617 113),Z6670,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3283,Z7555,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z323,Z3572,Z7675,Z323⟩,⟨(R u84 Z1232 84),Z4668,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2021,Z5546,Z2021,Z2021⟩,⟨Z2832,Z6866,Z2832,Z2832⟩⟩,⟨⟨Z589,Z3771,(R Z7792 u94 94),Z589⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4844 u72 72),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2239 107),Z5780,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,Z7223,Z2949,Z2949⟩⟩,⟨⟨(R u84 Z967 84),(R Z4011 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1593,Z4972,Z1593,Z1593⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7469,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z1121 u6 6),(R Z4344 u86 86),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1754 u38 38),Z5268,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2665,Z6752,Z2665,Z2665⟩,⟨Z3306,Z7577,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3316,Z7590,(R u1 Z5 1)⟩,⟨Z1152,(R Z4355 u86 86),Z1152,Z1152⟩,⟨(R u102 Z1774 102),Z5274,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨Z344,Z3585,Z7681,Z344⟩,⟨Z1254,Z4694,Z1254,Z1254⟩,⟨Z2041,Z5555,Z2041,Z2041⟩,⟨Z2842,Z6872,Z2842,Z2842⟩⟩,⟨⟨Z611,Z3797,Z7797,Z611⟩,⟨(R u90 Z1442 90),(R Z4852 u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2244 43),Z5798,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2971 u26 26),Z7237,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4024 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1600,Z4993,Z1600,Z1600⟩,⟨(R u113 Z2514 113),Z6438,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3160,Z7480,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7606,(R u1 Z43 1)⟩,⟨Z1168,Z4474,Z1168,Z1168⟩,⟨Z1850,(R Z5421 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z6806,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z3616,(R Z7734 u94 94),Z372⟩,⟨(R u90 Z1337 90),(R Z4744 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2072 u38 38),Z5663,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2858,Z7078,Z2858,Z2858⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z3830,Z7826,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1458,(R Z4872 u72 72),Z1458,Z1458⟩,⟨(R u107 Z2277 107),Z5866,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3007 43),Z7405,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4062 u86 86),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u127 Z1616 127),Z5022,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7502,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7629,(R u65 Z128 65)⟩,⟨Z1189,Z4540,Z1189,Z1189⟩,⟨Z1885,(R Z5461 u86 86),Z1885,Z1885⟩,⟨(R u102 Z2763 102),Z6824,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u78 Z486 78),Z3684,Z7759,(R u78 Z486 78)⟩,⟨Z1365,(R Z4781 u72 72),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5715,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,(R Z7138 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u16 Z787 16),Z3868,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1509,(R Z4899 u72 72),Z1509,Z1509⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6146,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3067,Z7426,Z3067,Z3067⟩⟩,⟨⟨Z1044,Z4116,Z1044,Z1044⟩,⟨(R u16 Z1637 16),(R Z5210 u86 86),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2579 49),(R Z6597 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7537 u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3528,(R Z7656 u94 94),(R u1 Z207 1)⟩,⟨Z1210,Z4584,Z1210,Z1210⟩,⟨(R u102 Z1981 102),(R Z5506 u86 86),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2817,(R Z6851 u94 94),Z2817,Z2817⟩⟩,⟨⟨(R u107 Z551 107),Z3756,(R Z7779 u94 94),(R u107 Z551 107)⟩,⟨Z1408,(R Z4817 u72 72),Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z5755,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,Z7172,Z2892,Z2892⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z3984 u72 72),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1572,(R Z4956 u86 86),Z1572,Z1572⟩,⟨(R (R Z2486 u80 80) u111 111),Z6354,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3101,(R Z7454 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z1096,Z4240,Z1096,Z1096⟩,⟨(R (R Z1674 u80 80) u94 94),Z5232,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2645,Z6694,Z2645,Z2645⟩,⟨(R u127 Z3294 127),Z7564,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7594,(R u1 Z11 1)⟩,⟨Z1156,(R Z4362 u86 86),Z1156,Z1156⟩,⟨(R u107 Z1818 107),Z5282,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2675,Z6788,Z2675,Z2675⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3596,Z7686,(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1279 u26 26),Z4704,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2048 u111 111),Z5577,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2846,Z6877,Z2846,Z2846⟩⟩,⟨⟨Z615,Z3811,Z7803,Z615⟩,⟨Z1446,(R Z4856 u72 72),Z1446,Z1446⟩,⟨(R u43 Z2249 43),Z5809,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2979 90),(R Z7258 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z988,(R Z4031 u72 72),Z988,Z988⟩,⟨Z1604,Z5003,Z1604,Z1604⟩,⟨(R u113 Z2518 113),Z6454,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3176,Z7485,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,Z7613,(R u1 Z89 1)⟩,⟨Z1177,Z4488,Z1177,Z1177⟩,⟨Z1858,(R Z5427 u86 86),Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z6811,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3632,(R Z7738 u94 94),(R u1 Z411 1)⟩,⟨(R u90 Z1347 90),(R Z4748 u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2081,Z5670,Z2081,Z2081⟩,⟨Z2863,Z7091,Z2863,Z2863⟩⟩,⟨⟨Z764,Z3843,Z7834,Z764⟩,⟨Z1468,(R Z4884 u72 72),Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z5982,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),Z7411,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u84 Z1031 84),Z4078,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1625,Z5027,Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z6542,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u127 Z3239 127),(R Z7513 u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨Z159,Z3496,Z7639,Z159⟩,⟨Z1193,Z4554,Z1193,Z1193⟩,⟨Z1889,(R Z5468 u86 86),Z1889,Z1889⟩,⟨(R u102 Z2774 102),(R Z6830 u94 94),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3708,Z7765,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1374,(R (R Z4802 u72 72) u86 86),Z1374,Z1374⟩,⟨Z2176,Z5722,Z2176,Z2176⟩,⟨Z2880,(R Z7142 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z797 16),Z3876,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1515 u94 94),Z4926,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6218,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3074,Z7430,Z3074,Z3074⟩⟩,⟨⟨Z1058,Z4206,Z1058,Z1058⟩,⟨(R u16 Z1641 16),(R Z5215 u86 86),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3276,Z7546,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z302,Z3546,Z7663,Z302⟩,⟨Z1217,Z4608,Z1217,Z1217⟩,⟨(R (R u102 Z1990 102) u110 110),Z5527,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u127 Z2821 127),(R Z6855 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z558 107),Z3761,(R Z7784 u94 94),(R u107 Z558 107)⟩,⟨Z1412,(R Z4822 u72 72),Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z5759,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),Z7199,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4002 u72 72),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1577,(R Z4961 u86 86),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z6382,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3105,(R Z7458 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1102,Z4248,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5254,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2652 u20 20),(R Z6739 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨(R u127 Z3298 127),Z7570,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R Z7598 u94 94),(R u65 Z25 65)⟩,⟨Z1160,Z4394,Z1160,Z1160⟩,⟨(R u107 Z1830 107),Z5298,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2687 49),Z6796,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3602,(R Z7700 u94 94),(R u16 Z358 16)⟩,⟨(R u90 Z1286 90),Z4724,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2056,Z5582,Z2056,Z2056⟩,⟨Z2850,Z7049,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z634 45),Z3818,Z7808,(R u45 Z634 45)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z4862 u72 72),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2269 107),Z5843,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2987 90),Z7268,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4036 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u127 Z1608 127),Z5009,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2522,Z6470,Z2522,Z2522⟩,⟨Z3182,Z7491,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z7619,(R u1 Z104 1)⟩,⟨Z1181,Z4514,Z1181,Z1181⟩,⟨Z1869,(R Z5444 u86 86),Z1869,Z1869⟩,⟨Z2747,Z6815,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z440 65),Z3639,Z7743,(R u65 Z440 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4772 u72 72),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u102 Z2089 102),Z5690,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2868,Z7101,Z2868,Z2868⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3858,Z7841,(R (R Z774 u80 80) u111 111)⟩,⟨Z1477,(R Z4889 u72 72),Z1477,Z1477⟩,⟨(R u45 Z2310 45),Z6005,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7417,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u84 Z1035 84),Z4088,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1629,Z5043,Z1629,Z1629⟩,⟨(R u113 Z2554 113),(R Z6574 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 Z3246 127),Z7525,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3503,Z7648,(R Z166 u20 20)⟩,⟨Z1197,Z4568,Z1197,Z1197⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5476 u86 86),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2797,Z6841,Z2797,Z2797⟩⟩,⟨⟨Z512,Z3716,(R Z7771 u94 94),Z512⟩,⟨Z1387,(R (R Z4807 u72 72) u86 86),Z1387,Z1387⟩,⟨Z2201,Z5736,Z2201,Z2201⟩,⟨Z2884,Z7158,Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3881,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z4931,Z1521,Z1521⟩,⟨(R u16 Z2451 16),(R Z6313 u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3078,(R Z7444 u94 94),Z3078,Z3078⟩⟩,⟨⟨Z1067,Z4216,Z1067,Z1067⟩,⟨(R u16 Z1645 16),(R Z5219 u86 86),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2613 113),Z6654,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3280,Z7551,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z310,Z3555,Z7672,Z310⟩,⟨(R Z1224 u20 20),Z4656,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2017,Z5538,Z2017,Z2017⟩,⟨(R u127 Z2828 127),Z6859,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 Z577 16),Z3765,(R Z7789 u94 94),(R u16 Z577 16)⟩,⟨Z1423,(R Z4839 u72 72),Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z5772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),Z7217,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4007 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1584,Z4968,Z1584,Z1584⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3139 109),Z7464,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1110,(R Z4328 u86 86),Z1110,Z1110⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5263,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u84 Z2661 84),Z6743,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3302,Z7574,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3353,(R Z7602 u94 94),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1164,Z4410,Z1164,Z1164⟩,⟨Z1841,Z5307,Z1841,Z1841⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3610,Z7712,(R u16 Z362 16)⟩,⟨Z1293,(R Z4739 u72 72),Z1293,Z1293⟩,⟨Z2066,Z5658,Z2066,Z2066⟩,⟨Z2854,(R Z7073 u94 94),Z2854,Z2854⟩⟩,⟨⟨(R u109 Z657 109),Z3825,Z7819,(R u109 Z657 109)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z4866 u72 72),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2273 107),Z5850,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2992 90),Z7399,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4042 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1612,Z5016,Z1612,Z1612⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3189,Z7496,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z7625,(R u65 Z118 65)⟩,⟨Z1185,Z4532,Z1185,Z1185⟩,⟨Z1880,(R Z5454 u86 86),Z1880,Z1880⟩,⟨(R Z2757 u38 38),Z6819,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3656,Z7750,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4777 u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5711,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2872,(R Z7109 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z783 16),Z3862,Z7847,(R u16 Z783 16)⟩,⟨Z1504,(R Z4894 u72 72),Z1504,Z1504⟩,⟨(R u109 Z2324 109),Z6014,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3057,Z7421,Z3057,Z3057⟩⟩,⟨⟨(R u84 Z1039 84),Z4104,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u16 Z1633 16),Z5051,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2558 113),(R Z6586 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 Z3255 127),(R Z7533 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3519,(R Z7652 u94 94),(R u84 Z177 84)⟩,⟨Z1203,Z4576,Z1203,Z1203⟩,⟨(R u102 (R u70 Z1973 70) 102),(R Z5500 u86 86),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨Z2810,Z6846,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z542 107),Z3722,(R Z7775 u94 94),(R u107 Z542 107)⟩,⟨Z1397,(R (R Z4811 u72 72) u86 86),Z1397,Z1397⟩,⟨Z2205,Z5747,Z2205,Z2205⟩,⟨Z2888,Z7165,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3975 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4935,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2482 u110 110) u111 111),Z6330,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3096,Z7450,Z3096,Z3096⟩⟩,⟨⟨(R Z1090 u86 86),Z4228,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1660,Z5225,Z1660,Z1660⟩,⟨Z2626,Z6674,Z2626,Z2626⟩,⟨Z3284,Z7557,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z324,Z3574,Z7676,Z324⟩,⟨(R u84 Z1234 84),Z4676,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2029,Z5547,Z2029,Z2029⟩,⟨(R u127 Z2833 127),Z6867,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z594,Z3774,(R Z7793 u94 94),Z594⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z4845 u72 72),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2240 107),Z5781,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,Z7228,Z2958,Z2958⟩⟩,⟨⟨(R u84 Z968 84),(R Z4012 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1594 u63 63),Z4974,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7474,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z1148,(R Z4348 u86 86),Z1148,Z1148⟩,⟨Z1755,Z5270,Z1755,Z1755⟩,⟨Z2666,(R Z6755 u94 94),Z2666,Z2666⟩,⟨Z3307,(R Z7579 u94 94),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z7591,(R u1 Z6 1)⟩,⟨Z1153,(R Z4356 u86 86),Z1153,Z1153⟩,⟨(R Z1781 u66 66),Z5275,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u84 Z2672 84),(R Z6784 u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z345,Z3586,Z7682,Z345⟩,⟨(R Z1275 u26 26),Z4696,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2043 u111 111),Z5569,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2843,Z6873,Z2843,Z2843⟩⟩,⟨⟨(R Z612 u80 80),Z3799,Z7798,(R Z612 u80 80)⟩,⟨(R u90 Z1443 90),(R Z4853 u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2245 43),Z5802,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2972 u26 26),(R Z7248 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z980,(R Z4026 u72 72),Z980,Z980⟩,⟨Z1601,Z4998,Z1601,Z1601⟩,⟨(R u113 Z2515 113),Z6442,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3169,Z7482,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7607,(R u1 Z44 1)⟩,⟨Z1172,Z4476,Z1172,Z1172⟩,⟨Z1852,(R Z5422 u86 86),Z1852,Z1852⟩,⟨(R u113 Z2719 113),Z6808,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3618,(R Z7735 u94 94),(R u16 Z373 16)⟩,⟨(R u90 Z1341 90),(R Z4745 u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u102 Z2076 102),Z5665,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2859,Z7082,Z2859,Z2859⟩⟩,⟨⟨Z724,Z3831,Z7829,Z724⟩,⟨(R u84 Z1459 84),(R Z4873 u72 72),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2278 107),Z5869,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3009 43),Z7406,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4064 u86 86),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u127 Z1617 127),Z5024,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7503 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7632,(R u65 Z130 65)⟩,⟨Z1190,Z4544,Z1190,Z1190⟩,⟨Z1886,(R Z5464 u86 86),Z1886,Z1886⟩,⟨(R u102 Z2768 102),Z6825,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u90 Z488 90),Z3686,Z7762,(R u90 Z488 90)⟩,⟨Z1368,(R Z4782 u72 72),Z1368,Z1368⟩,⟨Z2155,Z5718,Z2155,Z2155⟩,⟨Z2877,(R Z7139 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z794 16),Z3873,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1510,(R Z4901 u72 72),Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3069,Z7427,Z3069,Z3069⟩⟩,⟨⟨Z1051,(R Z4194 u86 86),Z1051,Z1051⟩,⟨Z1638,(R Z5211 u86 86),Z1638,Z1638⟩,⟨(R u49 Z2588 49),(R Z6598 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7538 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3531,(R Z7657 u94 94),(R u1 Z211 1)⟩,⟨Z1211,Z4596,Z1211,Z1211⟩,⟨(R u102 (R u70 Z1982 70) 102),Z5521,(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R u127 Z2818 127),(R Z6852 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z554 107),Z3758,(R Z7781 u94 94),(R u107 Z554 107)⟩,⟨Z1409,(R Z4819 u72 72),Z1409,Z1409⟩,⟨(R u43 Z2223 43),Z5756,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,(R Z7193 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z3990 u72 72) u86 86),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1573,(R Z4957 u86 86),Z1573,Z1573⟩,⟨(R u49 Z2490 49),(R Z6366 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3102,(R Z7455 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z1097,Z4242,Z1097,Z1097⟩,⟨(R (R Z1675 u80 80) u94 94),Z5233,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2649,Z6698,Z2649,Z2649⟩,⟨(R u127 Z3295 127),Z7567,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,Z7595,(R u1 Z12 1)⟩,⟨Z1157,(R Z4364 u86 86),Z1157,Z1157⟩,⟨(R u107 Z1819 107),Z5294,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,Z6789,Z2681,Z2681⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3598,Z7687,(R (R Z349 u69 69) u72 72)⟩,⟨(R u90 Z1281 90),Z4712,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2049,Z5578,Z2049,Z2049⟩,⟨Z2847,Z6880,Z2847,Z2847⟩⟩,⟨⟨(R Z616 u80 80),Z3813,Z7804,(R Z616 u80 80)⟩,⟨(R u84 Z1447 84),(R Z4857 u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2250 43),Z5811,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2982 90),(R Z7260 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4032 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u127 Z1605 127),Z5006,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2519 113),(R Z6458 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3179,Z7487,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z7614,(R u1 Z91 1)⟩,⟨Z1178,Z4494,Z1178,Z1178⟩,⟨Z1862,(R Z5428 u86 86),Z1862,Z1862⟩,⟨Z2731,Z6812,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3633,(R Z7739 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1348 90),(R Z4749 u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨Z2865,Z7095,Z2865,Z2865⟩⟩,⟨⟨Z767,Z3847,Z7836,Z767⟩,⟨Z1471,(R Z4885 u72 72),Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z5986,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),Z7413,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u84 Z1032 84),Z4080,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1626,Z5037,Z1626,Z1626⟩,⟨(R u113 Z2551 113),Z6550,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 Z3241 127),Z7518,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3498,(R Z7643 u94 94),(R Z162 u20 20)⟩,⟨Z1194,Z4556,Z1194,Z1194⟩,⟨Z1890,(R Z5469 u86 86),Z1890,Z1890⟩,⟨(R u102 Z2777 102),Z6833,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u78 Z498 78),Z3710,Z7768,(R u78 Z498 78)⟩,⟨Z1377,(R (R Z4803 u72 72) u86 86),Z1377,Z1377⟩,⟨Z2178,Z5723,Z2178,Z2178⟩,⟨Z2881,(R Z7144 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z3877,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R Z1516 u94 94),Z4927,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6298,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3075,Z7431,Z3075,Z3075⟩⟩,⟨⟨Z1063,Z4208,Z1063,Z1063⟩,⟨(R u16 Z1642 16),(R Z5216 u86 86),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2603 113),Z6634,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3277,Z7547,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z305,Z3547,Z7667,Z305⟩,⟨Z1221,Z4612,Z1221,Z1221⟩,⟨Z1996,Z5532,Z1996,Z1996⟩,⟨(R u127 Z2822 127),Z6856,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z559,Z3762,(R Z7786 u94 94),Z559⟩,⟨Z1413,(R Z4823 u72 72),Z1413,Z1413⟩,⟨(R u107 Z2229 107),Z5769,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z7206 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z936,(R Z4003 u72 72),Z936,Z936⟩,⟨Z1578,(R Z4962 u86 86),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z6386,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3115 45),(R Z7459 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1104,(R Z4314 u86 86),Z1104,Z1104⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5255,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2653 u20 20),Z6740,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨(R u127 Z3299 127),Z7571,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R Z7599 u94 94),(R u65 Z26 65)⟩,⟨Z1161,Z4402,Z1161,Z1161⟩,⟨Z1833,Z5303,Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R Z6797 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z3604,(R Z7701 u94 94),Z359⟩,⟨(R u90 Z1287 90),(R Z4734 u72 72),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2057,Z5584,Z2057,Z2057⟩,⟨Z2851,Z7068,Z2851,Z2851⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3820,Z7812,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1451 90),(R Z4863 u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2270 107),Z5844,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2988 90),Z7286,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4038 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1609,Z5010,Z1609,Z1609⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3184,(R Z7492 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,Z7622,(R u65 Z115 65)⟩,⟨Z1182,Z4516,Z1182,Z1182⟩,⟨Z1876,(R Z5449 u86 86),Z1876,Z1876⟩,⟨Z2749,Z6816,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z449 65),Z3641,Z7744,(R u65 Z449 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4773 u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2092,Z5691,Z2092,Z2092⟩,⟨Z2869,Z7102,Z2869,Z2869⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3859,Z7843,(R (R Z775 u80 80) u111 111)⟩,⟨Z1489,(R Z4890 u72 72),Z1489,Z1489⟩,⟨(R u45 Z2312 45),Z6006,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7418,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u84 Z1036 84),Z4096,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1630,Z5047,Z1630,Z1630⟩,⟨(R u113 Z2555 113),(R Z6578 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 Z3248 127),Z7527,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3505,Z7649,(R Z167 u20 20)⟩,⟨Z1199,Z4570,Z1199,Z1199⟩,⟨(R u109 Z1930 109),(R Z5489 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2803,Z6842,Z2803,Z2803⟩⟩,⟨⟨(R u43 Z519 43),Z3718,(R Z7772 u94 94),(R u43 Z519 43)⟩,⟨Z1388,(R (R Z4808 u72 72) u86 86),Z1388,Z1388⟩,⟨(R Z2202 u110 110),Z5743,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2885,Z7159,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3895 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1523,Z4932,Z1523,Z1523⟩,⟨(R u16 Z2455 16),(R Z6314 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3089,Z7445,Z3089,Z3089⟩⟩,⟨⟨Z1068,Z4218,Z1068,Z1068⟩,⟨Z1647,(R Z5220 u86 86),Z1647,Z1647⟩,⟨(R u113 Z2614 113),Z6658,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3281,Z7552,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z320,Z3557,Z7673,Z320⟩,⟨(R Z1226 u20 20),Z4660,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2018,Z5542,Z2018,Z2018⟩,⟨(R u127 Z2830 127),Z6863,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z579,Z3767,(R Z7790 u94 94),Z579⟩,⟨Z1432,(R Z4840 u72 72),Z1432,Z1432⟩,⟨(R u107 Z2234 107),Z5775,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z7218 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z960 u20 20),(R Z4008 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1586,Z4969,Z1586,Z1586⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3141 109),Z7465,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1113,(R Z4332 u86 86),Z1113,Z1113⟩,⟨Z1731,Z5265,Z1731,Z1731⟩,⟨(R u84 Z2663 84),Z6744,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3303,Z7575,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3355,(R Z7603 u94 94),(R u1 Z37 1)⟩,⟨Z1165,Z4414,Z1165,Z1165⟩,⟨Z1843,Z5308,Z1843,Z1843⟩,⟨(R u113 Z2712 113),Z6801,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z363,Z3613,Z7723,Z363⟩,⟨Z1306,(R Z4740 u72 72),Z1306,Z1306⟩,⟨Z2067,Z5659,Z2067,Z2067⟩,⟨Z2855,Z7074,Z2855,Z2855⟩⟩,⟨⟨(R u109 Z660 109),Z3827,Z7821,(R u109 Z660 109)⟩,⟨(R u90 Z1455 90),(R Z4869 u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2274 107),Z5860,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,Z7401,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4043 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u127 Z1613 127),Z5017,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2527 49),Z6490,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3195,Z7497,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z7626,(R u65 Z125 65)⟩,⟨Z1186,Z4534,Z1186,Z1186⟩,⟨Z1881,(R Z5457 u86 86),Z1881,Z1881⟩,⟨(R Z2759 u38 38),(R Z6820 u94 94),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R Z483 u26 26),Z3658,Z7753,(R Z483 u26 26)⟩,⟨Z1360,(R Z4778 u72 72),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5712,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,Z7112,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z784 16),Z3863,Z7848,(R u16 Z784 16)⟩,⟨Z1505,(R Z4895 u72 72),Z1505,Z1505⟩,⟨(R u109 Z2325 109),Z6022,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,Z7422,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z1040 84),Z4106,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1634,Z5052,Z1634,Z1634⟩,⟨Z2574,(R Z6587 u94 94),Z2574,Z2574⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7534 u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3521,(R Z7653 u94 94),(R u84 Z187 84)⟩,⟨Z1204,Z4578,Z1204,Z1204⟩,⟨(R u102 Z1975 102),(R Z5501 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2811 u63 63),(R Z6848 u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u107 Z545 107),Z3733,(R Z7776 u94 94),(R u107 Z545 107)⟩,⟨Z1399,(R Z4814 u72 72),Z1399,Z1399⟩,⟨(R Z2206 u110 110),Z5748,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2889,Z7166,Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3976 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1541 u26 26),(R Z4952 u86 86),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z6334,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3097,Z7451,Z3097,Z3097⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4232,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1669,Z5226,Z1669,Z1669⟩,⟨Z2628,Z6678,Z2628,Z2628⟩,⟨(R u127 Z3291 127),Z7560,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z325,Z3575,Z7677,Z325⟩,⟨Z1236,Z4680,Z1236,Z1236⟩,⟨Z2032,Z5548,Z2032,Z2032⟩,⟨Z2836,Z6869,Z2836,Z2836⟩⟩,⟨⟨Z599,Z3793,(R Z7794 u94 94),Z599⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z4847 u72 72),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5783,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2960,(R Z7229 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u84 Z969 84),(R Z4014 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1596 u63 63),Z4975,(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3150 109),Z7475,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1149,(R Z4350 u86 86),Z1149,Z1149⟩,⟨(R Z1756 u38 38),Z5271,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u84 Z2667 84),Z6758,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3308,Z7584,Z3308,Z3308⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40204 ok40204)
