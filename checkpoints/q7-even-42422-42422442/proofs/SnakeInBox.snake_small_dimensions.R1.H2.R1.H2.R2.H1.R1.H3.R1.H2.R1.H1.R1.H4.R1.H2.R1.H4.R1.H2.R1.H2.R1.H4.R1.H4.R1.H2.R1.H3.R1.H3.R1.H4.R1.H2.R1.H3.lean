import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s33584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 8560090981101837107236) (lf 57349)) (node (lf 88859811120685952419553314) (lf 1008922877850550356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595131529) (lf 927837185984806940) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 9372081019704308629600) (lf 16577798375) (lf 16577798375))) (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 8781496949281563050026) (lf 79790579942186610048679940)) (node (lf 61026184060943) (lf 783705503489703952) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523155985) (lf 1008893184392364062) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192058063) (lf 7674593206973476683784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842263877932630150) (lf 13086556184) (lf 9003083094431732973676) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 109955994845208) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728711) (lf 131955623100456) (lf 1728711) (lf 1728711)) (node (lf 2007273) (lf 8781397853597086302220) (lf 2007273) (lf 2007273))) (node (node (lf 10671546515) (lf 13086654504) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 918836583665713176) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 139654083887156) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 9445471637450629873684) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335431) (lf 3408183) (lf 9445588739837034741796) (lf 1335431)) (node (lf 57727649128485) (lf 837748699420622864) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 102258474139676) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1004406082137194534) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3244397) (lf 8781496952580097933360) (lf 1812062219)) (node (lf 131403519221927) (lf 954842291477315600) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353743) (lf 1080966175753977886) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372022478413690945710) (lf 7231970428395444469768) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 44531361882121) (lf 16107462680) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 954849988058529816) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 131953072717870) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 8781496932788888633356) (lf 17114816747) (lf 17114816747))) (node (node (lf 837756402512576650) (lf 918841538044854318) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564849) (lf 1008918473160097816) (lf 1564849) (lf 1564849)) (node (lf 876647) (lf 1135023662652096566) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 6936768486617095995412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8781442903887011250214) (lf 4630683653)) (node (lf 15906250923) (lf 918813493921284112) (lf 15906250923) (lf 15906250923)) (node (lf 121510062301325) (lf 1144016568389681180) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 1099000917242314812) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 8560145031993947045938) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 7822257235954015617040) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966672) (lf 9371954882630858309662) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464106941382832) (lf 5460875833932270125068) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114910844559501) (lf 102265520603164) (lf 114910844559501) (lf 114910844559501)) (node (lf 103916399648923) (lf 139646432772120) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056415) (lf 9298086850338686091310) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 9002749776382260445198) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581552427150) (lf 112163272884278) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125907840344261) (lf 138554572242968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1080987068354265146) (lf 1990819) (lf 1990819)) (node (lf 3293455) (lf 8781496937186935144468) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 8707718977986822127654) (lf 4765048839)) (node (lf 846773498378748044) (lf 8264852992934283558928) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100949364644900102929432590) (lf 131955220398108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 8559928836122088685576) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863667727) (lf 89619861569552) (lf 8781587031169715273788) (lf 43433863667727)) (node (lf 1974449) (lf 9371873810140984098832) (lf 1974449) (lf 1974449)) (node (lf 9003002018649834406084) (lf 1008908577555300392) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549861) (lf 6125057699778824273932) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 878297595452440606) (lf 29139004497941) (lf 29139004497941)) (node (lf 1423171021246464028) (lf 113254932578328) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 6241820701) (lf 1008908577555300404) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106334) (lf 8560136005003482988558) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 95660598951964) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 8265096220299510841420) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 7010609514903689986084) (lf 90119)) (node (lf 95668720124038) (lf 1135030262339436640) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107668906121) (lf 1135002771930857500) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 950373879711924232) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 3473761) (lf 6936777509209513541680) (lf 110510650499207)) (node (lf 34637770743823) (lf 7527055287578597376016) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750395977) (lf 783713200071098398) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191861423) (lf 7010528434717234380808) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 13086654488) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 123151744991256) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023647) (lf 1144037459110920232) (lf 2023647) (lf 2023647)) (node (lf 1908953) (lf 6567833600744187363340) (lf 1908953) (lf 1908953))) (node (node (lf 1677893641) (lf 123156241842216) (lf 1677893641) (lf 1677893641)) (node (lf 11732696719070564040734) (lf 131953878056984) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8657838169) (lf 1135009369000722486) (lf 8657838169) (lf 8657838169)) (node (lf 17249050849) (lf 7010510426915794632724) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3391803) (lf 9445795905419894161444) (lf 1597579)) (node (lf 10994520702000933650442) (lf 954842291477086224) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551661581) (lf 116553870131228) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 950363986925699122) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3211631) (lf 8781505959779352690736) (lf 9597722763)) (node (lf 105015105904807) (lf 1143993478645448720) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178579145) (lf 9298059819944828796958) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 8781496930589865377800) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 139648916504600) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1144001175226662936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843417) (lf 7527109347266800336942) (lf 1843417) (lf 1843417)) (node (lf 2072701) (lf 8781713105571002810380) (lf 2072701) (lf 2072701))) (node (node (lf 4093878285) (lf 131954482987054) (lf 4093878285) (lf 4093878285)) (node (lf 2105521) (lf 954876376337989656) (lf 2105521) (lf 2105521)) (node (lf 106994141370981130044981282) (lf 138554572242998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 8707655917696434176020) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 7010564480006927826982) (lf 11074084997)) (node (lf 12684976269) (lf 131951059238928) (lf 12684976269) (lf 12684976269)) (node (lf 130305886822541) (lf 1008916274136809500) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 1153044112770859068) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3441021) (lf 8560145037491505184828) (lf 9731940491)) (node (lf 1369121227842846736) (lf 9371783738148436525072) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1745107) (lf 837765192095219752) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 6567680478356856487948) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638247921714299016) (lf 113262784528412) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 138001528610987) (lf 900815587817930776) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 9371900848231422787630) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 8560036925811680657422) (lf 2089087) (lf 2089087))) (node (node (lf 6509813789) (lf 123156241842230) (lf 6509813789) (lf 6509813789)) (node (lf 7822338331541218279556) (lf 783713199668314140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1144046259230720058) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 8560145015501272629268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 8781713119864653971494) (lf 13355786375)) (node (lf 1062952877562298508) (lf 783705503087001616) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912858267791) (lf 131955623100444) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 7674512142180183867400) (lf 16980484301) (lf 16980484301))) (node (node (lf 87420906365067) (lf 89619861667856) (lf 9003056046445689634876) (lf 87420906365067)) (node (lf 32439284441139) (lf 1080987065535692816) (lf 32439284441139) (lf 32439284441139)) (node (lf 729159) (lf 1008916274136809512) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 7010501415318493364236) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 107212987351070) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548475) (lf 138546787024920) (lf 1548475) (lf 1548475)) (node (lf 15101305045) (lf 1135017065582231604) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 9445579720543152078862) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 927851487487967304) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 109955994943516) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1144046260438679628) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8781397866791225835556) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 8707709969688055742500) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 139654084452478) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262138234951729288) (lf 109955995041820) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 950349691261059092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900799099506311300) (lf 3228003) (lf 8707664940288851722288) (lf 900799099506311300)) (node (lf 61027123585063) (lf 1080959577744588816) (lf 61027123585063) (lf 61027123585063)) (node (lf 12396576851988690042896) (lf 1008893184392462366) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773452463) (lf 7010555456314998652936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898509) (lf 107214866432024) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661720085) (lf 86864103194648) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002143725928598) (lf 95661135921198) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615731) (lf 8781442889593360089100) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080612379) (lf 16107724840) (lf 2080612379) (lf 2080612379)) (node (lf 12819226783) (lf 927851479636181016) (lf 12819226783) (lf 12819226783)) (node (lf 1013431976714764496) (lf 1008918473160097846) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17248952545) (lf 8707610881700160389140) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3178813) (lf 9002776811174164250662) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1143993478645219344) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 139646432886812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1004410481660166204) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3342703) (lf 8781713125362212110384) (lf 11476787339)) (node (lf 131404458746027) (lf 927820693310455824) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178579089) (lf 1080977170870419486) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7674701293364533772296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 13086556188) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638710399019) (lf 102258474024984) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 9297996778346138517550) (lf 1007691) (lf 1007691)) (node (lf 70926889492541) (lf 7010429358823966933006) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080563215) (lf 13086670900) (lf 2080563215) (lf 2080563215)) (node (lf 1630403) (lf 1144027563506122776) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8265060181606887161914) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 7010564470111323176980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 7010609516003201613862) (lf 13221601413)) (node (lf 11879620749) (lf 6420178585559972954128) (lf 11879620749) (lf 11879620749)) (node (lf 8707854109071898132620) (lf 927853678659469340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441399517284) (lf 6936606350433440595976) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13758472325) (lf 3383707) (lf 7674728343549600366652) (lf 13758472325)) (node (lf 1369121227842846736) (lf 8265042144118633463824) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1744981) (lf 1008901980485435432) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 6124985642184786214924) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 123158389325852) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1008901980485435416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 1135039059170656302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634616894) (lf 6567833601843698991118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1946361873) (lf 138551552344118) (lf 1946361873) (lf 1946361873)) (node (lf 5302198343) (lf 900806791724777500) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9371864833728054919240) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 9445615752638705991700) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 6936768498711723900970) (lf 11208417415)) (node (lf 34637904994347) (lf 900799095143464976) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297862) (lf 1135030259721961500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182190) (lf 6936714436824497684488) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96217938927759) (lf 1008913528579162128) (lf 9445795918614033694780) (lf 96217938927759)) (node (lf 92487031319406406334308386) (lf 1144046256412147728) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974919) (lf 927853678659469352) (lf 974919) (lf 974919)) (node (lf 2023655) (lf 9002749775282748817420) (lf 2023655) (lf 2023655))) (node (node (lf 116558232961156) (lf 954870333990141982) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 112155286749208) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 131955220398132) (lf 16980353237) (lf 16980353237)) (node (lf 17249067261) (lf 6493992585651732906004) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348921001831055364) (lf 927853686511222860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877768) (lf 16106455068) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 1080987070099095636) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 7010555471708161441828) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8560145024297365651492) (lf 1335429)) (node (lf 26940786663433) (lf 79167521751056) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996939) (lf 123151745187868) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 1004406082002976804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 3309929) (lf 7231970450385677025328) (lf 1138699)) (node (lf 97318524510351) (lf 837748699420852240) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 1008893184392478750) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762366017710) (lf 6936777487219280986120) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473615) (lf 116559171977240) (lf 3288473615) (lf 3288473615)) (node (lf 11363464594523139899412) (lf 837756396002066456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973385241) (lf 131953072701486) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 7231970430594467725324) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671579275) (lf 95668450803758) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866543) (lf 1135017065582231576) (lf 140200551866543) (lf 140200551866543)) (node (lf 843877) (lf 1008919572671742006) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 6567806583544469602324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 7010555472807673069606) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 79168327090192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 954865381221548060) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 1062972120223285308) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3309941) (lf 8781496953679609561138) (lf 1155085)) (node (lf 131403384938639) (lf 1134986279256506384) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353681) (lf 1080980469405351966) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 8707800026287440527368) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114908697059465) (lf 4496719900) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178124558541550600218) (lf 116553870016536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 1080976072432517166) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 6936714440123032567822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014031999119) (lf 123156241842228) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 1144030862041055256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1080977172749467706) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 7010609506107596963860) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8707709970787567370278) (lf 1105927)) (node (lf 15906250893) (lf 7379409277394614468624) (lf 15906250893) (lf 15906250893)) (node (lf 61028331806735) (lf 1135019264605519900) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177963) (lf 6124958618387998687240) (lf 16175177963) (lf 16175177963))) (node (node (lf 43431850270727) (lf 3506559) (lf 9002893916859104002108) (lf 43431850270727)) (node (lf 16174686383) (lf 1080976070419251216) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 3624304680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676543674628493180980) (lf 7010429357724455305228) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 138551552344092) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 3624304664) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402717) (lf 116553870131252) (lf 8389402717) (lf 8389402717)) (node (lf 141304358985967) (lf 8707664921597154050062) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1297053187236364304) (lf 954870335869190202) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 13893165191) (lf 1008893184392282140) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 9298167929425630068808) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 9445804903823055896596) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 7010609518202224869418) (lf 22541666230281)) (node (lf 26941189316623) (lf 1008885487810969616) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 1144052852273938460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 6272640657369000624136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938911367) (lf 13086457880) (lf 8781587032269226901566) (lf 96217938911367)) (node (lf 133603213598867) (lf 95660598853656) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777875) (lf 1144026463994478632) (lf 1777875) (lf 1777875)) (node (lf 2023669) (lf 6936723446222775697420) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 1134996726899245086) (lf 2080579607) (lf 2080579607)) (node (lf 34638576082975) (lf 16106569752) (lf 34638576082975) (lf 34638576082975)) (node (lf 778319) (lf 131956428505140) (lf 778319) (lf 778319)) (node (lf 141304358904033) (lf 7674584206371291693076) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125355399856260) (lf 954876383787122766) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035269) (lf 95661135872028) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1144046260975550548) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 9445525689442251440164) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 8707664933691781955620) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1135023667417153620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 954858784151683100) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 1144052859924365436) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 9002857878166480322602) (lf 79791760605864921497911300)) (node (lf 34637770743847) (lf 783705503623921680) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412361) (lf 131951998861342) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058031) (lf 8560036922513145774088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581174410) (lf 95668450738200) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1089973376418857106) (lf 112155286536216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023635) (lf 1135023662652096552) (lf 2023635) (lf 2023635)) (node (lf 2007257) (lf 9002758782482003574796) (lf 2007257) (lf 2007257))) (node (node (lf 10671546503) (lf 107214866432040) (lf 10671546503) (lf 10671546503)) (node (lf 69823216607263) (lf 927843783054671896) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 1144052852273938484) (lf 2089183) (lf 2089183)) (node (lf 2105597) (lf 6494001592850987663380) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597575) (lf 3424567) (lf 8781532974780047196196) (lf 1597575)) (node (lf 57727112224777) (lf 900799095143333904) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 109955995058204) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 950362887279837232) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 3309933) (lf 9002857881465015205936) (lf 2885804043)) (node (lf 105015240155279) (lf 1008885487811067920) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085573265) (lf 9297996769550045495326) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 7674692286165279014920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288473613) (lf 16107724824) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1008893184392282136) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1135002771930923054) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 9002857861673805905932) (lf 17114816699) (lf 17114816699))) (node (node (lf 15944730714125) (lf 954870335063883822) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 131955086163992) (lf 2105535) (lf 2105535)) (node (lf 942183) (lf 131956428505142) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 7010555462912068419604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 9002803832771928522790) (lf 4630814725)) (node (lf 12684976293) (lf 927820693310242832) (lf 12684976293) (lf 12684976293)) (node (lf 130306155323533) (lf 918844280247222300) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 1153024867290472508) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797112474236461066) (lf 3375485) (lf 9445588747533616136242) (lf 9887797112474236461066)) (node (lf 8781505959783715651726) (lf 8264979093723850162192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906933904) (lf 1135039058096914462) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818463007429755056) (lf 6051171644292049518604) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114910844559497) (lf 107214866432028) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015911276715) (lf 95661001654296) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 8265096203806836424750) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 6494001589552452780046) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 113262784528438) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 139654083887128) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 9298167921729048674362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326223) (lf 9002857866071852417044) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 8781505954281794551846) (lf 9597689991)) (node (lf 1062952877965000868) (lf 1080950781651435536) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405666967755) (lf 1135020364117164060) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980517101) (lf 6124985639985762959368) (lf 16980517101) (lf 16980517101))) (node (node (lf 81604190059559036492267526) (lf 107212047613968) (lf 9445669817824467091516) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 8265096187314162008080) (lf 16174686353) (lf 16174686353)) (node (lf 8117540287063797563540) (lf 131953878057000) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 6493992581253686394892) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190542357) (lf 89620801290270) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656064114740) (lf 116553870114840) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8389369933) (lf 131953878057012) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 8707709957593427836942) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 1135014320964337722) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 3489988636) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1080980472492359756) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 7231871364596804927524) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 7231970443788607258660) (lf 155655)) (node (lf 126455515504802) (lf 1135030264486920288) (lf 126455515504802) (lf 126455515504802)) (node (lf 8560262142083443769540) (lf 1144009971319816220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1004417075240370184) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 3490145) (lf 7010564485504485965872) (lf 110510650499205)) (node (lf 61027123585067) (lf 7600842263873569800208) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 8264925058224903012382) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485263) (lf 7674611221371986198536) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 10939187224) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 16106356760) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 138554572242984) (lf 2023623) (lf 2023623)) (node (lf 1153056760913527000) (lf 6936768482219049484300) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5972893717) (lf 123158389325864) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 1135009369000722456) (lf 12819325103) (lf 12819325103)) (node (lf 8657838161) (lf 1008916274136809526) (lf 8657838161) (lf 8657838161)) (node (lf 17248952545) (lf 7231871355800711905300) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335443) (lf 3440955) (lf 9445831934216913190948) (lf 1335443)) (node (lf 10994736881380318601250) (lf 1008885487810838544) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59929625468941) (lf 123151745204252) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145161) (lf 950363987596787772) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 3244399) (lf 9445588746434104508464) (lf 11476770955)) (node (lf 96218744414351) (lf 837748699420868624) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724066449) (lf 9371846796239801221150) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074449) (lf 9002857859474782650376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 139651063988248) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503480342) (lf 95660598951960) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777865) (lf 7822257252446690033710) (lf 1777865) (lf 1777865)) (node (lf 70926889607277) (lf 9003074034455920082956) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 33537050976269) (lf 1135002774548742190) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750240579760) (lf 1008919572671741976) (lf 140750240579760) (lf 140750240579760)) (node (lf 1892581) (lf 139654083887158) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 8781442893991406600212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 8707664934791293583398) (lf 13221568645)) (node (lf 15906349227) (lf 1134986279256293392) (lf 15906349227) (lf 15906349227)) (node (lf 8707854109071898132676) (lf 131954817695772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 5239505895649074839560) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940485) (lf 3506557) (lf 8707718990081450033212) (lf 9731940485)) (node (lf 167129056133160) (lf 7527172381168909221904) (lf 167129056133160) (lf 167129056133160)) (node (lf 1728707) (lf 900815587817930792) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 6936615359831718608908) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845489248256140) (lf 116559171977244) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102816351084699) (lf 918829986595848216) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 1080987067548958766) (lf 2056395) (lf 2056395)) (node (lf 70927023792239) (lf 8707610878401625505806) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 2080579601) (lf 123158389325878) (lf 2080579601) (lf 2080579601)) (node (lf 8412634141899923931268) (lf 86864908501020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 8265060189303468556360) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 8707718968091217477652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 9003074048749571244070) (lf 10134610055)) (node (lf 1062952877964951692) (lf 79168327188496) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131405666967695) (lf 1135023662652096540) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167116) (lf 6125057697579801018376) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113809185431691) (lf 878297594512916496) (lf 9445777904215524180028) (lf 113809185431691)) (node (lf 32439150206995) (lf 9298167898639304491024) (lf 32439150206995) (lf 32439150206995)) (node (lf 974937) (lf 131954817695784) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 8560027917512914272268) (lf 8523800631) (lf 8523800631))) (node (node (lf 10000416900) (lf 878304192522305566) (lf 10000416900) (lf 10000416900)) (node (lf 16980091067) (lf 139646432870424) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 131955086164020) (lf 15101305037) (lf 15101305037)) (node (lf 2105473) (lf 7674701296663068655630) (lf 2105473) (lf 2105473))) (node (node (lf 55528894308389) (lf 954873085252239432) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874249) (lf 112155286634524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1080980472626577486) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 6936741473815424745508) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 8781496945983028166692) (lf 1106053)) (node (lf 26940786663461) (lf 1144052856904466556) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 112155286732828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 950362885400789012) (lf 1908841) (lf 1908841))) (node (node (lf 109960357789828) (lf 3178857) (lf 8781451916583824146480) (lf 109960357789828)) (node (lf 61026049777679) (lf 9297942718657935556624) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858317001) (lf 131951998959646) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407143362735) (lf 7674638242969750470664) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1140973577) (lf 109964249595928) (lf 1140973577) (lf 1140973577)) (node (lf 64325524299813) (lf 783713199668314136) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777753) (lf 837765192095268910) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 9445525676248111906828) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 138549404860456) (lf 3959660571) (lf 3959660571)) (node (lf 17114325167) (lf 954873077803057176) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 131955086164022) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 8781397857995132813332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3244349) (lf 9445498668943998795814) (lf 872488965)) (node (lf 12550791339) (lf 711647907975233552) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 900822184887795740) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 1044951124644003900) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 3482023) (lf 9003083061446384140336) (lf 13624270987)) (node (lf 131403384971407) (lf 954842291477331984) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353737) (lf 9298086841542593069086) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 9445588724443871952904) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316511015053) (lf 95668450738204) (lf 97316511015053) (lf 97316511015053)) (node (lf 33539064487979) (lf 109955994943512) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 1080973873409228846) (lf 1007643) (lf 1007643)) (node (lf 68727329366077) (lf 6125057700878335901710) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4228112399) (lf 107214866432052) (lf 4228112399) (lf 4228112399)) (node (lf 1663171) (lf 1008922871206674456) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1080976073237823546) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 8707664924895688933396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 7231970444888118886438) (lf 11074183301)) (node (lf 15906250917) (lf 711647909451644944) (lf 15906250917) (lf 15906250917)) (node (lf 8707854107422429315212) (lf 954875276826345500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194860933196) (lf 7231754255613330292744) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 918813498284261508) (lf 3408255) (lf 8560172059089269456956) (lf 918813498284261508)) (node (lf 167129056083984) (lf 1080973871395962896) (lf 167129056083984) (lf 167129056083984)) (node (lf 64327135043605) (lf 131953072652328) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 6493920523659648335884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 16107462684) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 131953072652312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1144046258425413678) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 6936768483318561112078) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6509797401) (lf 139651063988278) (lf 6509797401) (lf 6509797401)) (node (lf 13893181639) (lf 918821190502694940) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 1080977173688991816) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 9445777882225291624468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 7010555475006696325162) (lf 13356032135)) (node (lf 26941189349391) (lf 918813493921382416) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 1144037459110920220) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503516619794991923246) (lf 7674584199774221926408) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 113810124972175) (lf 131954482741264) (lf 9445804925813288452156) (lf 113810124972175)) (node (lf 92487031301390908245950482) (lf 9372080975723843518480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 581655) (lf 1008918473160097832) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 9445471633052583362572) (lf 17114783987) (lf 17114783987))) (node (node (lf 116558232961156) (lf 1008895937332641822) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576148527) (lf 113254932594712) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 1135020364117164084) (lf 16980353229) (lf 16980353229)) (node (lf 17249067249) (lf 6567779561946705330196) (lf 17249067249) (lf 17249067249))) (node (node (lf 88255274414891845003001860) (lf 131955087138892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 138546786926620) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9298167936022699835476) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 8560081973902582349860) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8707718976887310499876) (lf 1597573)) (node (lf 57727649128487) (lf 783705503086870544) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 16106553372) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059530792) (lf 801731998707499046) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1006739467) (lf 3342697) (lf 7674692308155511570480) (lf 1006739467)) (node (lf 131403519221931) (lf 900799095143563280) (lf 131403519221931) (lf 131403519221931)) (node (lf 123709085573321) (lf 7527109338470707314718) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855513644349823500462) (lf 7010564463514253410312) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398543) (lf 116561319460888) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363716799950764785684) (lf 900806791724777496) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288969) (lf 837765192095285294) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 7674692288364302270476) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550660251) (lf 107214061092910) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 1144024264971190296) (lf 140200551866527) (lf 140200551866527)) (node (lf 876645) (lf 131955220398134) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3326271) (lf 7231916401692590342182) (lf 2483134469)) (node (lf 11879669925) (lf 79168461307920) (lf 11879669925) (lf 11879669925)) (node (lf 121510062301381) (lf 1008908577555300380) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 1071972722408276028) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3252619) (lf 9002857882564526833714) (lf 42333143965709)) (node (lf 131404458745999) (lf 1143993478645465104) (lf 131404458745999) (lf 131404458745999)) (node (lf 8855446076609906966728) (lf 9298113863140357341214) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506789224625) (lf 8781587002582412951560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114910844559503) (lf 13086654492) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178115550791936065562) (lf 123151745089560) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810635) (lf 9298077843139431333934) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 7010501416418004992014) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 123158389325876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 131956428505112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8265096210403906191418) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 7231970434992514236436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 8781496947082539794470) (lf 1006706695)) (node (lf 12684927117) (lf 7526983229984559317008) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644900102929465414) (lf 1144026463994478620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 6493893499862860808200) (lf 16980484331) (lf 16980484331))) (node (node (lf 25840603766799) (lf 3539327) (lf 9445615774628938547260) (lf 25840603766799)) (node (lf 11879702673) (lf 9298077826646756917264) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726246480931749908) (lf 123151745187880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549875) (lf 8707529812508821061644) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 139648916504604) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 102258474123288) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321693) (lf 123151745204276) (lf 6510321693) (lf 6510321693)) (node (lf 141304358985919) (lf 7010609502809062080526) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1297089471254331408) (lf 1008908582051905594) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 15503777927) (lf 131951998779420) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 1144046260170244168) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 9445831925420820168724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 7231970447087142141994) (lf 40133852274697)) (node (lf 61026184060967) (lf 131951059337232) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 783713199668396062) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 6494001586253917896712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113811198828687) (lf 89620801110040) (lf 9445777905315035807806) (lf 113811198828687)) (node (lf 102266595197074) (lf 3489890328) (lf 102266595197074) (lf 102266595197074)) (node (lf 1777863) (lf 1008919572671741992) (lf 1777863) (lf 1777863)) (node (lf 2023657) (lf 7010510422517748121612) (lf 2023657) (lf 2023657))) (node (node (lf 3691192343) (lf 1135014319085289502) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705583) (lf 138546787041304) (lf 69823216705583) (lf 69823216705583)) (node (lf 1040479) (lf 1135030259721961524) (lf 1040479) (lf 1040479)) (node (lf 17249067249) (lf 8707601874500905631764) (lf 17249067249) (lf 17249067249))) (node (node (lf 1368103) (lf 1008919579315667022) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 837765192095219740) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 9372081013107238862932) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 6936777502612443775012) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 9002812838871671652388) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1144030866671910996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 1008901980485435420) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 846751502306869256) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 9445579735936314867754) (lf 79791760605869320014209030)) (node (lf 25841409253391) (lf 6862972500923845558288) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523123217) (lf 1134993975837786142) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 6494019600652427411464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600842271574581174406) (lf 107214061027352) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661834789) (lf 113254932381720) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728663) (lf 131956428505128) (lf 1728663) (lf 1728663)) (node (lf 2105577) (lf 9445480640251838119948) (lf 2105577) (lf 2105577))) (node (node (lf 86871553228934) (lf 109962102112296) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732412989545260630046) (lf 954865381221548056) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826975) (lf 1008908577555300406) (lf 1826975) (lf 1826975)) (node (lf 141304224686305) (lf 6567788569145960087572) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1204363) (lf 3522871) (lf 8781587017975575740452) (lf 1204363)) (node (lf 57727649128457) (lf 918813493921251344) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 112155286749212) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 1004406082808283184) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033287691) (lf 3342701) (lf 9445579739234849751088) (lf 5033287691)) (node (lf 131404458762415) (lf 131951059435536) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178595473) (lf 9371783745845017919518) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363565) (lf 8560136001704948105224) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5435957261) (lf 138549404860440) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 131951998779416) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777877) (lf 1144009971319881774) (lf 1777877) (lf 1777877)) (node (lf 16846315707) (lf 9445579719443640451084) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946329101) (lf 1008901984982138926) (lf 1946329101) (lf 1946329101)) (node (lf 1548465) (lf 1135019264605519896) (lf 1548465) (lf 1548465)) (node (lf 843843) (lf 1135030259721961526) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 7231916391796985692180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9445525690541763067942) (lf 9463472261)) (node (lf 11476967565) (lf 954842291477118992) (lf 11476967565) (lf 11476967565)) (node (lf 130306960629957) (lf 927851479636181020) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1153037515701092412) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 8781713126461723738162) (lf 9887797112474035109892)) (node (lf 8781505959783715618958) (lf 1080966174814453776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 1144046257351671838) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1990771) (lf 6124958620587021942796) (lf 1990771) (lf 1990771))) (node (node (lf 792713258540826760) (lf 109964249595932) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015911276699) (lf 95661135872024) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 1080980470479093806) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 6567788565847425204238) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080612377) (lf 116559171977270) (lf 2080612377) (lf 2080612377)) (node (lf 125908377247941) (lf 1144052852273938456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 9371954898024021098554) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 9445579723841686962196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 9002866883166711824422) (lf 10134560903)) (node (lf 1062946280492531852) (lf 9297870661063897497616) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858300559) (lf 1144027563506122780) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 6493920521460625080328) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370651179753903570950) (lf 734173610343907344) (lf 8707908141265799938108) (lf 81605370651179753903570950)) (node (lf 16174686353) (lf 9298113855443775946768) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406036) (lf 918844280247222312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 6567779557548658819084) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801155093) (lf 107212987334686) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900734477227950108) (lf 123151745187864) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6241755165) (lf 1135009369000722484) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099197104318) (lf 8781496933888400261134) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368227) (lf 1144021520219095098) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 3624206364) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 9298167931624653324364) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7674692301558441803812) (lf 155659)) (node (lf 1035923583015338118) (lf 1144037463741677664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 3624304668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 950362884863918092) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174032212100) (lf 3514795) (lf 7231925414389403238448) (lf 79174032212100)) (node (lf 61026049810447) (lf 7822203192758487072784) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 9297942726354516951070) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485231) (lf 6567833598545164107784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140973581) (lf 13086670872) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412517) (lf 138546786828312) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 139654083887144) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 7010555458514021908492) (lf 2056315) (lf 2056315))) (node (node (lf 10330573011789929414664) (lf 16107462696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325087) (lf 1144016568389681176) (lf 12819325087) (lf 12819325087)) (node (lf 106390194929471084095537232) (lf 131954817695798) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105585) (lf 7674593213570546450452) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3506491) (lf 6567806593440074252326) (lf 1597587)) (node (lf 10994736874783047434250) (lf 131951059206160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114947140) (lf 16106569756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 1004407183125233724) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3260783) (lf 8560226095687728234544) (lf 13624254603)) (node (lf 131403384971431) (lf 900799095143579664) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 1080976071358775326) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 9445579717244617195528) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44533509398537) (lf 89620801110044) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 3489988632) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 8264979110216524578862) (lf 1007709) (lf 1007709)) (node (lf 70926889558125) (lf 6051198666989325418510) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 1135014320159031342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 131955220398104) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8265042167208377647162) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 9445525680646158417940) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 8781451911086266007590) (lf 10000375941)) (node (lf 15906201741) (lf 1143993478645252112) (lf 15906201741) (lf 15906201741)) (node (lf 8117504253868195217548) (lf 1135017065582231580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 3539325) (lf 8781505966376422457404) (lf 112709673787525)) (node (lf 1369121227842846736) (lf 7600959357463881646096) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1990867) (lf 918829986595848232) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 7010402336126691033100) (lf 16846315699) (lf 16846315699))) (node (node (lf 936845489248256136) (lf 116561319460892) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7010609527555859234970) (lf 927837185984806936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 9298167915131978907694) (lf 1663131) (lf 1663131)) (node (lf 70927023726655) (lf 9445480641351349747726) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6509813785) (lf 16107724854) (lf 6509813785) (lf 6509813785)) (node (lf 8412670170696942895236) (lf 86865042718748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1080976074177347656) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 9002866873271107174420) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 9445795906519405789222) (lf 11208351879)) (node (lf 1433647) (lf 79168461406224) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 1144030862041055260) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 900827137522073616) (lf 8781713131959281877052) (lf 87420906365063)) (node (lf 63225878470707) (lf 9371954874934276915216) (lf 63225878470707) (lf 63225878470707)) (node (lf 680007) (lf 1135017065582231592) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 8707601870102859120652) (lf 2023667) (lf 2023667))) (node (node (lf 116558232961156) (lf 900827138461597726) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091067) (lf 102258474139672) (lf 16980091067) (lf 16980091067)) (node (lf 16980386013) (lf 1135019264605519924) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841377) (lf 8781587005880947834894) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10773132748219717271556) (lf 131954818703432) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99135754527527676485877828) (lf 113254932480028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 9298113889528636407886) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 6567833613938326896676) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 9002857874867945439268) (lf 1138821)) (node (lf 22542605918217) (lf 79166716444688) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 113254932578332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621353597059760200) (lf 1004406080929234964) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 109960827576454) (lf 3211625) (lf 9445534703238575964208) (lf 109960827576454)) (node (lf 97318524510375) (lf 9371729694952907980816) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085573325) (lf 1134993975837884446) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773255855) (lf 8560081958509419560968) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175854089) (lf 112163272884248) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299797) (lf 86864908501016) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288981) (lf 954858784151732270) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 7010564465713276665868) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 138551552344104) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 1008916274136809496) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 1135019264605519926) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195139) (lf 9002758786880050085908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 6567833615037838524454) (lf 2483101701)) (node (lf 12550758539) (lf 79167521783824) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 918836583665713180) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 1044957721713770556) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3228021) (lf 9445804919216218685488) (lf 11476885643)) (node (lf 105015105872015) (lf 1008885487811084304) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085524113) (lf 9371873817837565493278) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 7674728314962298044424) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 107214061027356) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576115755) (lf 112155286634520) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 9298059828740921819182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658419804) (lf 6493992582353198022670) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572064459407374) (lf 113262784528436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 131955623100440) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9298077849736501100602) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 9002812830075578630164) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 7674692302657953431590) (lf 13221666949)) (node (lf 12685025421) (lf 711647909585862672) (lf 12685025421) (lf 12685025421)) (node (lf 8707854109071898083468) (lf 1008918473160097820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 7674476113383164837896) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 3441023) (lf 8707746011679214305340) (lf 1171471)) (node (lf 1450159) (lf 9298059812248247402512) (lf 1450159) (lf 1450159)) (node (lf 102762974726248130400632900) (lf 1135002771930857512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798452) (lf 6567707499954620760076) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10134659219) (lf 16107724828) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1135002771930857496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 9372080992216517935150) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711701987074490430) (lf 7010555459613533536270) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6509797393) (lf 900827140340645946) (lf 6509797393) (lf 6509797393)) (node (lf 15503794375) (lf 927828389891653660) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1080980472223924296) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8781713109969049321492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3473751) (lf 6936777505910978658346) (lf 1122313)) (node (lf 61026184060971) (lf 927820693310341136) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 138554572242972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538449985582) (lf 8560027915313891016712) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 113811198713999) (lf 1144021517400522768) (lf 9445831947411052724284) (lf 113811198713999)) (node (lf 92487031319405306755432466) (lf 86863432089624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974871) (lf 131955086164008) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 6494001588452941152268) (lf 17114783975) (lf 17114783975))) (node (node (lf 14228299908) (lf 1008913529518686238) (lf 14228299908) (lf 14228299908)) (node (lf 34638576148511) (lf 116553870131224) (lf 34638576148511) (lf 34638576148511)) (node (lf 1135030266232471756) (lf 1008922871206674484) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249067233) (lf 6936714443421567451156) (lf 17249067233) (lf 17249067233))) (node (node (lf 10773348927598900822020) (lf 1135019269370642508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035271) (lf 139646432772124) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 9371954912317672259668) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 8707655926492527198244) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8781505953182282924068) (lf 1138823)) (node (lf 57727112241161) (lf 79168327057424) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 138546787024924) (lf 13893197963) (lf 13893197963)) (node (lf 1621353596925313064) (lf 801731999512805414) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1812045835) (lf 3178861) (lf 8560136023695180660784) (lf 1812045835)) (node (lf 105015240155303) (lf 918813493921480720) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595529) (lf 7822257243650597011486) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762365821102) (lf 7674647250169005228040) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1140957193) (lf 123156241842200) (lf 1140957193) (lf 1140957193)) (node (lf 11363716799950764670996) (lf 918821190502694936) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510288921) (lf 954858784151748654) (lf 6510288921) (lf 6510288921)) (node (lf 16980598971) (lf 8560136003903971360780) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 12550627475) (lf 12550627475)) (node (lf 1144019321196232862) (lf 927853678659469336) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 942181) (lf 1008922871206674486) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 9002776801278559600660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8560081975002093977638) (lf 4630618117)) (node (lf 12685025451) (lf 837748699420655632) (lf 12685025451) (lf 12685025451)) (node (lf 130306155323589) (lf 131953878056988) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1071979319478042684) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 9445579740334361378866) (lf 9887580933094851559428)) (node (lf 7010555477762724118670) (lf 7379535378184181071888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8265082710607389065360) (lf 1080987066475216926) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445818464107210014896) (lf 9002947931467330224136) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 97316510998665) (lf 10939187228) (lf 97316510998665) (lf 97316510998665)) (node (lf 105016045559987) (lf 16106455064) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 9371864819434403758126) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 8560027918612425900046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552459926) (lf 16107724852) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 1135030259721961496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1080980471284400186) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 8560136008302017871892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 9002857875967457067046) (lf 2617319431)) (node (lf 15906349221) (lf 7600770206279531741200) (lf 15906349221) (lf 15906349221)) (node (lf 100948774286038799349235726) (lf 954876376337989660) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 6936615357632695353352) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789811215) (lf 89619861536784) (lf 8560226102284798001212) (lf 43432789811215)) (node (lf 16174686383) (lf 1080977169930895376) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771093) (lf 16106553384) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 8781316788803793485836) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 139651063988252) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 109955995041816) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820749) (lf 138546787041332) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887615) (lf 7231970431693979353102) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 303139) (lf 1008913531397734458) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1134993975837704220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 9372081006510169096264) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 6494001601647080685604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 7674692304856976687146) (lf 40134926016521)) (node (lf 34637904994319) (lf 1134986279256391696) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 86864908582942) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 6936723444023752441864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6420178585566483398790) (lf 107212987154456) (lf 8781713133058793504830) (lf 6420178585566483398790)) (node (lf 133053390676130) (lf 3624108056) (lf 133053390676130) (lf 133053390676130)) (node (lf 2023641) (lf 131955220398120) (lf 2023641) (lf 2023641)) (node (lf 2105589) (lf 8560036924712169029644) (lf 2105589) (lf 2105589))) (node (node (lf 3691175955) (lf 1144021518340046878) (lf 3691175955) (lf 3691175955)) (node (lf 69823216705567) (lf 139646432886808) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 1144037459110920244) (lf 778271) (lf 778271)) (node (lf 17249067233) (lf 8781388850795878055956) (lf 17249067233) (lf 17249067233))) (node (node (lf 30239724216359) (lf 1135020368882270286) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906181) (lf 900815587817930780) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 1135039062526099552) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 7010564478907416199204) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 9445534696641506197540) (lf 548869)) (node (lf 88859811120685952352403462) (lf 131956429054048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 131953072652316) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1004406080123928584) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869320014209028) (lf 3440993) (lf 9445588743135569625130) (lf 79791760605869320014209028)) (node (lf 61026049810471) (lf 7379481334988652527632) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412305) (lf 1144001175226744862) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735727) (lf 6936741458422261956616) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574514024582) (lf 10939170840) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834773) (lf 116553869918232) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827015) (lf 1135030259721961512) (lf 1827015) (lf 1827015)) (node (lf 2105561) (lf 6936741460621285212172) (lf 2105561) (lf 2105561))) (node (node (lf 1677910037) (lf 113262784528424) (lf 1677910037) (lf 1677910037)) (node (lf 11732696719070832476190) (lf 1008908577555300376) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843297) (lf 131953878057014) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 6936723450620822208532) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3359035) (lf 8781713118765142343716) (lf 1335435)) (node (lf 1400875) (lf 927820693310210064) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 113254932594716) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 855781791305809970) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885902347) (lf 3162479) (lf 8707718983484380266544) (lf 2885902347)) (node (lf 131403519221903) (lf 1134986279256490000) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 1080973872335487006) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107217) (lf 8707709954294892953608) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398541) (lf 138551552344088) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503578662) (lf 1134993975837704216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 7379535394676855488558) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 8781505939988143390732) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878293) (lf 1008913530592428078) (lf 4093878293) (lf 4093878293)) (node (lf 2105533) (lf 1144026463994478616) (lf 2105533) (lf 2105533)) (node (lf 942187) (lf 1144037459110920246) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 8560081965106489327636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 6936777503711955402790) (lf 10000343173)) (node (lf 15906201765) (lf 1008885487810871312) (lf 15906201765) (lf 15906201765)) (node (lf 121509793800333) (lf 954873077803057180) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1153024867290570812) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9445831941913494585394) (lf 9887797112474236461060)) (node (lf 26941189333009) (lf 9297996761853464100880) (lf 26941189333009) (lf 26941189333009)) (node (lf 696403) (lf 9372080983420424912926) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 6493893502061884063756) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 112163272884252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015911211163) (lf 837765192095219736) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 9298113871936450363438) (lf 2056403) (lf 2056403)) (node (lf 9445872510601273245884) (lf 6936723447322287325198) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2080612369) (lf 116561319460918) (lf 2080612369) (lf 2080612369)) (node (lf 8412670172896167502018) (lf 86864103194652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1135039059975962682) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 7231979442191768993812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 9445588740936546369574) (lf 11208302727)) (node (lf 1062952877965000844) (lf 9371657637358869921808) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405666967751) (lf 1008922871206674460) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 6936642379230459625480) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 878288798419763216) (lf 8781695117560772362300) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 9371900831738748370960) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 954873077803057192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 6936714439023520940044) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801187861) (lf 89620801306654) (lf 46732801187861) (lf 46732801187861)) (node (lf 1423205656064065564) (lf 16106553368) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8389369885) (lf 131954817695796) (lf 8389369885) (lf 8389369885)) (node (lf 9445881518900173848766) (lf 9002857862773317533710) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 102258474024988) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 1135039061183922252) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 8707610890496253411364) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 8560136017098110894116) (lf 548883)) (node (lf 126455045701766) (lf 138554572824700) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560226109437932765320) (lf 102258474123292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 950362884998135822) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3162467) (lf 8560090987698906873904) (lf 900799099506311300)) (node (lf 34637770711055) (lf 8264925050528321617936) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750363153) (lf 837756396002246686) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 6936768480020026228744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854093) (lf 102265520603160) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 139646432673816) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023575) (lf 1144052852273938472) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 8707655913298387664908) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 16106676264) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 918844280247222296) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005191888) (lf 1135017065582231606) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2105569) (lf 8560036929110215540756) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 6936741474914936373286) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1134986279256260624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344237589254090412032012) (lf 138546787041308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 950367286131720252) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 3285391) (lf 8781695110963702595632) (lf 10403045515)) (node (lf 105015105904783) (lf 918813493921497104) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556881) (lf 9371864810638310735902) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7231979435594699227144) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 107212987154460) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399027) (lf 3624206360) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007699) (lf 1080966176827719726) (lf 1007699) (lf 1007699)) (node (lf 70926889558077) (lf 6493920524759159963662) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1135020364117164056) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1080973874214535226) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 6936777493816350752788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 9445534697741017825318) (lf 11074117765)) (node (lf 12685025445) (lf 711647908646338576) (lf 12685025445) (lf 12685025445)) (node (lf 8707800064226900869260) (lf 1144024264971190300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845590604) (lf 6493884492663606050824) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13758505101) (lf 3359103) (lf 9445588753031174275132) (lf 13758505101)) (node (lf 167129056133136) (lf 7822320286348798918672) (lf 167129056133136) (lf 167129056133136)) (node (lf 1728659) (lf 927837185984806952) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 6051198665889813790732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936845489248239752) (lf 123156241842204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9224227824150620029098) (lf 954858784151683096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 9371954891426951331886) (lf 2056347) (lf 2056347)) (node (lf 115457138711704186634747998) (lf 6936741461720796839950) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6509813777) (lf 138549404860470) (lf 6509813777) (lf 6509813777)) (node (lf 8412670172895966150788) (lf 837756396002066460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 9298077857433082495048) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 9002893894868871446548) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 6567833617236861780010) (lf 13355835527)) (node (lf 26941189349415) (lf 837748699420753936) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532684431) (lf 131956428505116) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 6567779555349635563528) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 9003074060844199149628) (lf 113809185431687)) (node (lf 92484965266054652776169490) (lf 1135039057157390352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679959) (lf 1144024264971190312) (lf 679959) (lf 679959)) (node (lf 2089207) (lf 8781388846397831544844) (lf 2089207) (lf 2089207))) (node (node (lf 14228299922) (lf 918841536971112478) (lf 14228299922) (lf 14228299922)) (node (lf 2072765) (lf 109955995058200) (lf 2072765) (lf 2072765)) (node (lf 14832804045) (lf 1008919572671742004) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 6125057704176870785044) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348927599102173218) (lf 1135017070347386952) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135164195684672269221896) (lf 123151745089564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 9298167932724164952142) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 6936768495413189017636) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 9445579732637779984420) (lf 1204357)) (node (lf 57727112241189) (lf 711647907975200784) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 116553870114844) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059760168) (lf 950362886474530852) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 109960827576452) (lf 3228009) (lf 7010609521500759752752) (lf 109960827576452)) (node (lf 105015240155307) (lf 79168461504528) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595533) (lf 1144001175226843166) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 9002803816279254106120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361898505) (lf 113262784528408) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 86865042718744) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 1008901980485484590) (lf 5973385289) (lf 5973385289)) (node (lf 17114833147) (lf 8707664920497642422284) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579283) (lf 139648916504616) (lf 10671579283) (lf 10671579283)) (node (lf 105015911243935) (lf 131954817695768) (lf 105015911243935) (lf 105015911243935)) (node (lf 1153045214564909264) (lf 1144026463994478646) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227907) (lf 9445480644649884631060) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 6936768496512700645414) (lf 4630585349)) (node (lf 15772115115) (lf 783705503086903312) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 927843783054671900) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 1062965523153518652) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3277173) (lf 7010609522600271380530) (lf 13624500363)) (node (lf 131404458746023) (lf 131951059451920) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178546321) (lf 8265096195010743402526) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 8560226073697495678984) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 97316511015049) (lf 10939170844) (lf 97316511015049) (lf 97316511015049)) (node (lf 94905178124558541550665754) (lf 113254932480024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 8265060175009817395246) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 6567779558648170446862) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031887) (lf 116561319460916) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 1135023662652096536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 8265069188806141919290) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 9445534687845413175316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 8560136018197622521894) (lf 13221798021)) (node (lf 15906349233) (lf 6862900443329807499280) (lf 15906349233) (lf 15906349233)) (node (lf 1695823) (lf 131955086163996) (lf 1695823) (lf 1695823)) (node (lf 1639378441399468108) (lf 9002641686692668473352) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 43431850270731) (lf 3473791) (lf 8781532987974186729532) (lf 43431850270731)) (node (lf 11879702673) (lf 7600977371862391160848) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 1144009971319816232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 6936642381429482881036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10403094675) (lf 138549404860444) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1144009971319816216) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 102258474139700) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 6936777490517815869454) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509764625) (lf 918841538850160698) (lf 6509764625) (lf 6509764625)) (node (lf 15503843527) (lf 954849988058529820) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 9298113886230101524552) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 9003074038853966594068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 7010564482205951082538) (lf 13745036271623)) (node (lf 34637904994343) (lf 954842291477217296) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 139654083887132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538181550126) (lf 8781388844198808289288) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 96217938911371) (lf 10938974232) (lf 8781532989073698357310) (lf 96217938911371)) (node (lf 92487031319406406267060242) (lf 2684583960) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 103367511432038938879508502) (lf 1135019264605519912) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896681) (lf 6567788564747913576460) (lf 16577896681) (lf 16577896681))) (node (node (lf 1237015) (lf 131954482855966) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 123151745204248) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 1135023662652096564) (lf 794719) (lf 794719)) (node (lf 2105599) (lf 7010501419716539875348) (lf 2105599) (lf 2105599))) (node (node (lf 15369281669) (lf 1144026468625399884) (lf 15369281669) (lf 15369281669)) (node (lf 128106595147913) (lf 95661001654300) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1135039061720793172) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 8781442902787499622436) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 9002866882067200196644) (lf 1204359)) (node (lf 26940786647049) (lf 79168461275152) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 139646432870428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145191) (lf 950362886608748582) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 3195245) (lf 8707709976285125509168) (lf 2885787659)) (node (lf 97318524477583) (lf 927820693310439440) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858284177) (lf 8264979101420431556638) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762097385646) (lf 7010609499510527197192) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 26939175837705) (lf 123158389325848) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638307680295) (lf 927828389891653656) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 1008901980485500974) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 8707709956493916209164) (lf 17114816755) (lf 17114816755))) (node (node (lf 12550627467) (lf 900827139535339566) (lf 12550627467) (lf 12550627467)) (node (lf 1564861) (lf 954875276826345496) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 131955623100470) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 6567833605142233874452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8707655927592038826022) (lf 2483200005)) (node (lf 11879669901) (lf 900799095143366672) (lf 11879669901) (lf 11879669901)) (node (lf 114912724033677) (lf 1135009369000722460) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1098994320172548156) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 7674701316454277955634) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 7600896307069098344464) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855378520966094717072) (lf 9298167906335885885470) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464107209818288) (lf 9445669789237164769288) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 114908697043081) (lf 13086670876) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916399648939) (lf 138546786926616) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 1080977171944161326) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 8781388847497343172622) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459918) (lf 138549404860468) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 1144037459110920216) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9298113878533520130106) (lf 1990851) (lf 1990851)) (node (lf 3260687) (lf 8707709960891962720276) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 9445579733737291612198) (lf 2617368583)) (node (lf 15906152589) (lf 7822131135164449013776) (lf 15906152589) (lf 15906152589)) (node (lf 100949364644900102929465358) (lf 1008919572671741980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7674485120582419595272) (lf 16175177957) (lf 16175177957))) (node (node (lf 43433863553039) (lf 107212047581200) (lf 8707800054874742849596) (lf 43433863553039)) (node (lf 1450129) (lf 9298086833846011674640) (lf 1450129) (lf 1450129)) (node (lf 134704470204565) (lf 123151745204264) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 9445399575458545303564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801122323) (lf 783715955963707422) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723570810909) (lf 112155286732824) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 918836583665713204) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 7674692289463813898254) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 319523) (lf 131954483085370) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1144001175226662940) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1080977173957427276) (lf 15638241477) (lf 15638241477)) (node (lf 3277089) (lf 6936723459416915230756) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40134926082057) (lf 3539291) (lf 8560136020396645777450) (lf 40134926082057)) (node (lf 61027123601455) (lf 1143993478645350416) (lf 61027123601455) (lf 61027123601455)) (node (lf 53331750412365) (lf 86865042800670) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 7010510420318724866056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600770206283894702214) (lf 10939072536) (lf 9445804926912800079934) (lf 7600770206283894702214)) (node (lf 133052920774802) (lf 102258473926680) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777815) (lf 1008922871206674472) (lf 1777815) (lf 1777815)) (node (lf 16443580633) (lf 8707610877302113878028) (lf 16443580633) (lf 16443580633))) (node (node (lf 3691241495) (lf 95668450738216) (lf 3691241495) (lf 3691241495)) (node (lf 69823216672815) (lf 900822184887795736) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843423) (lf 138554572242996) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 9002749779680795328532) (lf 17249050865) (lf 17249050865))) (node (node (lf 88858040197222780681601030) (lf 1008922875703066708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 918829986595848220) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 1144046261780856928) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 7231925407792333471780) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p33584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e0dc80fc8f33077c136820104060c7c02f8eb1055e397a3a3c6490aa11a9645d88a0888b457416844378232397a1b3c3af060311241e7425b888a10dc2a8424fa2a23af412d8ea30e8e00c4027805700a6395475a8e69049e1ccc75c85e704b63a8c8a88ebd0e8e005c018804f1caa015c75a80531cd2093c3978ebf0e663ae439481ab0f3e078c1b386c50d8e3a74180832d048e0d8474591310d490d9e12d8ea322a23af43a38031009e395402b8eb500a639a412787331d72134c0d5879f048e3a2c0f083671d3a054c199816905ea1f1445f881086cf454475e825b1d461d1c00b8031009e395402b8eb500a639a412787331d72091c8988e8b03c60bec19687b6849f06ac3cf824f1d260d9c2698833106a1e643cd87c70f6a05a400687928f471e8c3e846d98db205a489e88b8a303078c2f381f890631c1475b4747849e078c0fc85e10bce1d1c3c686c28e8f454475e825b1d463ae4399879f1afe1e0c3a0c7410a7a1d1a3c9c12301791a9604f81e1106220d43c9879b0ff21ed411680c50c5e18dc2108ebb0d4a19aa8bfc3af079d45f60398510a2d717fc31651698ca20b2c12ed177113d096e8a88ebd22923ad42ea825d0bce3ae412d8e5504863a2c898863503c2027c214916884bb454475e91491d6a17541d681e303f2090c12d825d0062014c74591311caa3ae473481e1013e18d421484d3045a0ef4420c7f9117e21028a8d15122d6090c751517b80da08328bcc7b122ef230440351738412082c00e85b5047145ae8a882450bd6091c0f181f91caa3ae43cf805700a63ad42278e69085206ac60951518bd6093c0f1915122d6099c02781f8a2d73a2c8a88eb90c6a44c40f0825b2292395475a809f085217448b4ce890459454674585eb03c609747519151065a0ccc74e913b002e07e2898ce8b049e3a4c8958273226201b472f515184be395412e8ea31d1607842f5879f03c607e400980531cd24544898ce8b049e3a4c0f1826d225609d4106860b1d751ede12f8e5504ba3a8c0298e6903c245443cfc1e322d244c419687b703f2005c8b58ebd0f3e44ec123825d1d3a3a2c1998ea2a2d7078c3db81f900a639a400b916922620cb418782fb1d391ede8b4913103c6179c3db8e8b22d6395412d8ea3066645cc74e516b8bce1edc745824f1d7217ac75e916b03ee17142d591491d6a0eb48b481e3007a027c2148653113a22843c987990ff2211411683bd04da44ac26884d3041a39a48bac01f02e545ce19682fd05f61b240ac8ebd062a39a23d0c7a1114945c645f87eca2d3078474582470f6f1e7c3db8ebca263078c89885e703f2097400b80531d4639a418a830722d23af28b6c7011d6d44c68a48eb5075a078c75c879f1d7a173c8b587b71d1645b40fc8031009e014c72a8e69013e10a48989133045d45b63cf8ebd0f6e3a2c8b58eb90b9e452475a81e30b5e45b472a825b1d460c2418a8e9d22df4414734516d813e10a4744822ea293078c02b9148a2d71e7c75e8eb90c6a3a2c3dbc1e304863a8c18483151d3a39a402981f90b5e44123cfceb903c617ac0fc80170062013c02b80531caa3ad4734879f0c6a45aa3cfceb90ba210a41d681e30ca6228445187990f3e21143db83bd02ce031404f916b9d16090c751830722d33a748b3c6c905fd44be89787eca2cb1e643f847df915e1f7a8b1c3b100de11bc30483dca2c318d4115515f859645763f688bf1009456e40491598f32225c30b5157813e08a28aac7ef22a723043fd51518356027c1b08229226620c28a7d1330f5d45361d780570bda0f2a8a5c3af00ae17b41e6513d8f3e1f2a899c8bf0ff111563f788c11025113e22a853b089d093e0f18253049e094411d8eb91d463954745913d22663ad48a4c5ed03f1451e06291459146450e44087b6a2831ecc89fc8bb108944ce1288e55007a094c75c84290ba20eb41278ea304763a2c89e809f0c6a07840f181f90b5e17ac75e87330caa227445087930f321fe4422822f077a0cb419984d31d3a44cc734513d813e18d40f081e3002e00c402b80531d6a39a41d685d1085206ac06287af0f661e4c3cc87f9108a08bc1de832d0666134c74e8ebd22771b241805139914244de45d87e4a26b174c01f81f4a267056418051318f5e21040628167077944be3c988930c2d3a463cc88910b513a2632987f9117e22723ecc1e100be0a14101410589ee1f6445e88728207040c00e81049d0b39cc75183111cd12b767448e8515b211f456e4e8995a637342408dd29d0b122c2428dde9cff01742f982029cf339fc73c8e8504ee3a2273fce911cfe09c473d4e91850609bc748512d8162190411c485191662142895ce811d2609bc7454e758436084c73a51178b02445a894c2ad2249449e1fe83f30a214496323869aa2471c9c39285c2882b0664017440f882a13ec2075121875e137c2f483ce8c8b19143218550a23f221430ec8c710c9186e30e85990c35447620b842ea23716041e9841b092611ca88cc71d04660db41a9511787a611da88ac3d30afe126c23951138e461d92253c57f094e15ac2c7469f8c8e08e234ec69f0b6a1a721a7c19306b20cda1a6c34f0a9e0d32888c6350ca1443e2f886370ce5443615c8210a217196c33385c2a213066c0de510785d20ca2198c1e105160cc4115510582b20bfa881c1dd03e1) (ReplayFast.packedGroup 6 0x57474e824f1ce607bc1868ebd061639a40ee81f10062010c1808eb51d724684890479983ba1f943f881f1000207fa1a5c5f322d90d16895815d1d3a093c73983050f323a2c1278e7303de0d143f08e5f117e0aec1a58eba800f001c2d4479982ba3a741588ebb0bf21e643f688bf0fc2057474e824f1ce607bc182912b873e3a8a0f7c24f1ce607740f681ef0062010c01f803b0ba6175c75a8e691caa3ae475e844922413a1616488b9a2ee1f8a45bc0b50aa120ce15287c51065211e0f4912a9067093c73981dd04da0a8c11680a31cbd0cc6136829506623a2a3e5c52b0a210d2e31b834a8e6718ec13447319d76397c36ac637051a028c11646cb853e18148bd434580be0a140ee86cb040616642d081ef068a0d82365c1dd0fda1fbc45f88c10fc21fec0f7859b06c11b1659d81d515ed137e51a83cf83a629e21b2c5ff0d310d86051828504590d2e14385f911710d062b484e48663093c73981dd066208a475d80a3054e397a12ac5a1040d08461d684290779057610886cb049e39cc12a8e5500760d0475c815d116a3af42eb84df065a077436a873303ea1f9445d88330e6109561a08eb9049e39cc0ae88b51d7a175c26f832d0422077412a823f1d463a2c36a87330c6a0d2c0fa87e10fca22fc45d87f9114220cc117865506ca026405184211cbe04cc069804d034e39a21a5c3411d72084411f8e8b0c6a057445a8ebd04aa3a8c39986d5049e39cc2eb84df065a07a40ee8003007e08bc73487fd220a22ec36283ce868b44cc3f04341849e39cc0ae88b51d7a175c26f832d042207a40ee87cb06c20d041a583451d463a2c75886d5108e3a140fa87e1117e1fe4114809f116d3a161278e73007622de12c8e54916b07a48b3484785120a0c45b8e5f00da3a023e5c15d0f8f07a436682fe8f3f2204423436189be084412b824106c11cc60d483648dab07a41278e7306261e7c17f43cf916a1b521b1d1710fc10d861d0835282bb093c73981591cd200fc26f82f902ba05440168017065a07747048e0b22623a8c74283631d72069c1b08ebd0bc61cc4394871d06ca20cc45d87e50f8e07d40b485d909a20f3a398c24f1ce600fc0ee86e70e02134475b81690b9a1f2c0fa88810fd10d861278e73007e07742eb81f50fca22ec419836086c7056412791311d0a3a8c73484df065a39cc0ee91350fca22ec41983631d7a1ccc0d3836486c7056412791311d0a39cc0ee8e69226a1f9445d88331d46137c19686fd1d7e1cc41b15131874a084245bc26d0506082474044df84221b2c108824f1ce607a417e86c91d7a0bec0ac8e69062e137a41acbcb15f61b5e0e68c188d970e9475146b780be081a26fc6c50b7616bc1278e7303ba175c01f81f50fce22bc45b87e511761ecc36a86d70e521cbc39984d31d7e3ae475a86b70cd6108422482411caa3a2c0d5833f813e0312108ce93049e39cc10882131d0207a41108eb70c0a083c0388073003e382470586cb05fd084674981e9106a466c19682111d160cfc107824f1ce616dc30586051d763adc2e6916e867f0cb4009801f00da44c472f86c923463af2108ce93106a466c108826d067e137c751421183d208448988208a2df07a41278e7303ba09d431b822b0ffa22ec3f281f1007e45ba898c1e9003e0bfa644c0a32339084619681e91c1616dc17c86c904223af4009807100da397c8d18e8b067e0d0c1a591311d62070c13e81b31911468e1278e730bae077413980a304521ff445d87e503de0c5c0b58e68a33f07a42da85bb0422007c181519b83d2467c8cd801f05f5467e0f485b705f9466e41a81e9041d0cc631b833089bf465c26f512b803a009410885b7060520d674981e91d0220d41368279225609ec13b8e5f1d763ac40588647068608e241ac24f1ce6077441a88bf0fc246540f88031007e39a40ac816aa32b093c8ca8e7289bf07a41278e7303ba0d5c8cd8ebd0d92467c75c85d309be07ba8cfc1e90d92093c73981dd060207b426fd1051d090c062f1824f1ce600c4021803f00763ad47348e55075e137c180519b83ba175c18981eea333026c08780bc906b3a0474981e923320bec17f86c91d7a093c73985d7065a1fe40ee919f1d160cfc751831303de1f8c3f288c11176201c41982c923363ae41268834a33f1fe43f6822b045216840048202a3370cb41278e7303ba4584745833f1d461ccc1b151998ff207a40ac8e692336467c17e86c923323af28d0c4210ca50f3e75a825b079d4666749824f1ce600fc0ee83170bae46628cfc32d049e39cc734803f03ba08ac745833f1d463a140f687e5117620cc0d38360a337093c73981591cd200fc3fc87ed1d023a4c0ee859b0b42080c004919b065a4674745833f1d0a46628cec1dd0451466e2cd824f1ce60564734803f1d2607a40ee82fd0d923af418b919983e6465e3f188c1100e0b2a8cac5d7232717348b68ebca32317348b6518f8a461442365c6cb231b1c24288518b8d4618b28c4c24f1ce60c348c3c7011d794616039820ea307183c2885151849e39cc185830d1cd23af489ec055224144c60f2824f1ce63a8c742830506263a7475e86c92209225e45d8896833f067c0ce802e917307843f687f9040600241164835824639523d8c8c10f611f463fe91650fb11f1631b8eba8f6f043c16447b584fe0b2a3cfc6c91d79)) (q (ReplayFast.packedGroup 6 0x132427244e1877e13823fdc4c909c11fe6446888a812f056417d4095812a004c04b42f78c4a0bda3f9c5ff0bb6462a3f8c68d0d22170a3f7c6790cfe170a3f6c19901d206ea3f2c83f10491f7646888ce8fab18ac36147cf8e3a1f162b986610e891e660cd858522120d440c082fe8f2b1bf41d547818af61bac1c087508b3f15fc29285690b3d1cc61b990c2865f15fc19746b787a6104a307c8c7118917be464843709b1169e4338737117a23222d1c2e90635167e3c785928b3b219422ac8c7109910de45e8866869723141a2c8c711a50cce43288c70f9d0cc639186ef0b061ddc1c78762865f14a412a43018bfe1d8217bc6ef0b06187c2e187210cf21d8217ac4c90dca19142e142f38db61b842e142f1911a1f72177c8c70fa909562b687810b2508c6387873683e3010c0f841ef8ade0efc27141eb8c8e1a620aec5c90c2d003e45a86c9005a170a005c1e50c1e4612003c6f123050016002800f1d26093c73980071d6e08840f787e31182201c13682ca800f00140058e810c0a07ac0078e9303ca0572002c1eb001e3a4c0028e8103ca001c302815d841e01b421b400782ba3a741278e73060a3a8c118800f1d2609b40ee8eb7044217341658809100a22ec45f87e50ff207c4001803b233a39541248e8a800b057474e824f1ce60c3475e8231001e3a4c0038eb104da077418f821304aa3adc2e685f30f32080445d87ed0fde228445f88c10fc2204c0f8800500860c0417b8eb51d72169c8d0915084ab05748c48e9c8017003c749824f1ce6084c0ae8e9d000e3ac418f823104da07740f787e1117e1fb440881ff00160bba0f5c231001e3a4c0038eb104da057474e824f1ce6077412a8e5f03d63a0415c82ab1d763a2c31b822b052f1fec4608257900e0b3a0f5c31f04260b2440488bb03d61e6212ac00f1d26001c758826d02ba3a741278e7303ba0954740831f0426017c164915d03fd09560ae8e9d049e39cc12a8ebf04ae22ec14b830d0dfa3af212bc2551d7e003c749826d049e39cc404825705910a5e0078e93049e39cc3f281ef04af088441842558462001c758826d02ba3a741278e7304ae0c3475e8255100a22fc3fc883719123a2c1568ebb0e9a06cc1c342578462003c74980071d6209b40ae8e9d049e39cc0ee82571d760ab474580a3233a1ff43fd88bb11821f9440a880704aa3af42eb86c703ea001417a425783ba1d341678809100a22ec45f87e5102a229c12b81f5000a0bd42d385a30ce1095e2cc859b0ce109560078e9304da093c73982c9044245b2118c00f1d26001c758826d02ba3a7419a832f1d163a8c11882ad05563aec72f82551caa05240878257074e0b3c75f86bf100a06cc3a68aa5117e0ba441b838884af3ac40ae8e9d066a3a2c197824b1d4509560038eb102ba3a7419a8e8b065e09247514231800e3ac40ae8e9d066a3a2c1978ea3001e3a4c136824f1ce60774740831f042608c472f82b31d7617e410087ed117e1f8412a82491ca909561278e730426057474e81dd007607bc0f8830d232508c60078e93049e39cc740821302ba3a740038eb1063e0cbc75183351d1609b40ee805f03fe1fb43f788bf11821f843ca81ef05d6092472a803b013607c42cf8010801f001c758826d02ba3a741278e7303ba095c75e830d0bae1b1c00783351d160a6414a829b1cbe3a0475d805f063e17e410387ed0fde22fc46087e110260bcc00281f4801f057474e82571d7a1b1c1278e730bae0c3413681dd1c12382c1998e8b04aa3a040f282a1053e0cc475d8e5f014608c43fe88bb102a224417a800f0b5217bc2f8820f1d6e01cc03886fb231909561998e8b02ba3a7412b8ebd0d8e093c739830d000e3ac413681dd063e0bc440b88af0fe61ffc12a8e5f054e3aec31b85f9052d0956051805f04aa08c2199c15d1d3a095c75e86c7049e39cc18680071d6209b40ee8299052a0a6c72f8e811d760c7c02f85f905e2115410341eb8b3a16640ee87f1102a08040f582f084af093c73983332322095a199c0071d6209b40ae8e9d049e39cc0ee85a106623a0418f83331d760a6c1538e8b1cbe0cd402f80a3040e1fbc46087fb04510cce31b86311d16090475c4331852a0a843e28e8a84af095c1988ebb05420d2c74043318be245b212bc2571d720ccc1988eba8667001c758826d02ba3a741278e7303ba0a6c15082a71d163a0472f8345063e017c3fe9165040d0cc612b8eb9000e3ac4136815d1d3a093c73981dd066623043fd83451d160a6414a8e5f1d02017c18f82070fe222ec4558330868b077419a91608667001c758826d11520cc637e8ebf0e9a19c212bc3010662095c751433182ba3a741278e73060a001c758832f04da07740fa87e1117e1fb43fc822b06623a2c7408299063e1adc72f4297840e00241184007852e001c7454297868a093c739829705523a4c1098e80800f0d141278e7303ba001c45d87fd10663a4c1098e81056e0ad43984007868a057474e824f1ce61f94448919506660a741528e811d76085c31b85f91d6e461c0ee830d0d8e001c0fa4333a32a20543f28345049e39cc74982211d6e057474e824f1ce607743808ebd061a1b1c0fa800505ea0ccc895434582ba3a741278e7303ba0d1474082a9056e0ad47458ebb1cbe18dc36a87fd100622ec41e87e5114a07bc1868ebd2322) (ReplayFast.packedGroup 6 0x48361e98470a4170acc8925209882e21d2903c051079148162f483cca4070f4446851c78aaa145424483b7238d03e61e685e508a103de07b80f9005d20fe036883ea4031dbc38b91ff8dde1d828fec6eb238547ee2f6917e9113217c44451f987a613028fbc17b031947d602883caa3e7143c0de51f1893a47528f7c55f02ca1b4c26c51ed8a96114a8f5c063011d47a61cd91e4a3cf007c0b551e58e461d8a3edc85f0fb5478e8ce8550a3c3012c022844ea3bf112c02883cc8a6314c43a751dd89ee21441f848b38a4222ca8edc6310b8e1864329887f112947660cd81c2a3af00940b5459d8b3a1352322c4f307dd11b6322846d083d47561e98472a3a7460c8e8d19d0e85473e1e8845ca39b012c1e451cb8a5247263c585969d033a0422d485790ae21a28e3c4d70c3a22142c651a98aba0edc8d484d6a38b060401751c38e1e1d428b9c5e90795459e881916191720b4a8abc41708b944d62ce83eea21b21bc4314e7f8c16083273ad137220538262ef83ca8e6f159c389835d0e6d234620b845a918f01541e548c18fd2450c06348bf812622f6023804b09c50f161e287fa9177178c2f2870b0a16102a459c5690b1d0bd636e82f491631bac8b342f78ee60bda007c1e9001d22be2c08e0883e317640f848a783ce45ca1b0c1df06c108462e88210913f086473a489b843a39fa447c1e122ad22360f091609103077489a41ff83be07fa41fc1e52219080e0ef8202840f077c103420183be0802116c1e1045908a60f08228845f0784117422b83c208aa1dcc3ad07710eee1d683ba877b0eb41de41f583ba07d222ec57908b9136626384d889ab131c26a44db898e136a2c6c5770b191d462bd8750836b15f40da47538af61d4a3a7c57b0e9d1d5e2bd875688c315e4230445b8af2116a22fc57908bd07ce0ee81f283db07740f6482f907e20ba40ec83f103921de4468876802322ec00847a991761ea2421c8c110851f8e46087e290ff230444f48579166215a438c8bd10e1206645e881890e7231c4394855918e215243ac8d110e9209e4688826907b20f4458487d907a226a424c83d10911f0644087c08f5722043d54839915e20e23e4c8af0f9116a645f85a890f722fc4534837917e20da3ddc8bf0f7516a644785a88a6b21fc29a487990f614d243bc87d0a6921d643b853490e721e429a44f790ea13da438c87309ed1e5e43884f680231e5c008420583be08128e0c6c902b60bfa270c5230ade13823aac57b0ea90c062c18300914b15fc4524e698f0a39a204bc1e9012d09562bf82548dab078436a517b83ca45ea896c1e7225944ee0f4913aa253182c89451138b06444a34fc1e70d3d07e60f181f8878f0ebc1e343cd875e0f32367c4cd0d9d083e0f2820e8b2b15fc2ca45918afe16422c7c57f0b1d08360f2820c84170794105420983ca0822271c4c909c5139e26484e6883f0ecc20f43c9875e0f221e5c3af079511ce2c084728b2f15fc2cb43dd87620f7211cc1e7047111d62c0847488e3160423844778b0211da23cc58108f11d862c187608ecb160c3b2430383d20c0a17fc1e905fd0bee0f482fa85fb07a417e510583d244120e0c585038106ee2c281ba837b16140de47638b061d8a3b3c5830ecd45be38b916e902f1bcc40b46cb83ca1b2a253c527094d164e2bf85270b2546fe2bf85290b25070e2c281c2a37b0f5428851bb883611428dcc62b0e1546de078819b072e06fe2c281bea36b011404651b380ea0632180c6f5060146c62c083d30a211fb62c287eca35f0fdc28845ef8da617ba8d3c57f0a561e2c8d348458ca61a9635288448bdf131c2b3835f0bdd232e43588ca88ab0f4488e83ef08aa21528d6c5e10c5917be39b81670bdd46ae0fe905ea35316741f651a78966165a8d2c0e901da00ba8d1c56b092a112a8cec71b0e32170a427c8bd109d466e2e182f30dda1c2a18cc21306311f5e41f87d6a30f15b48c34e698ada39a2467c8d10af6233c3a8519585d24222414c7150af60ddc3758750868b0d1441451938e2a0ddc1a74e698afe39a2409c58507a6127c409519190b2212a26bc4c709ad46362bf859289cb1494272518b90460caa3cec01111021e728c4c5db0b8521ae446886a90b3234442c51878f0a3a2a8b3c37f22cd39e603f8e78a30b1c2c40b82f689cb132427244e1899213820f7c4c903dd460e378861f0e1545de288870b0c560f728b7c5830ede1bbc3b144e58dc61392884c585221145b616390388eff1dfc3e2516783fa0caa8a8c49d222d44c61ad87369ce7160c3b88e72a25714f429f8350a24311ac0814ebf8afe1e447344ebd832a3aee1948eb9866e3ade4108eb5918e20a2758c4c7076e135274ec70f0f01207e468881e8d1b1a34749486f91a221bc27b4e938de61bd42e14e8b8afe12cc293858e9d03235c42fc8b310bd39ce38b87629cd312e42ca4e5fa0ee0e94137908a869f0ba41a74e55899a1542705c6050c593826252847690670dac4194c898b0a3222284c5090a1e32261c6910889cb15c427248c581ea446a1a0c4c9068122962b584af0b2122462a7874291170c4c80348678652208e45e882290cb1bc437685c290671c743a148318b060e543b1854f03792096390871f0b85205e266871f0d9d205614690a08ed3160c391839b0ed1204e0798472902313242b784e48fff))) (q (q (ReplayFast.packedGroup 6 0x31b29c9c1d3164d4e460e48bbca71f182c107538d838a2ef29c5ca33148e073450a5389880e02429c3d14f0da94e169b181f4a7071814107538180ce018c160537f834a46629bec60500ce083a9bdc63504594de60e68b0aa6ef182c105537580da08229b9cd530eda352a9b8c6310ca54dbe22c910e9c43386471282131c414db6033820ca6d7019c10453698a8214dc9414cfd8b02160c6868cd30cde33f29b3c10d01794d9663d8cd1039a2caa9b1d26101794d868a180bca6bf01749a6535d900e0b329adc289014608b2102c05d04094d661f58618a67b4cf4527535788864a329aac63704594d4e2f88618a6a3017c149934ca69f17fc2c085830c761a8c34b534d8bf2080a467c63704ea028c467534b8b02160c32385ff0d414d26058869ea68f020c9a2c7a910114d0e1018619268321f43fb533b88fe29ca99ac57f26764cc699a933117dd4cee2c2933b178d4cfe99e8c811622075c527533da67a07340e78a18a67b2cec0e58a78a66b071499a533b8afe1614640933983a62c4299bcaf7266b072459d5333978e4cc60e68af6a4cb00ec0f6432782ce4992192c32709ea0c92997c52b01254cb601e83b9228202fa995c035220501ce039806d08e54ca62e99323264f44e432952ad8be24ab2992c09f263d4ab62e692ad2645489e31d860b0d4e11ac91353238076440a990c3fb22994c7e31b8275119f0b34467822ca63b017c98e40c1859a45e4060531d8be64c6e13c9319859a457410153178b321684329531590921eb2989c09f04de08b293ec39124f94c463378752a61f0f44241845ca593011409892c89bbf4c3c6e684831bbd4c3e23f84891ba54c3631d866aa61704e4262530980ca4bda983c5250ae21b8c3fd51e38ae6478a982c4010bbe012c1e653038bb6178c38541578a36120c2c640af82ae02bc01748d78a3615642c644e991ae236442f87f908b613a42c65301847202ac13552ff8096177c20083caa5fb2f7c97dc1d316514be60e98b24a5bb0b541d5506f8ae215cc8bf502d83ce07940f492dd20ee40b413b906ea5bf17942f487409cdb39b4110821b044a39aa736ce6d0446085c73d4e6da5be39b297bc04701254bd665081c517114bce10b821b1fdd4bc659e92ef839a320a976c02100463a4a975c2ad04154ba65358be303aa336a973cbf903aa2a0a972d28516ed4b8e61681d316f14b860e481d514ad4b7e10e8fdca5bb4b74138828320694b76845826f20914b6e5fc81d3168920fe305883ea5b315a4290918ca5af074c49f52d583aa2bea969c7650ece1bd441252d183ae28e2967c5570b194b361ca91a4a5970144964c0a901a54b1e361846b0d794b16029805709c54b0e2dc85bd0d354b063fd92c10ffd05663ff87fb02b24b0602a816aa57f14f429f8352a57b14340c184732577107401741ef8a4607ba95cc52308254ade1bf8e80a56b013402884e29d0319bc1e884171d021d5a8d2d2a1234a105695081c1037e060c20a52b39d261d9a958c0a902011a3641287630d1a1d92957c5af05f94ab630c92ab90fa1faa954c38d075503a607880e90d3d4a9e0cd81be81df0f640778472a54b07345e552a3839e2852950c197030206f294fc76b07554a761848328a53748841dc52998302322294bc6690e894a565bd82e917154a4e30c80830f562262948c7230a121d8a73ac2d30ba639d4404528fa3260d14414528d88d61302945c0ab25130114069528785fe0d42942c1d103a62ad2941c6630e894a060b38fc2a38b060c8e2527f871a0da41d5527d81e206fa935c56b24d549de3be92769ce71c5c739527b82f605e45e65279872203c40e05277a3e6463493ac4fd09fe20c2939c3ab07261a6a8f9c53f0a7a0e548f99271872a1d8a570c57b0af22b82922c56b248949be29384b50b2d47762bc83d123b949b642884f69ce71d0c1cf8e72a4d712bc2ca52698a4e12cc2cb526787a244323edc0e10fb606d2932c6d31f99498e1bc8b449037136440d831aa4c344dc3d9525f9036168a92ec4ff2319496e331826aa2eb004c8ba5259802a00940b852578cc6098a201c40307ea144292ac6030c02144291fc55509b1431e2ee923ea05707840f8488ba056431c44590bca18f0c241869016a05740ac86390f48cc319842c652538b0a160c1ce524d96d2493464a5251876e135a465c8cb046132ee5db81cd1975493e3649104a49b072c553524b814609cc114524989421652863c305218d491e1c588db84660d4a435c3a723191f963f288da903721ac40d5245895a16522d1c35b0b45490e414837702f60ba4433c6eb10ce23528a9c17b1d6f0ba41bb86eb23263adc19448cfa2a6201a3a8c7a10ca51cde343876686971c3c1be873706961d42330c8cf110505d62b98661089505be0ba801702dd4906295862b08150f061e0865d089548fe2ed8740a47b0e548b7523b8e1e17ba3edc7db08c148e603391b4a46f0ecc2a852358d0a11c2919c3930d2a1d9a918c5ff104948be28781c2a45b20943b0522b8bc648a631d85c2a2631c4c898522785721a6a912c2a10d35488e8a083b8a44321243f5468b8d1e1a2c2e1521f8bca0f2a90ec3dd0a21486e0b38fc4a43303748e752178aba447442b84d4a42b1c4c43a52138da6059c1af8fc2a42305fc74e86eb10e22352907c5e9078d233619b882f1199) (ReplayFast.packedGroup 6 0x26c21480c0a947001c90e54a18dd60caaa4fc5790aae482239fc5710e2e1cfaa02d405174d118626484cd0dcd117e230845f09e214c29d7c0f3275e14ec29f84730a6714340dd41058a6614bc08281b4a0c70dfc0fe9062a93b1c8c3b0549b802e004c17f85b7041d526601985c70852525e1f483b8a92b028c114549386861a7aa48c5710dc620ca8e5c4b92395523e29487752319518631486231049503e010802701f90f163728525078922ee29588baa7b30dac3bf523f8a2a48fa928c51724a1467e09893d88c97192ca07484785520d0c423919f047145de8c191769d0311f474052b78dd64ada95ec181257948462bd921088ab11f422a4799a8c21e6239bc6ef0eee1cdaa46c6c90dcd522e31183d50815522632e86c2a90f182c34d529784ce46041304ce78e3a1e0c94b4a7794ee01ec673548584660b5c13354838e1e1ce23bfc71d0efd133e26784cd05fd35fe6c0876d1afd52062928810a7db127c9f6541b8c4e18842e15237899648da35ac6b5283551fe20d8474a8fb106c24b845095bf038456f520d8836124c9064e558b86448c72a547b87ae22baa3cc66d058150062ab9400a8ef205c3f7484f90ba213c1f7547582c61362a32c0b928c951ce00c802b02d51bce3798762a8e317948bf546f855e04c4130546da2ba07faa35c83d0fed45ce27191730ffd51a643f88a8a8cf0b5c0a25465828a053c06a847b08b90d063688340a8c708649af546183d2079c1a6545f8a7a1d8aa2ec66505c609aa1f7c3d108fa0fba2d3c06d041d157e2af85a6a857157ca15545b80c600baa2cc4b1029d515e0bc817f16f551566358c4d076e3162226cae515aa0edc56d40f981f2113288ac53b2229514e6a080dd15255146258844ea89f4514329544d8962052aa25c87710595126623847d18b9511e03680fca4934ad4069450ba4921a14250853b0a7a11c42858760a40711f49015445a2ca4d322c8c4950b21510e3389441907a1faaa1fc819063550f625b86c2a877227c5f843c78bca0f1aa1cc3d3093e4f6a8d4c3d1235150de293849b0b1d50d63448474a867192c20f543189024472941d0d108523c6a90cc48b082e48621a0c52106811e163c29282a823148495a9410a85f1ec43d352498ef24922a16c7791d1550ae0b285a6a853105c4395427893e445a276c41710b221d427688d0a84b197c2f58264a847013c9fd48cd919a44c2a10c007041d16d62d585b4a79716e41d885bd07664f2aa0fc0a9283b018c07e473787261cda59ccb3900fa28a28fdc05723f5506e3538760a833105c1e8941790e221e2a0ac05303f1504e104820b00e2001aa08c521068245cc8c7540f816e08e2a06c1e303ce0982704c3f91c11502e12092be8b6b16d4335540980fe3ab2a03c063011950165dc83b71735500e2f4805122fd16ee2d785bb0cd548562be9214a803105c23f866f09d21d529ffc47f259d4ff62d581f8a7f717ac0fc53f984660afa9fbc38f07554fd61c79112a7e70dc41d546598cb2170a9f8c6f30ecd4fbe16e83aaa3cb0e3c8f251f9882247e420753ed87a603aa9f5c47508f20f4c26253e989122b4a9f3c39322dd4f96009801501f94f8e1d884cb0a2131169ef847f18894f8606480cb005d4f7e23e848918bd4f7684c90a309a63e829edc413081a177c8bf53d980c6011404853d791a63ad419b4873898e1574439459d9296253401743ed927e24f401740878b3a0fb2042c0850002021a90ac195242925a64b38969005d25e64bc897b005d49760df81c10a7e49728eac49f23a94ebe251859109f613fc23993ad8a9a06ea928c55d24a139ce10d931c8ee31dc473951a98a2e46a245dc5db11754a461cd9290a48f0da492352eb8aaa4eba95dc60b25d547be28c91ee83e307740f84211807a08428c7c52127591bd623b847507b24aea379c6f50de620943f7876488db13248c7445b89060f4422d40b38aa202cc23653d58336161438e85730aa14c3e20b930ea7a71e2496c50ef8a3a146450050d9896211322d3c6d30b4e1362791d0d921de10a479151a3875e0ecc8d140f5876616f41d885b9094603d423953d18f1e4f3e294856b23194f3638a870f13c503d607a869908e14f2e34c8478a793153c3a24fe58cde26a274ace9511f2072c4714e95838a071c46f4e83924607144aa489f9cda3a5444f8fe5043e3a0a9e3c32f276f4edc9e2c1cd039223e20bac4b102e94f0e48f930183a225421a3c3470aa148d6980826293e3125c0ba49e988f649040ba89e793ce11fc24489e893cf27c424189e682eb0ebc1d98174a07b12947f9c3b3076248d274ace6d1d2a3fcc10a903ca4830ebc1d89240a783149427153bf83a623f29dec95d2777074c49553b982ca05844a6497592ea4ede48f81c512a14ed61c583aa883b3e7c7b982131f0903ae075841d08e54ece3b991fea7634c34335863d0ec14ebe28a858ca75b15a427153ab87324792321c5ff0c86170a720ce071c490d9e02885e506cd38c6341867d0b85385670a8e4109a638c29d4c013002a041a4d5c9ab135a170a9d3ca1703aa2bd2951c1c9039a4a8a9d2c1e903ce0d529d1c6cf0b854c6e02f931a9137077c44d53a180ce02329cfd2ab0c2d4e7622c8baca737181410553998f561fa29cbc7bb01cd150e2a1854111b5381e703821f1c314e566148c3906ee)) (q (ReplayFast.packedGroup 6 0xe4416d82bca97f0dfca5f555f83261c541ac93d6aabb1474330555b871a4a9a3bcc6eb0ef220a2aacc37f2801555e12a84ff19111de63f291068a171de4285510782f6441aaaac3632655554e24d9520aaa31e3c93751c9894247226bbc3ef00ea35da89ac5610a3e44d4616554f8e1e5536375837f1d01552e08583eea94745f4a5140878a2e0edc23e83d1010d55268c98167105610dc9285547880e13121a2c6eb0e2a464c1a28756aa6705fca99522b8d8648ac360554582f622c2aa1d13903e1525e01b9496a913189ca4453e3804600b40c293e2a4bf1b4c92f52318dde2ce49188762aa8314f4a47553f8d565422a9ed0371ea60a148384455876e1152a9dc58326ee504ca9cc54723fd54a60fe9528aa5707f4a955537856e4dda8e9c05507912b9e98386e30ae24b7c8e943518e3a0e340cd836b06a60d4464483ab23822b9aa9ad2a105f64122a99c2e9032a0d6c75d53b586d64ed275cceb9064954c60e081bf0a1e153c938552f84164dd410485b900261052a95c2e92a530dcc82453b585ba4ed2a32c1d114514d0e0bb927886670ccc0c64ebd85d23af29a0c66f1b19497e0b2925f23dd4b8e36e87eea44305946c64e09887e38228c2c5df23e939fe1508e7e9b5717cc10e861926821f623e1c5f908b2039c339883d0f8536a643d867280cb01940464da3842e17cc02f93429b3f0a84106464f8d4a193a36cc5f3225d1b1e025921e8083134c02081530d8e0c3c36c4d9b8da205621ddc5d90776364e91081f09b1b54bc9284d8783a22d926bbc3d1082e519488e4d218dde4612298c5550ab235da22dc1570cde220c42c87dd0a62116a616c16309ad2de655b92e3065e368a55bcb79185a54a4300856b1b2614fc29e8c2d16f254ac6cf8163098e36a42b38ab72a6236ac2bd870f0f1e49bca848d8d094649446cd8863082e216443a9203032619bc6c392471a4154c66168b7902c62adc3ba91ff24de54243368d8d094649446cd952f90c62164901552b8b3e54aaa96c0f1234a4ad445e8144aa5730b45bc952983a6368aa93c19b0aa151d62b09474aa4b01140479523803a034a55bcc2d16f2074455b55218a521e3c2cb551f8cde1d5aa18c565017650c2a8ec6ef0eea47a2a8dc34d06a606760ce88b4aa331a6ca8bc5ab0bfe1b9c385457d8aae11fc2be551586f619bc38a8756882714ac2095513887e4b2aa88c46b0d39543e2f59414a8bf1bbca2f948ea92f172ca4b54e18bf218dc14394e08a0f45c489987d90b420d82280c50709f61434280925507ee18b2a86d07f20ae0a147b0512fa25e080aa85c5db0cd554262948596aa0f43cc842828720bd54163b68a4ca20b133c88286cd0aa1540e07b82af2541540603682ab041153fe0108027020153f68a080c4a9f7044c0868e4ea9f30fa499654f7813604348df538588524cb28dfc5d32709396e72d811d1d8d18063c791be879b180492a91270a4a0f32a7ad41320bd53ce64581c516a12b9e12083a90e812b961c7916e840b00d4102836322052b8e0238ab3826e501a550c5d326452a3613d8672948b21643ee88d109e21d3a2c8c56b0b2128a65228a2894bf011c0b94a4595c62a8452285290f1e2b041988ae7065e4634572853d0a7e0d7ca798a5f071a2acc514816f02c22b041b492471f720dfc54654f3a9e629123edc3d10fb54fbe1c893eea9e7071451454eb8f224912571cae303a62912560ca2929d62acc5148aa1158229140e9915315c649dc57353d785d24f5c41454f1873e0e9c1d290aaa6230e84867457d8cde105c2749310820b15f41e880e1020a3a02a77c2f70e3e4eca466c71305d20d6c46654ed8e3a0db43a254eb94be0714522549f88fe4b3ca4f8882a9d30b2c404916526a11f463e8836096731bbc3b34acf855618148bd4a77967229dc03f8079159d2ce659c8b92a6b718d49ad50bb88460f941dc449188b21242802c4ff06213fee31a822e9ee7199422743118016083c038851086130c5c4404307860e0c240d281a71df2084c7854307860e3b3c0d48f74860f0c1c0d48fa104263e1a183ced304263b42182c30706220c3418983051f690c260d281a71dcd0c1e1848307202a0c3c7fd4307860e0c5480243099ee63dd41848f7e861b0c447d7830d1f850c4618b8311061642eaa73c01d002a0232a72c409012907ce2eb8317007e07ca9ccc0372732020aa71c0a30daa039c3e088008fef1fdc40194e18406002411654df8a9e070aa6ec4b50a4e163aa6dc76b105153661748ebaa9af018c9584197832e06ea9d7c4a3275d47e6a6791f90989401ea6b94d91f020c1c80354d986220c147db54d7a02e3f1418590bca9ab3ab41f490daa9a70f5420854d18bd247d2a67c52b0a521312a66c01529994a063699280a99b02c494b54cb82fe3adaa64c1c918fd25a64b481c907d9411e1cf9046a7334e640f854c792aa07244bb54c5a29207e42f08410a98702c411c54c1a302099aa5fd021074a433aa5ec1fd20cd52ee0798c14a1f71ddc3778830a04342ac833821b0432084c87d8eb3204252e602494b78bc207e2a5ac1fd19b552ce36482fca963016c019810b010548be2e385f326b102ce059922ea95f4f1c4bb445f90b21f7422f54ad8efa4b621ecc47108ea0f6407e54aba7821b9aa54c2212645529e02f82790405529603380928183) (q (ReplayFast.packedGroup 6 0x240446f890511fa49e40bb88f9121a3adc4844981886e4eda480c74902e216f42dc826d0d422604337826d065a16fc01685b900460c0c486820d1202271c826490183fa24024e3c2e9121123f621b93b711f926060b88437130205ec96b89ca9303006c0168029004626044e581d307d926061bd86eb2a2a23544119107116226024dec8f11347237c4c3c1d311c525e63bb8b3890f321e44a885670ac227ea4b4c01b005a00a4011896890f315644f744378a5205c400d802d0052008c72b878f130e39a4741843712e21674a90927704aa11ec6bb8a050c02271c29f81d1145249bc93e89eb256e268a21bce690aba131c0b88e571d06105c3c785290af2006c016802900460954a8489bd125e25e40c981630e2621e421b81d124a2239c25a896c937b05c472b878f2a1211ec29482551cd23a0c00d802d075e00a401192771aee26f41f6895d06ee25548e58d4911c6023c4a283b700f64adc18c8eae937b14a412a92771aee157426384170af2064c0b18879086e494474b8a0f23de26f274bd1cb1a9207444764e83882e261c2948579123623e447e84c70aba064c93b82551aee24ac486853506ee20bc1a789089cd339a49e889149cd339a49e8894703a223ba734c529114a472c4f94e579a7e3a52726d1cb145110b62b184c7076e145c90a885310c610b439684d49aef1c543898a129aab11ec920892293df156c2aa89f8909f0edc28c8d8d2406062442749e982e2120c23d89e9248227ba6a9c2e91f5d352625992409a6b01e475649fd896e49024fdc3af14164c1c50049f9875e006c01680290046167498389589387130c00249b580f611724c3c3af003600b40b5918e92931c7448bc585033648da0b8c9c3136a34d44fc801b0b7e00b42dc85b10046245c0b881650a3225244fe86e70da647bc43687a3130e083c0fc91f71f2a08547bf4949922e0cbc4a489fa9a7f472c7414d398eda4a3a69ac59f13f6245c4a4c1d3129134ce066808b8116053a698c6310ba6194489c932a9a5714fc9e446778e3a34aa33ac6750b4219da695d12b0e8934a62b5858e8cb3197c32c4d27853e45ea691c56d0b1d347641e88028f8718c43e14d1b8a521dd43854cc98bd652325a6c63526251de60eb8a28863301bc18c83910ef22a42545c03d01891de65a981d1180d01be037838d072233245a38319071a0e440378a850ef21e449348d2700fa4b6469592451a52346c0bd8a8b0667145c19992509517058c5fd406f8ef201bc0d5c4a12a4101be3bc806f0a7e1802037c7790f2249a418c8391073e4b64922839500de06ec27f817704aa05bc0d5485fa96e1e5e9fd870a835706ac04a8797168a2d5c57c8eb716851e5e3cb851910be34c4545835b169705947334b499d1e2b8608c8e5c95172fdc0e88b4280df1de4037851388f65482037c1b90ef21e44934831907220e7c1d09245072a161403781a781525332037c0d5020201bc96c8013012a45d406981ab034e144c42f8a8b03a22d245a58b4f08ba2d32545cbfd17fe300c22e8c00862b2ff45ff83b71805069e8c685390a221be40d341ab999629dc50d851910bd069e0d38ae1062a3aac74b81ab15152b867338e6503522a2a18ac3151d1e0694545c123146d0c560d5831517ed069e72b8e511c9a0c540d38bf688bb0f441db841707de464422e4a8987a249b41f7485f95062a5451b8a1b14522a1c5448ae1151605ec38a86eb0326131c2b094188f2f34743cb885f1805332e6918b2b00f6332a698cc0903a22d52691c07900fa2d2255bcd1f2ada353a3bcc779156e0e4457c839106322adc68ac1d7146d2b9e369881a956f0c641c881d303aa286a3bcc39116a20e341c88d2d1a3e345c1ca95691a9d0c661c68391072a0c6457387791a3e34b4ab58d4e8ef31de43948ae707220e549d78ab702f6472c6a98d3f0af61bac2cf878f1a8a301c937926b098e14640b18d331a72499c9284ab7a3962ada616c57909ed217e8a98d148f2f167c6a4477986320e441ca87791a9e35547348d528ef32b9c18c838d07221de468f956b1a5913de23e83d1098e15741db879710de13dc42a884b10be35da3bcc7790ed615ec5738391275e4b64937926b065e348c6a08d471a6a34ec0bd86eb098e14642ae83d1076e1e5c30e8c2d18111de618c838d07221de4696832f1a611de6573831907220dc43bc91cb065e35423bccd1f0ef2345a573c39106322d448e58b5286330e341c8839506e24b6c18c8ae715f20e541c8838d25b60dc418c8ae718160e541c8838d25b60dc418c8ae717ee4b6c18c876d06e20e541c8838d2af22b9e0e98b4716ae2d0c3b6955e86334b6c1c68391072a0dc4abb8b4716ae2d545a182e92af6464c1ac955f10561dac40c882316a60e7c1728b4312062414573816f169e2cac192816706323e82abdc39115f255de1c881d317ee0e541c881d318160e441c692db2aee074c1b895798ef22feaabbc1d32aed2b9e2928ae6aaef0e7c3b5957725b60e341c8839506e22fdc6048c0b17f61bac38a9107180e208c46a87570cda198c3a087010d7955de1c882e5180d55d65a381d317f54b6e1c892daaae720ac21b84d8aae3199435f52afa55e07e2ab7c1932326105ca25556d96a255ae68b9569a2a63012ab3ce7104323f7aab2c5150cc1558e7e281891d5955860f381e501e2) (ReplayFast.packedGroup 6 0x2f8c0fe8c0c85b70e3407992a6836314542f7417584da082ca94417385b60eaa0b6c56d0e3a0db43c2408790de05dc0de406f875e006c2df802d0b62021c037816d125e05d4a758d4912de25b4197897b0b3e25c41db896502e61b9c36981671f9d068e901885b10aa159420b8579076e363443981a3085d05d60b6808712ed05c617f912a82db3a5469f806f80de021c4ba408f925624444de8922810f05d40d8808711e6021c4aa81d11245021e6a494eb060605c400d802d0052008ca90859f08f6021c4718943128e25142ce955b0a2e03544da88f8810f167c00d94eb1a9206bc1818171005a008c04389d713aa276428b8911011e05b421b40878c02154ca90847b0b3e14a412a878b1a9253ac0b885bf0b621424373870b0c26117c48a8913124e246c48486d3010d117e22f816102c626da22fc1d111de23b48d48a28836305d4037891f260223c20bac06f060605c42de85b9004605d44ee819b071a0cc493e8a0d1396269c350820d0cde418c4c5417582ea472c93b8a1082eb14a445291cb060605c42de85b90e921a5c4f991cb02ea46dc4ef4175a396144c7f289a913be0cbc8e59551139a0ebc1bf89ed256e1c3438789170ad20e3450183b721ed01be46f81b100de05d422f8a11236e1da222fc9bd277905d6181801b0046279448883950eee2ce4a9880e901e220fc4c1899d258627f417289d5012639e2037c17511be06c4296845f02e20c0c27b874908fe0ebc00d85bd005a16e403784e9279a4c1c3c189d9136613c44ea89fd128605cc34b89ea80df161426585b90cda19bc4ef899d00de0b940789279058a14be287900489ef15e41d7876d13be278c4fe82e5260e27544ec89b30a3613c4337874b133a4d0c27b44f19b1a059c4a1445f8e9205d446f81b10a5a05c422f876b09e214bc1a889d089e31db43b5819b0cde49f4278452f8eda16f42dc876b0e92008c8db86a1041a13c41c6835120c62652278c3511359117e2be86eb0ab2117c23f85570af221c428e817b0b1a1984441852f10de0f448db84f090e3156422f88790a360f4423f85570af216343308883110e14bc42c930f10e203540bb91d9072e241243cc92313fa244a2bec45f236e266a2acc37108be11fc2ab91b7254e241406a851d0b1a220c42c930f09e321e44cf445f88fe19bc278940106e20dfc95380d508be220c9ff851d121913c623f855709d613c42c6888911a114b6181817113ae15648db89c10ed226844fb866f06fe1bac2be852d0eaa23643fc858d0a3a24522bec76b0eda0d444fa455993ce27f44f9452d8b0e154c2968559129215f20d8d4c713de05c4181817511be27f44f3896b0392250c0e4874f12ba27f40e48945128e146c1e881c90af24f1c4e9897d1106216498781b112d21f7437587810a5e21ba4bec51b259e235c4fa496b93fa0c0c0b8866d12d64f144b7896d0aae480c42c888302ae1dac2de85b906621a844be93b50eda25ea4b5c96b0392250a3a7c6ef0ee65272274c557082e13a4522874f110613ac2c649a38a56104246fc8df134505d646f81751345237e0eb88de91fb1e349f74175860605d44a1830302ea074c488487993fa26a20bac33102ea161c0b8801b005a00a40118879138e27ec47e895d07da0e043758a010e1e270a500d3c712b127ee0e489c7938e27be9df892e93d7059c7ec49e98ade4f020bac76b13d205d437793aa82eb271ca63817513a64eec3b681c912f527a64e383310b7a16e435089e9142225f40ba81c913a527a63b689e902ea52ba4f4c0290046041c0b885bd0b7e16e42d8897b1356283c070866f096227a47b649c782e20ecc2de84cb0b724f548db87690d42271c4e981d3124e1db449549d392b21db44ae49d193a21db44e949c7a36e0ecc26593d5138e27ac0e9890c93d70ecc26593d5236e271c9dd89eb03a624124f5c6eb0b0e21e41bf866f08b6074c489838d1aaa12ac87c49c78b0e21e400d802d0052008c4ac88fd12ba0fb449a86eb0e1e0dfc4e1d55d11f11da637789bd25861da24dec6ef0ee647a24c3c3af076615bc86c44e38ae20ebc00d802d02d6138a47ac1d5145110de3c892d9086e006c01480d3075e00b401188f5128a167447183b708fa01ec729810d08b923d63c892d9075e074447388ed158249dc1db884f02c623d47e8866f0e9a01bc7e3457d941627d42be8a12886f0ebc1d98436930312c40678f72886f15ac25686650895107639b89c285730ae40804303886e0c0c9e18303083a237e0ea88f8883b075c181c43711be0c0c4958a0d03a62572181c303083a24ea480c01b005a05ac480441d8606242421b830303a626ea181c437137a21e4196801b0b7e00b4181816b120226049dc90ef083a272c500895105d20d6440d8faf073e1b4c8b78a0a930300b419685bf0606006c0b589010b7a00a42dc8023121a246c47c82e902ce248c39b82e5047208344828f9f1f3209bc7c2441d805a006c0b58901086e26f49dc81d3005a0cb42df8303003600a42dc85b100460fb4174820f126207e416f841c92031bbc3bb8583075e1494271853d24e24f8a47ec483128a27f44aa48df920223f496b88de9203237c47e89811202261c1bb86eb02f61c544e3878d03a624bc49a927d27de063c1ab8ebb05d224ea4e3c1d312a923f646f843712a2272c8a989ba91bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c772818b1d8507ce01c81a503be303479d831f1e6d06660c3809d06d2003411e824b049206620f6ccdb17c6074c5964199873e00fc07481e7035e4a840df81c10a7e066427f869f05f609b40f681f3040e3c34784831f06162d644d88c0d0312058c20a8e4f117a3562103c21302320b24404913722ca08068818599294d07ce7638ecd1d92084c18f830b19b107b601f81a503be07b410981230592202489b8aa124ca0c2c7ac41ed9eaa0db47a841df821a026c02f80bd01c6076e3dd87ae830f02741b4800d01d208f4125836f048609240c38fdd1dea40fc7a1803f034a53dc1cf830b25420bec81a418781d2061c7708f33024600e49bf9143101a0e7c7f0827d059d061e01f80e9073e4a840df81990d3e0bec136818706163bdc7a2812326fe450c40682ce830f070427f81bf0a7e0e9c4359531030e07640d28eff1d8a220408c87e304ad076660e8c190eda307a0c3c03f20da3c147a681a529ed0276006823d04960da41218249030e3e0c04e8f6e830f0e7c0ef80e9035e4a840df81990d3e0bec13681871da63dc47d48f2f1f463e7c01d85d3021a026c02f831f01c61ef43df913722ca20e40fa8207070a0bac2d28010830f061c7678f2d0246026c02f80e30f76201416741878426061c76c8ed51d82062e18f811900be51b416441878426048c01d82c9101244dc8818aa10b3207ca074c2b3269102761258f910ba60924768803b0246003411e836906de079c1d3839f1f2e459c110821f1f1e398c04e8187031603a439687011f2903a656d8de701d21aac0a5418b8bfe191c22786ab080e025407484992a621a5a0c3c3af00964694a038414813b108421492ff1f15003611e824b06d2090c12481e7035e07b4100800d1f263dbc7688f91024600ec2e983a7073e3e5c9508f890e9a09fc1678809100a44dc41b81f507120e1c17482fb1f0900360f3824904860da4125823d03da08040068fe71fd23b841cf81a50072048c0d792a11fc209fc167880710161ec43ef937f086e031c0ec8f33013210a40c48fe31cd60ebc025945a801b0da4124800d1e02061c18583171dee027478141878492092c77f86310ba622043f587e30f42201c328839f1df609fc16582211dfa0e9c3808f050e5a3c0a006c23d04960da409181a5001a41a40c38a3903160e5418c8c1f050219bca5d8f4a831741a4830827f0a25061e1858317209641ac04ed13b073e4a82006c39f047a092c1b483a72542174c01f81af001a0c2c17d809c801b0694091803f035e53dc4408a39237e2f8c3f387e9001a087c3e487df2286306c0b481db018e1afc25b8515084e1294608845d182902760d281231c36413470e904f209218c43a6827f059e2014403880b106e21ec3d8887f0fbe0e1c3388675086e031c32881d90e2617d42fb8417013a10ac0c3818b282d08067ee8ef5207e3e0c0d283a7073e4a8410088a1226e2204184830b208644ec81a4201a082411481c874d0ba618c432886530e5a10a4821903b227617a41d790350616307c9f88c1a83db0e7c10081ed047a092c1b7824925420bb48588f111f5606941d390b5085e0c2c18b9093116a42ca217cc1d17c61cb410b90b30e0242ba1b6c31f06163032176c5f9040207b411e824b06d209241d382ed1f463eb47698fa905221d3431885d30ce222ac454913710fe2a843298217042a10842148fa71cca4bfc7d242eda54206bc2fc82fb05da0db41858c0d034a3c3c7898f0d0c6222043a6829128850db62fc9095211642443a682910c6210ba176c5f903be0db478681a505d90db618f836d1e110bb6853908b0c62174c1858881181e24e43f082ed0b510db62fc8291063e4254848874d0c62174c33888ab115244dc43f8aa10ca6085c10a84210852423c74692ff211908060f6823d04960da412181af1fea3fdc31885f9073e4a847f88291074e3fe43a68671115a20e41c4831f05f63fb20f6c23d04960da4121824903da09dc13d8201073e4072100c24b0492084c1cf8f2721fa048c8b08aa083db0c64950845f03da08047948fd502460694289830b062e431445a91008403084c10081231d0a2a82100c5d304263b7401f9197220507b610992a10bf2465c0f681f315420db476c831f05f63b520f9c2131f963b6c09193230592175c4048fd722ca44ec100831f1f6507b6109803f03e607b4881830b0ba613c409182c91012201c8b287b1269a002421b44f19e2e22d4795445f863206bc27b845f09e23dec7768123034a144a278c6310bf20c640d783a709e2048c167880510f619c428981a51eee1d347c0451397ee28e407882c489ef3df47778123059e00e409181a5204e201c40587b10fbe466406381db03b23cfc2108429084e161c0c49023204a39dc97f83fb02720e9c35e84c488bf17e422f8f771ef63b3c3188123059e201443d86710e9a0e9c7c0445f88be406c7768123074e0b3c81488050e9a20dc1c4831f05f6400a22fc45f043608642fc863109e206940918039059e202440391650f6210dc0638009084210a410382fb09ee0c3c18f901f0e02406227bce6f20024bfc7ff44f18bf23ba41d38ef30e9a19c4456883907120c7c17d8ee488bf17e4165836d1012201c8b287b105f64d340008009086e3ba418f8ee4886f06943c9442f871219c441e883a86db0b2c8ae82008607) (ReplayFast.packedGroup 6 0x168e3bb86ef24660e4c59c853d135a168c40e82f5291e319a40ec9ad0a7a523c4a745a38dae068c8f7886d103a059436989ad136214f4a4785a3185526c6391853d291e30ea4d6c737125b07345ed43c3839a24b217ac5250d2201bc377871f0a9e14f42c187f105ea0f0c3ff49a9839a2f5a36bcc1b0dae2f2caa08c19127624dc96889a78e461c7c39b82fd0eee0e5459c87ef0e42153c96682e5037e49d4a618d21019650924d0d27d04911b5eaa086d692ef072c52347df839a2f720d1c7df0e2e068c586872313421c7c17e87170e4630fc61782e917e61ddc59c8717185e1c8c61f854f0a7a523c6388257039a2f743d8927d107e54a460447df8e2e068c586839517ba0734aa08c708eb30e7c32ed0b9211209d414089768897177c2ee87fa8347112c0e981a308961c5caa08595838a32fa0d1c1a30b29112e0d1871708962c9c2cac39512f1112e38b954127210f060e48b268347268438b83c10e462e2c0d18bbd0a9e1c345bd8b3f03922c9c225837316aa49f4257c1d5145d112e5c58b7b252a0724593834f1056208c19281d503fa28bc93e8b54834714f438687170cda1d641e09277164e071c2ca92d90b2628bc23d84af09462edc5cc8ba503462eba1e0c7170e46074c1e08dc324ee071465143c183a61d643af89a10e3e1c5c391854f0782550412b81c5197e49f43d88d4d05fa3694074883f05d20dcc83b9535217e09bc09d908a878716ac2a3853d25821fec00f8155078648721e0c3c108f6074c3ac87170a7a16546fe43c188f6074c4d081610eb21d7c38b853d0d0e1a141e08def1a8249dc75f88b31966040c3ef816f06f23cc21e0c47b03a61d6429e83c1090a11f42ca85b10eb21c7c38b854b0a7a28245758de50fde0b9432e86c30bbe112a1e0c47b0b6219fc0e987590e3e1c8438b89a7141237641e0941b09022bac17286592879269e93b81c5134d0f062d8871f0e2e152c29e8a091bca0f046ec49a78e2e14f465f942d1d7e32a42428a6487830f043f749a18e2e30744d08c9524ee2da40e98d7a93431c5c60e81c516d1267e02f85f304f244ba4cec8ff0e3e0bdc59e499b99be0ba4670496f92de415a016c02d00360ebc0b593c0932b074c5c24983907e417a4bed1490bd652aa4bdd037052642824bbcf57298641d24bac1651f7125c6747821d213925be1118fde92db414484b82130436086480490c929723a7a4b5c4950836477c8dd496982de486a4b2c11f018d258614082cc9293513c0634945a2f20b3249cc7010e8524d609180c6925718c421486528997079c26684cb125524be70b82211c6524ae3209188924f0ab49b6490584362412491c01d0d3d245e01d80391c2124562e38652856b0ad49ba49138c160adc106491184ea4d52486c049298124162f994a691e7012ca3848f18b9a085c2f9861891df09e416448ed8d564a32475c5db0d6218b246fc27b28c522b62ff88ac91a3162c6fe48ad899a132c2ed92289157044c04148a98d5218ec34d488980b60454041420784f2081a07cc545099214e407c83c88923045c24847c382221f0a248c4230921221e2fc935128d619ca2d6c5ab0b5a1a62440c48f1b9921e6011802901f921ce28b8eb08e671a640f5873290e307c41c290d490c30d1c074483b8c6e0a1c41d485b8c6e0a1c04f883ba6be4554116434786920d1a41cc0330242020a3e1c05f0f8512463c983e5227e218424847c38526026c3e1480b87c610da3efd45301b62b7a3eac06f135220e43ef89a7094a1f523efc80b1072269c03783b3076211cc07987de907301bc0d589a8901723ac48281d112691f7e4b081c912691f5647581d512690ae6054813508d601b415c47bf8d5e4a323dec28d29c510de02184368bab12ac69940418baa01021a2c37706891ec61ca95308777010c1dd47938ba242ea2acc5730ab10ef62ec83bc8f171bbc68d47758eea517a3c2c1352a251da6098941e8d8b1464a3a464f809252922fbc2b1292516fe3c194908b7b4f2c03740f581ea01ba2dcc04927f502de05b9432878b15bc1e245b19fe601ba2d4d03d00dd16968d1806e8b3b27c4037458d80de45da2bec13728dd13b62bc84ec8ab30dac67345578b0e3112296c0cf28b9144e2b49410877b010c1de44f7a972053a278d253041a01c48be44df89521e343ea445f96d6058c60f42118b9610a410886a50cad10de2ec929b03e110be0338e7e88570c641ce438780a20d9c22492b9243d0e162e9910286db09cc051937a84af095c0eb81d118e10c265148b0703aa2eca176c2ed15d22eec0e88c6e85db06bc51681d5161506be0eb81ae85d731d45e081d31bf909fe6048d4d03a62d5212bcaeb03a6292a125c18b143109261258aa304922872125c24b1b0e3062125d2d50493075c0e98a388487085c10990ac847b2dc45818b81251e2e9a0f9c5d32655077e2e8864f077906be57481d3149106660e88bf0830f061c0c5c6c503a2075c5f7418789be286204eca7f14f21db453e400d83ce0da400680e9013a061c0cc818b0d3e0054014839f0829062e11e824b06d20dbc1218249035e09b41c892a105f6062c0ef8ee91dc63bb4772831f04363bac1d38ef30e023bc4187872d1ab9077e01c81a503e6077c79a8f3704360c3c79e87011e81062e17d818b007206940ef8f3b1e6e0c7c5f2418b9dd2)) (q (ReplayFast.packedGroup 6 0x7a40c985670a7a0d040b085e905d20f0c7db877d134917a60f181e9138a27243be852110d6401a1e1c2e906e63edc3ad8fb08683240c485891d12320dcc1a088cc8677074c4904337805a023c0ba81a30e1a0f0c2f4833703a62ed40e986d302ce48fc4318b5316f2209c3ed43378bd20f0c0478175034614f419d81c5066e523c5d943378a7a0cdc3008b76866f059c369870d066d0cee2f4816f0786259c01681750346023c3ff9541067632dc92f8c9886770584391871f05fa0d740c987210e2e153c386839506760ba46ce851928564a143b581bf24ea1bbc4bc80f32a310cee7d88f9f127a367468f91ef04e2218c413833a927b0dcc92f8d428fff1c8c38f82fd2a822c8c5a88b7717660e54174837302ce3ec22f4c7ff0bd200b4a568bba8fff17a449e802d02ea072459245e982ea074c0ba83c3127a00b40d1808f0e1a14f43ff86d1291e05841ae8193135a0ba419b85e8935b071464c493d878600b40ba81a3011e0d740c9870d24ee26b40e98d4b16f20ba449e8d04935b0f0c01681750346023c1ae81930e1a2d4c5bc89a785d224f459e43c392ce05d404783c3072a49dc4d3877712f24ddc4da81d316862d644d68b2c936b345c6ad8cdb135b0dcc81049a7878649dc124876b07860e544b3802d0e3e1c8438b854f0a7a06f40df92750a1e03cca9d897900de1a6c8d285ff2a2e22f4962889f19b925f64be89b7162925ce4d68b2292cf0b7caa0802d05d922fe0e98831838a32f23edc373069d0f6e38f87210fde4aca016c02d24ee0e540ba81a3011e0d7439b89790d0a0f6c3ed81930a9e1c340df94ff05ca20c40e98972906327244d2896f13111f6e170802d0e6e0e544bc877b0d0a01bc38f87ef26ee14f4377844b02de269c39182fd0a9e49d441881bf0756003469081830fb50f6e016839512f21a14037927707b6241c45f43db805a0e544bc868500de49dc1ed88bf934e09223edd2b128490f6e016927702ea0c9e0e989b8805b05d429e83270e6e05d40d1808f06ba064c386802d0fb62c5c589896f162100b629e802d0e6e05d40d1808f06ba064c38681c507b60ba4a4781d30bd3322c49e8c8087b7149429e86ef0ef6112c2a587370b521c8c38f82fd0e2e259c17b87ef104a34844bc83a118fe24cca9d8611113e0f541ed88be805b00b4391871f05fa05d40d1808f06ba14f40b783c3136a05847d782e9038a17a24dac35d136a2c8458b81671aa526d61ae87db8e6e064c386853d0392523c5bb8b5112de2cea1e1c1750a7a0c9e1938b150392523c5b2432782ea071429e89bc805b0c9c170871f0ef6023c0ba853d0dde112c01685250fb626d41e147db8e6e1c7c3ed81c5073e25e43f789739206242c174902c8fb71f6c38f853d073e21ac4bc89730fdd1f6e38f88fb07871fbc1e143278e461c7c17e81750346023c2a5853d02de1cdc2d487db064e27045908b171626059c1748373138f0e7c7d849c18bd2074c92f8cb7133b14a443545e983a6523c64c4327838a1cdc1ae8193133a0c9c1ba9262864f0b84391871f05fa1dec38b83270dce171432f85e90bd61af43af89c116ea059c0e38fa31f923f1c7bb82211387010c8b349c185d2071c7fe908b1f62430401f822122cd267638f870d05ee2674481890b12df0ba449e43278f160e7c19389a88fb7152c39b85a905c21dec0c9871f1382270c0e2890716b22d0c17b87db0f1625ba3edc17f120e1c7c38b853d0dce16ac32f922b0d7a11ec336868516c21f6c5ae942d12dd270e1ba83791a21270629e8b15137b074ca478c90936f074c648497383a625ca4dac90712c707144b143359f9a3e7419a8fb49367004c8f349b1838a26b60e481c7145526a60e48bb292fb07144b7c1c916c924f61b981fd1d710cde1ae819305d20dd419b943f105524cea87897c91c325bc73e487982de1b9c7e14759802a475a047c1750e46023c3ac8dc103a62e223acc723011e05d493b92f4811f14f4a47808f02ea1c8c4ed89dd170e071464f89a70dad112e292844a8daf074456145a9876201bc2d488790d0a11e2047c1750e461d240ea81c903a61b5c047890f134e288236bc723163119760e28b868897112c372870a835f323c0e28b5a82eb1c8c0d78aff035e05d458543c3873e25e20bac1af0786550458481a315fa0ba4391871f05fa0d6c390873715f205d44bc839515ea4a8c172875882eb06bc57e83c30e6e2be417487230e3e0bf43af867f02ea2bda1e1cafb035f1b5c0d1871f0e4606bc1e189b106b60bf4470875f0e421c8c29e83a1073e523c6028c2b05d21972470c7230e3e0bf436b81af078626c43bb853d1672523c6028c2b05d24ddca948bee87871c8c1e189411286075c0e68a3d179e269c61e43c38dae068c1ad81af0eee1c7c39087230a9e0bf41e18395167224f4174925f1352075c0df883f298623844998c07134e28da499c373216e397ca9a48e192a624cc81682e511c126a6480894c927b24f45bc893f134e20760eb8a3a87870f0c92f81cd17990f0e1e1835b0eee1c7c2a385831352240429281cd17b62f245e68d2105d21b943f79413178e25e40fe90468e630ba439847ff8eee1bbc2a3853d0b06240429287ff0ff61c2c960805528c2112c0aa83cd0c59168e0eb8a3c835f20742a785a324fa49dc39b81ae903b168c93b873718dd) (ReplayFast.packedGroup 6 0x1e049ec92e11871204e08287819972072463447358e6a2e7a3bcc1050ef11ce61be81950e2a1ce20cec23307164afc1a6871d0f061d0c0ce91188e6b314c39a81d31bc102ce39180b28e6b378c39a8e4c8e730d6c9eb4735973e074462940b3833616141cd91e90166444a366c0b7068d19ee38786eb02fe0e043c088d311aa183c4118735253a1ce22f4cd93077917062d0822c83d3079c0f4838b069916ce4748985091e26222a7c25f121a0522299c58505fe0bec26786cd2a4d107e340947a864f01248c041bf809e52da0a3cead202e088c875402f81e6129401782e509b903be1798740805f129407983270a9e14344d4854b13ce00bc2a680ef037e0b940a5841b0a76143c28284ff004219ec9d785850a661e34315870b028e107a2a7c4a501e6279c017802103761534409853385ca024c0a644dd829a01140a543eda6ee002c457432781e6279c25282e5029a052c022802f01de1a1419340ef81e6129423a88af0a9a14ca017c0f3005e4af49d680ee864f129407982e502960534022816b0cf61a0434482db05f6129407982e502960534022810506ae4ebc1938021126e0fb44ab88f7129e256c4a0876d24850c9e26e83270a9e247448789291a72242a2a7c5b30a9e26bc8a989988b6716cc0e989da8b6705842f481d3139113762e085b3124a26ac4e789bf13c205842f4441f9226154420f86890d0a22d425289fd09ba08e421582e5020a0534022802f03c6098c3c686a3117a23fc49281d3141123fe47f8327864e241a47fc1e306be5434a9e89ef044226240e988fe917b078c49b8957129e256c3b6900689bb4e949f041478eb205bc0b5841f09ba013445e84a501e6051a4fec06f0b0248da082c2e506de041492b87870cc61d0413380cb27f527ee9ba936b028927de0e28bee93eb54dc1d549f3870e103a4f8c05d0be64a4a4f7cf391fde09cc7f549eda1020a047a749d986aa15344ec819e93cf0ecc4ec49e391be40ba138c9e320ce09c481949e384de09dc84349a581ce1f04406447187620ecc238806e906b1c043a0468da2a633022c4c41311e6102a0b6c165066504164f18ae502da1e1c172836f255204144d089a4820b198c3c389e306de08cc17292a90e82162425289e724b604fc08245898e021b0a082c36f0f0e198c17289e3255205b408289c50e821c0435e92bb113d04164f1878706de0b941d5834306e2198ca7685710a7208cc11b816d27b24aa43a0936903ce1c0437c8703106a05bc36186bd287a4f8ca0984a505e61824288817713ce496c09f889f0d1a27ac80386eb0b1204124f5c1d3039a2f1a082cb2b16222ccc59b81051669279e12285b927f64ea40a249e385ca278a439c55d10e527960e28cb693c70dbc3c386630e82079c38086db0dc21af432389d513be48d400a93fa93bf079c4ea869e8dbf15c438c86df0e8527661d889a900dd275e0e28b6493ab1a240378e3093a315e4a1449cd939a3d241128e58939b086c10c8e60938f09e481749c597de2cec4e0c1c5190120d64be8834937b2c1c5eb81cd18cd26e64db8cb7038a2eca4dbc1d303922c824dac0490289268697e81c9134126b6a798c0493531294239465d8cba327a4d2cbbf1982071463949a1839a2c3a4cdc1d3163110560b38161170903de07b841492f319bc427496783a229aa4b1c0b50375257e0b3816117710d9631d86a306c924f649e8d1306ee344249ec37b06fe355a490c16316b5240e5aa8c8d038a302246ec37f16f121e603194e7020121ae0e78cd08f8f0d343e383528fff29ec2468cf48ff731f459681c517c5066616f82e103311fc616f82e105d91d8e377802d0ec51f6e0c58a7a8f371e6c3ed8b108f371e6c3ed8a188f37072c3cd47db8fb6072c0e28a348fb7293c0e88bc68f37071c57b4199967a066453d475b8ade14943fd4691a662320499c8bc68d1b53245f2459185ca51622a7c54f2aea34b22a7d1cb1a5d151e29485908a07266c66d40b38a0602ca20ec52b0dde1dcc8dc43c38566018c235813906750d062e8803d07710cee0588100866f17341119102866b017410a808285fb027c10a883a85eb1b6c367426582664ac2121c1e70bee4e8a0fbc5250a21068e2b791ba80d701ac3cd41878a5610320bac06f0d361a3434b408fa5923ab2016c3370726153c3ad81bf066e0e4c19d87770dde48cc0378341034605d4047802d078655044bc82f502de1d6c2a7927d0e461c7c17e90fb09fe4c0c34885470b0614bc0c0850d054e03a407b81f704ca014406880450982103456e841d14ee1b4c0b383351f1a3de40c385dd04851d6e19b839306761ddc377923312f20bd40b79541078600b40ba81a3011e0d7438f87230a7a0bf43ad8b7905d23ec47d7837513822c923adc16102ce1c364d48b20878714f4a478175066e153c4d0897c86831c7c39087f125650cee19d8907068205d219dc33702ea153c19d81d3039223ec93e81d511b90cee0d1808f005a0cec29e85250eee4634503433b8a7a523c4e4891d24be27fa19bc33702ea0cec4838341864e241c93b896286770cdca3981e70b6607a401681750346023c1ae871f0e2e0cec1a084d10da6059c3738879073e0cd21a0c35d06821dac1e1891d295a24621e1c1e902c20f0c2f489c525b227222f4c2e906e6271c7d743c3934a071493b895e8683))) (q (q (ReplayFast.packedGroup 6 0x3702075c0eb005d281669d8d9503fa33da501cd371b2207f46794a0188e601ba38dc71b09ca1b8c29284c9258251cc0aa919d10ca495438549ff83ca079c15e44ab8956522a22ec51708fa11722bcc5792411065e0cb802e90af1bc4376865889af145c1db8167223a215c26b49fd8a2e48ea4f7caa3156a4a3c56149e582ce058c5b3496b8ad625aa46dd115286d0e5e0cd839711b5117e0b3845e93c31c540c98829251e234c6b689d11ae5273e9478d7a937f274446949bd8bbe18b24dcc5db1c1526661e8847d10b2455a4cac063067520567a9881520e10e6e1cd911292f725ec7a947658ece1d9428794de930b06947d049638d3e03a44b1494d84c6252e0df8266924b098ca1182668b530ecc2d448bd8806528a42ec82523fd0c6e0b386d3063515262a481ba902752d46ad477b8a561c2a2c8c3eb13e10c26109900c819b033439a83090b22204c93b8c6d0ef61e448d38c4710ba066caab8c8918d630a427f870f231a165c29e84a118ba55349238c0290bb1644184877b10ba06ac62e485d819a1cd42c8830910261dec8d38c4724ee31b461c871510ba300caa68c2890bb164461c830910261dec8d38c470f2249dc6368b07019a1cd41c880fb24ba3174a2480d5082e473c42e882318524e5460b86eb220d15362a5854d248d204e2c88bd7117a0c248e5877b98d2164618480cd0e6a16443bd8791124a204c93b819b071a555c5dc81bd234e2edc5ba870f09fe2e4c8c685970a7a12845d4954d248e2d3a492d4650ef6472c184491987aa1a82313c65f0c4e1b0a485c0132a451dee3bd890b14511dee2c883090ef61e3c1c6910909fe556c2cb813b24fd23d624d8596916b128ca8440fb872203ec92e45918b220cbc1844591861222d44098591176e36fc93b89990ed6033439a86010a7e51946d092771bf64ebc937927d1bda375caa68d468b230c2440988b5019a1cd447a89190b222e1248cc309234e49dc06687350e2624645dc8b930c0206ac29f8ba916ea553418c81bd02ee3adc5b149198b220c2247acbb51b7a519438992770c0214fc3b593af24de49f447a8df88ef71dec5da48b5861222d448c91cb124a0c248e5946512952496a328b8492330c2440988b524ee16445dc48b5976a0c2440980cd1bee1cd445a94650e1e180429f878f275e49bc93e88f596f237ac6ea954d1a8922d693b8df890270c244098b21176a472c45e4813861216443bdc1c519711de6377870da6064ec22c8d1cb28c90c261848c67160e1de41848c670b2231ac386876d12311c3618480cd0aea2c1c633859110261c343bd8c6d18521bac1c6819b019a1cd40eb92a7145249f40798c032ab23172409c30918d11c364de83098b221c344098bb3176a0c2419889849027074c4f294650b22204c386876b05ca49fa409c70d0ed6164440983511249204e6f8833112991c3645a8591065a26544098bb3019a1cd438688f516e91c364ca870c936f1bacaac49afa7d613024cac591116a2494494c78306a124964db89e4916b033439a85910aea26e445a8bb316ea2ed43bd8bb911eb1bac47a8b4f2ab22ea40ea82db145123d60cd927d11e922d60e988b48ef71dec05948b58b222ecc6f98d9d124a350c1988df506fe1bac45a91c2924b16444dc8bb3033649f4a3245918b22319c583892518d61de63bc8c68924b16446338b07187224944d78c68924b26f42c8c591132a16444948925137e0c245da49bf930a26044db49258b2226dc4c089249253074c2c846f38a76152c3a145919b762ecc6ce85910ed6071465b8d7522a624a46fa4591937e2eca066d3d1139e10840668c6717661bcca32876b0b21273e21080cd1be1242e0e88bb48de74f4437948b591aa208caa28cfe8de710840668bb318ce273c6dd86f3071a36740b78d7502c20da419888b51bea37cc1af8fb906fe07446a191b714511bce21080cd12150f6e1ed86f2939f4f444e748bd917a28a24e7c421019a2ecc63389bf937e1ddc0e28929196d26fe6ba8bb31bea490c6ce490b9766279463348bd8396071c58340cd819a242c45e4981872a246a45ecc69160e260463588bd135f1e344948c2918da1db49218c1693031de4583459185ca033c2c884b10cca260498286c28f8b46743e249ab8726246a4d4c3910755266638a87131bf50c2608283089217242c0e98bb4929b37e43b68df6924b2534492490b819a242c47a4985976e1db45dc495785c20dbc1d5492583a62ee2485c78d121624944a6c1d312972dd49478b629217242c3c6892583a626dc4948bb8921704143b6890a923b00b49d9491b8eee1d8a296c981229214b247fc47900dd1e062549488819b1cd43c088ff1872252c4a68587137a075c1c68a29234a03346344919866231b2066c0cd0962164433291e091ff074c3c0c7350f022c1c5c28b7511fe0cc45dc48ff970a2ed4375855b123624644db81d503360e3451491a524fa0b9416d8b4f0baa2ea422d8b92917b161c4de48b586d60e3438e85730f0622f441947818f0222d448e892511fd24a61ca8762924b1dac9488bb903a631b248ec76d18d6242e0e98bb6916b22d43c0876b0ae61de46de871d10660dac1c688bd8db61e623c0c781117a268247fc995187122f61988c39193a07145c2481397722b945c247818eda32ec4098780916b2ed49ec8b848f03) (ReplayFast.packedGroup 6 0xda460b41718f1e071c0b880cd12d248ec369836909d6145c1a58b7f24de28820b8ca1d23962d9a07dcb6b001a1e3c2948bc5038e28c42cf88a524de03340b7895f280a1b4c7ed920f1fa1025e0b39250801b03ec0068171012e32441b7858513761e0c2af8571260e1b8c96f871b0e8507ee0e88a60812f03ec006836f02c21e0c4b48fc50b7e4c1c371809682e31e241b793d30abd025e04b805525be07e4445400d81f6112c0068d7b192235f466d8d5b02f61bac0fd831d0a063584124837710520b7c0b8896c8a07356c0bd81fb19b6066c12482df24fa2c4468b837f12d90c761b8831923fa1f94aa241fb8dd6336c1b483a7074a0e7c6b08377105240840b8c1fb11a9003607d844b001a32fc70085851b4a273c1b4838d033605c4138c23325321f1a0b8cd071b4a35341bf81fd1c56433c82887072825003607d816108960034660870f14fe0334264852503a2298416f8c99190205ec9478c9f06d205c41388233257e0d340ac924f063909c66408c9919160dfc716941312d905c61b8838b23fa322c029c8d5104622c2006c5ef0e1e29fc066816103a2014c3878a7f019a149426489ef05be00340b883ab0f1a281a0b8c58506320e441d19413214a417c13c826f04f63da4023d08501d243ca006c9ef05be1c3c53f80cd0a4a13242c28161074e0e7c95082fb001a05ac0268047028a03c4392941302e2430c810850282e30dec1bf8d84801b14942648fad02e216143929413001a09c20b8d27d0a7e1f741d793c080a7066c1c683690a4a4a9c94c87c70466540437e816b00aa014c026870507561e54135878d25821d6c2dd81708e0b0b7c0cc83a9156a52fc54746fd8a4a3f147dc8f8707521bf43828fa109ce3ef413b914925e63342392cab71a5917be0e88aed05be17bc6e2871314fe033429287251b4e1c4c0c9896f1a111c9650683191a9e49f429f87dc8dcb478407680928bdf133c3c68dfe899f0b7c93f444b8896133c0e88a532396324a2afc0cd02de058c7e244cf8896133c0e88a652396330a267c44b099e1c3c53f8bb8899f1e3c2cf80cd12d229fc1b487131949112e3c793d10b3e03340b781631f8a074422584cf1b062a9c6ae8369275e27846b244cf8f1e3f14300853f099e157c9d791cb24fa1a747ec8d190cde35c22afc70f0b3e03349e88a97153a0da454c819310522a9446981ab13a22a7a267caa923963602225c78f0b3e03340b181d11f8a157c1b485e3099e472c22545e395e6472c701455f8f1e167c066816303a23f1428c923b0abe1c4c2a191cb06d237222a1c369159114ce119833a899f2ae49478ac68897112c5bc40fb81f60cbc0f4cb650f060dbc4b485bf141103ee3c880fb03d228221cbc7130bdd07a63c880fb164608cc1c58369069a133c95f854303d2153416a819b072e14cc882891f177a2d94393872503021b94066928119921b9c2f182628dcb14940ac86e51caa219400385110c124fe218ec6fd1f8903ee60182d513fa0e44950878f27a2167c17d80fb019a05bc6148c170e1e0c745ac8b5b16be2d840c989bf10510c76369816704623f6c7d688c90e0220647e9831d04422cbc9478b30985305bc5be8b8d16d6257c1748fb6982f2e2c5bd928f16d108c62b38230980708cc1c58369257e180246ed2990a651e463c888dd14132efc5bb8a09170d23763c88369177e2ddc5918b51071a0dfc867878d17751e4646e879093fb2c5c5948b15251e2c623c8c79116f2300c5b3893da51e2e223c8cc030f22469ca7592d9019a24f45ac8b7b13fa2dba49ec6eb0356305c5a18b5b127a2da45af8b5d16c21c4c7404c17a51e2e2c4fe8b7e98072f145ab8b7d171a2dac2b3819306e623343698bb98b3e03325dbd4b91d5923761b488dd162a1e3c2cf896992d2033246ec369071a066caad8c8925321f1c46e82df176b1e3c95448dd830613fc19d91c917861e3c86788dd16a52ece8798bab93063da25b1ce8f21360f9484c43eda6ea0fb20fdc1fb231516f603780f313ce16f23acce8f02163d4a39ac63700ba17e4143820328d619c22b0c2e3019e5162290c5610aca1cd2289c5210ad24ad406987590a2513a623f84e896670dd45b14a8d8bf22a32102c2150409255e38a8b328deb11c437a47878f0e255a3dfc5c726e1124601b84908a5f04ec3df45058a0a14ba5d4c21d245d0cde01a8336868310a41a042f58dda0bd23c9c0370f252e862e694a8973f01447044b938cfe19e4342806f0b852e16153813b22412dd61ba8ebc879b16ac1e64b638e2654ca5a7c27929d12cce1bb93d696230794a974b078b9a368a56fc28d26dd2b060f3950294ff1464a154a7d8be2476a509cfbd034a3c724ffc5690a4209ac13180ab249123fe40f94a08fbb03c44ff952c8ee7105c509432b8dd61c5440f88270fba0cac19c87730ead1fbe1d883b311fd1dce0fd822728f11dbe25884b7094a2e845ca954d17551cfe3b986ef148a1b743f7891c88974a3c6e3433d9776281c6ff4301a60e0ebc27286e30ae21494377916f24021c5c3b7873f08961c2c3a1863b06020cf417a94730b850cf619e809694ef1bbc3b9891d083a29149714a6b8d62053a527c06f094a11c2522c5250dca18943854a1388fa473a508c2ad0d41283e8a98b789417209c8c94a09a51e2d924e7c9cf1b85281e5bc8d7922a6)) (q (ReplayFast.packedGroup 6 0x43cc1cd80b28b1f023c8528ead023e2922114c32d04da08cc842809f0452453c05e435584e6421216cc0b921e209ac2148886853b04347b44101824a2902059ca37148619bc526408f81660b640808c55148e3014047829d06aa3c9496480451ed2034c06f80ad23e2317a1aac2d9054a43c4354824126d6541a152c4270852438c151c3fb21b50a760808746811f2fbc14e808f1e490a7675682d904a2405c0a38215032b4e6c82f4101816649a404a80b324d23ab40598a8702021ae412c88b3119104060598ead150e43c40808f2504a206540a386bb230a27820cacead150e0b6451a8be117d206542458f6921c64b2c35d8972820343c475680b3008e0cb445289ef0476438c35d8147023a28d2059cc6f008e0cb4080824104b2094c8428f25202e078404f803b185202cc75682a50a7a14fc2b68569257e0d542dd88f311ea0a7415190db04da417c7b483ad0452017c3fe801102a20bfa152c593185102ce614810104a6405c12c8f250482421402380b3257e23d4152829d182d02ce6148527020209647928253202e00ec1209085013e011c19680b30b1e09b411487fd100244dc8a1833713fa43ac7b483f90d96436c82f821503e130a60808253012a3ab45eb8a06982f43cc17e905e97af3ab480b8147042a2b462ed8e0b20bd281e51a8af700f62fa2080c047065a43c40809085140e2b447568bd704a2405c60b92bf11ea09b4152829d111a43cc82f87fd00ba0854a2248f5871a23d40704c17808e04045038ad11d5a2f5c12890170a4e4214878832d1c8a3924059858f04da22343fe913703e6051c10a83f520be18142828c038df614425ebd08521e20cb4792809f00663fec4008bd3a286047405e4ad187be011c1968ad1176701145cad4e701a52b4684290f11e4a09a404f8ffb0ffa44fc1a090db23f64c844594a078202011c19688a51e4a54945034a8b8df60c42452d08521e202e404f82691ff6453440090db228610a45454101a1e2011c119823b046a08fc80b8f2515a2040475689ef21c6126c07088a52ab5040608090db07f6438c5a8c42718ad04061ef803b08520d0442487b9018a026c7b480632aa60402568c095140f281c7564ac9828e0662543ca4117d601f46214a6188522902281c8b30a06438a059c047286e0384059869d21e6301c630866f18ed27be21389ee9413436c214811d1481281e5248c4b00f62c2a4fec09b021602f24f7c1211481278687189bf8846436a115d1712266492c114822b1ed200242d086370406260e4c190f2910f453486d45fda0be18c444340618bfa01841014963920a417a48fc517185923268718f250a07109c21285028cf711ac905408f823a3ab2023c67b008e472c04741959d5a037c08581171e4a438c12884a10d76051c5f6408fa4d24b642788195011e0b8485244f1a5b23da446481959482285451f8a29076e436c8e6891e808f19ec0ca89bf09e203c460280f318be0b9485283ab072a31cc382866f008d13c64df81951ed219ec17290a527de3914602827d04e60a0413c90cf210a43cc82f89630c1613fc28784f0937f291c4df90a513c2023e0918129011d27864df90a5148e273e08c8f68937f0b8433d47959ce6417a3a3c747012a3ab43ca879180f21e42491c045280d244e49189128e8f025459d87471d5919ee0ca8c6f0cf649bc96c8c57189631a41db90db239a474cab18b0a9117086451a467b911619ea4b9d4d521d523d629388f4923f474cab148c98226043475688b7aa4a3c9233dd2771492301c61e8c7706f6433c5f882c70cf522965bc8c0717e24dd48d54173872205ca445c39125b9192632494c28e4f533c8d8467b874242921bccdc51b4e0dcc6a742dd950e01fc53441958cf60de40ca91cb234e06ac07082dd214a1c9c445419598e630ec5ec81951856255c60c44eb824e046c09684ea91171e6c04a8a3f28122852393c119024604a47b48f25233e3ab2386d0eb0442405a1bcc67b0e6e0de428591cb01c3038438643798cf61cdc3938c3b180a0de48678c2b180a2fbc0fe905f2a6e4dd445390f31ed20a3484247c78436084c10c90eb176e405a3cacad100fe29e23c8c07b19d11d1e515807d17291c9e33d873719163264591872705ca42943828c81210a07f43a347278e6e298464087271a691e2651a81cb15ed03860818f6901b7036c52180e1146d036e06d80dd18011dbe1c983aa8e1b2f245ea8a3302061c323a3c8a720bd1c9e6408c9919164dac8d5471b97a62f441db8bd68e1b037c7b44707885e417a382c26f04e609d45d946fd916e08e233dcc6f25b2033462b844b24de2c2c6258bf1076e01fc86d91cd1d5917be37794cf0e19157e58e8b21076e2c6a281d0f1078e436a275cf69011f023c792444b94922c2c1a5c1cb17b50ca65258bdd03962c3218ecb0317a6072c52042f184c648d4325874685df453c48842318b8e1b620f4c1e912e507ee7e281a51e4907a60e281fa81f72c5491d8b2681ab09545e2400d801a071406a80fb1411035607d80d516c906d61638d0481ab003407d8bbf06d206440f48b77177a05fc1c086eb0ace1c3c74e867b1362234c46a88d90c9a0b7c177860f10460bc411881b5063a03540d680b9290a052c5a8876f17750c76187832882e30b8c067944c81f70cbc00680fb0f1e167c0b88b6912d2) (q (ReplayFast.packedGroup 6 0x450c43e919926a63da48798139139f1a9c94649bf807a049c2129223018d25ce0318973042e417c14f820892e718dc0f887e122e244cca70822d20be09b49ba49498a5e10bc7b4905f042e141c3f081f091eb00f4a7e83b8824b049487148f3880e0f0c87587bf21e5103e11288970f524d4c041888921e601747b4922720bd0ed61ef8ead023e2294878803d076a438c2078425018e1ecc3d7913f226623261dc859b115e22de1239084915f027c989822d20be09b4139860522f63da2452c03d08520d048a080c691333c94852811f007a405c10f81f127321fa40049360911f047406344038266100c875833717a61fa2201c6b90266011c2c38e451c920904842888f017a1ecc89b932b042a417c30285050df6100a447c109021613047b4846b0d96305a420c121084a4cb23cad0171d5a00f42148341086e21240a382150f72417c4fe86cb1ed11d1e09c80908e1b421404f8910883f405c0f88ba1083d1bd6792803d214a011c2c390170dea1fa48a191991ed21c3498590e28e1b049c19680c68deb07c45d0821315a243aa313d0f10ba2429401e80470b0e12f430a8f69021e46643dc87a1125643cc35586810d1243ac9b687948c2b01248f545bb8bfe46b22c9d0e30066047c02385870ba210a406387b30f5e1ee489f87bb0f42525c49590eb21e61aac25d845708d63da402d809b01ce09b413c81948ad3002441c45038c6a42121ccd3e915b10c56063914526e108a60a184c483673ab40d990e30d761abc11490f285f3171c21494f8845343ac2f885c71d5a08a486d914d202e051c9cf81f2845317c42e383e929321e7c44c86148367048421381b305c62b2a0d9c427024200cc1f583e521d6436c356914d21e6405c31885d3129104ce04f82412109038604d8ead00b6042401980bf0f5e1eec07281b32621023e2c384c521c604842138ad8808f023c0708c5504520e648528315008e04cc5f782f904be405c278c221083f084c875839ba6fa417a17cc4b721c643c4a1e842325fe436a099c399214a08a40708ead07363ab418a808f008e12dc8718399214a08a40708c5521e250f42118bef21b6087c02883fd07e6531480b4047862a0e6411480e1129e31544a8808f008e3124099813f0262011487193df083e0f2490f90db07c643ac2ed86a3224622bc37a8069049a196417c89d88793438c87886c308460f221f3c5e523e90f861f583e521d60f268c290da8737097c2784399811e0b8c18a422981c231540478f25073208a45f7839b214a31bc25b90e3084a436c97f90eb0442452480b439b81c231541cc8f2504520a94878808f028604dc8718f69062a1aa4879911708b2317a114c3991e4a038462a808f0212011c1cd8315096e438c21390f1214a3ab40198229180a0f24123870521090f2685284f11d590e6e1cc80e1011e0e6c25b8c6e8737038462a8f2521c6109c878842521b60e6404780471d5a00cc0848e451c9208a41298bef202e051c10a83fd29e90e667928133062a023c0708c55065a438c09c8f69028642940848047114a0b6460286a7050243ca196c427084a43c436390da862b038463742d78d6643aa099c0e11d5a31245f7807f1611038604780e109725422070c08f24de04cc04780e11e4a04fca8440e182660384852808f0212011c19684a3027222947b492d9239a436c18a82d706a90cb62818c568267023c9378132845f116463041339d5a04cc792808f01c2429411792d9240e436c09a8f690946011c19682d7210a09cc92583150ffa200c8db91370f421c6c0d9839921e2097c80b821f20550e6618a8047219e0e6404791b70e36421472186350b7617446218655184a316c1f383e124210b5e0238233062a09e4140905f225243ca117c8b321c6481c86d83e5189504ce756803301c242940478109008e0cb40999085013e02f43d791330e0a223a099cead0066023c08480e1214a4b6462b82d9048e0f1c80b90db043e07c43f49143017a00249cc83b70199038604780e102865422070c08f24de3ab40478047065a038479281410266032c11f825925b2438c7b483c9210a43c486d80a30f2621047fd40e1811e0b5c7568047065a00cc07084a302763da404d89fd0f5e44cc1cd9085292a1b54117828521e618bca43905e87373ab401989fd0f6644dc7228e49048208ec87890170ba6440c10a905f0a52504a070c50318862c0c03f8bea811f023c85280e1148e0e6c792874707363c9404790a501c2291c75681151ed202a4069804f09e3405c10f8bee8737023c85280e10246291a070c39b011e4294023832d09e2290446480e11d1612cc2b490e30c4e22dc79292c9008a164c7b488db22fe421452190db249609cc22c8423226643cc87888050d46097c38682cc916f0a9421290f111e6436a070c39b116e23242788a410736023c0238503114a0382464c4f11491229611980b90452098401e932121b513c604790a5073613c47928747a592273a2ddcc4b0b1f0edc63444f1811e048c852439b9d5a0e6c79284f124d2163a2c9c235049a034c8788051137d163e756858f149113c6278808f214a02a4069804f202e087c503458f811e04a4852439b9d5a023c8528047023e00cc52082290b1e038474584b30ad2438c21290db23f6405c10f8a3481c32904047804705b2140c25086a701c2) (ReplayFast.packedGroup 6 0x23c25d81090276115c7b4805b013627f43d987af226e1eec55080e7028e08541368194828301b40568f2521e20f7c5e9879521b501b60568f2521e205048718b510d8609aca5c80ad1e4a43c4852814121c6109c5a886bf00da3ab40a4883f20be08645f5414180da02b479290f1214a050475681391ed20ae499090db007a174447991990f661ee48b287a1125643cc16c90eb120a193c82f42d98d5616ea15cc0ad04d5050623d806d021202b479290f1214a09ac0a083df096e229486d83f9189243aa0a0c0ad1e4a43c42c9888680db42940568f2521e201b487184eb084e2902036c06d1d5a42940568f2521e2011c2c3826b2642436c4798627098901b60568f2521e24294019811f13de2904871842905b2099c86d83df07f243ac2e3822513e22924399905f093a1af47b4806d055a0cea056d0f1008e02b415c8141027a438c12883f2857302b487880471766094480b823f210a161c75683f3006a438c23681f30fc21fa489987ab05723da402d86d521e61abc26283df11550ae6128901703e61fac43e87e1226645c42e9823f210a4b2c29790db21e60ff4a7084c520be0f7c365935321d502b687890a505724b247b480ad021204fc2189017048a0e6c8424431a14a13c487890e308621b0c5f84431a5fe436c2118bea815b0ae49648f69008a429487880470b0e034c05580ad210a098c139861512c6438c2758a41146e292423f943514850ae685290f11d5a0ae4122804f210a10c442a88ed21d61b0c624c22517e123b60df82b890ab042409a863987363da2218c0d301523da408a839b86da09cc14b42b99d5a42948789017043e07cc3f188070572042416942b99d5a43c48529017043e07cc3f5887d0fd21eac3cf8035008e161c13180ab01a6014486d879321c60e6c879843121d65354478888920be0ae47b444318d5623b42628f6907be22221cdcead043e07cc3f188070fd621f43f091710ba6237c281905f1ed22b3c87594d526a500062e685f311e2224c44a91710fc6080c00091028733093484280451c8a392497f90db073643cc351839907ee102437d8854873709d421883df0c72084c1cd485580ca144231cd02b086e1f8c246935c886301141dd82130122019c82f43bba0561f8489986d5233e3da205cd017214a161c09f8c4721d6088423d864d017209348428c4921e61a9c94684c51ed20f7c1fd82730146436c81583bb086e1f842aa92eb2266221411688550c7210c2624cc4721d617341108c4907be0fec9a990db112a1f8c8154c4984ea311c8758221097a1b1c22b90db221e51048154c478d62551a61cc3df043e00d435190f3049a421413a931f059a00249a349cf8b9a087c01a87e90fd61eac43e888926a63da44e790f29807405c2e68ead214a087c26286a721e60f9c86d94d526a622543f181f08833405c8528b9f21b617642c386b1098a0f7c23d821f006a193405c932b077610dc3f087e90aaa4bac89987ab110a222442a8f690862273c20c90f3122209348424a738d76101c1144963808a3914724813f048a42144b190eb0436417c033840580ca0244202942092c718d409f8407188a131425e919f00ce1aac22b8f6920be43cc1b68d1d151918562c385fd21c6091484286150d861ffa30ad0e3214a43c497f90db0ffe108c35f8a73185a121c666868919e117f68528245210a17f41ef8407180643ac7b480a3023230e22fec13f048a421485290f1098a12f422b86151ed217f41b690eb0d7a1ff4340868922ca4db44b145fd988a1aac122806721e6541c2fe4c45808a04fc9c44881884610da1ccc399091a2202601d0f121d6171c8528135048a421431a8ba920be0ae487986bd26a617c413a84c11126115c6d44ba984de17cc30c887d0fed258646f946b1519140e08a896088db405c7568e451c92051c10a86bb20be130426286050e1214141e98c0287fb1aec35790eb21e60fa49a943f3a02e3ab4724847b188a436c0288503028e08548c283fd07e6417c9ed86050a0a1bec236450388f6174c756803503e61fa43f587ab0f4221f42818c470b56177c87583eb17521864041905f0be201646cf90f2988f014475691f522fe0f7c291808300b2016c02e8f6920be1b2c14f86b704c9140e246823f0a06194a622d0170ba63ab41f284230f2610dc3cf8147042a228c82f937121e60a849cd4c39a63e43cc61682cd1012201444b9133045a166c2d08618985b09cc1378baa985302f424680c48ad300cc8a187ab0ad202f2399c03313fa50bc4444335a02e3c9475680330bca0ebc1ef83350242438c20183f90b9a43aa19acf250266405c01980bd0f661ebc89b87a922660cdc87587331ed21b2c19a905e8e671acc1209085202e3c94a5886d5042a43cc82f85ff03ca0a84a9b92310e6500e604f86351f8a194c01c914697a73ab401983df202e2f4c852811f043e07cc3f49143182f1eac05e800901052f4e80b8ead00660f7c023858717a6438c1fc90eb028e0cdc3f4914313fa3da429792ad21e52f4e80b85d31d5a00cc7228e490242109c18a80c721e61ecc89b9103028e08542ff905f0a0a26fe37d912691e70f7c15285d1068222943cf89bf11ea043c45190e3013e3da4479908495a30d043cf88a30ba2011c2c388f50f7e026c879852f1ed1278611d908493b32e8411087e90fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x525c87585ff00120ee41ef83bd0fc6201c3d58263019e191c33d8f69022a016c0408047148e125434d826d0591011e00384210fd61e84004847b1c86391c2c3855525d6130c441888508ae187402380a5014221d4319865523de28e2023c7e10f76073407240098d56194c31890f2800f01b402c82530112438c04783df202e01b4004805904b23c9401d8133008e39147248241185242143d987af226e21ec05690db25fe012c1ff90eb0b9a4c8c10b905f085e43cc56f8f69026e349c0328006815b176421288f4811f01b4004805904b23c94363832d21b6310c1f182d718ad022680b8009008e161c02c806d0d7208a41fd90db14e643ac12c8f25007604cc1209085129243cc4b98f690daa20048a1936680b30164044800900da012412392968113023c02cd0a5001201b480b80ad21c60164792803b0112436c97f86c721d60f7c5d08221255a1fa43f590f3228621f48cc88f11755022680b803b09d6002421280c70f6644dc20f4059a14a02b487184eb202e002403692c91ed2016487585cd044202241ef824d210a09cc05182cd1012201444b91330b821862044d0a521c643ac00492c91ed201b402386c721b60f8c6218c4b0aae1b04344824d06aa2ff202cc06d0bb6429480b80ad21c6002496480470732016405c83f7017a4c342ff863b081202247228e4912aa254c2e1919d27c2219417a815b0a2102f67b490e321e611dc11740b99ed201b40238e490d4618848a890f3050211646008bed160a084c0e6905f17aa141493c40598012011c03690a5015a438c9648f6909d602e46ef845700b2040205cc00925923da485280ad21c613ac03686a321e6116402cc045049a42143de8059012502b680b90a5001201b4023858701723c9401d80ad07be101c87585cd13b102b680b8047001201b405c8f250076429436390db083e1bd43f486b1228643ac8cc82211ed204e40918a34801301b4004825300123ab40369017015a438c09d8f25026602f487581db07be0cd486d85d9108102f675680ad21c604ec7928121001201b409980bd202d076e35985db1c16090482f908505fa040209dc00904b201b2056cead202e00d4004806d04b23c94056833521b6176420140ad801201b412c8f2502661ae47569017006a011c2c384c5021204ec7b4805b015a43ac05ec03526c60cda056c06d0d72011c2c384c502763da425d84570212096479281330bb6382c120905f210a0a1407381db0179002675690a5001202b479282f921c60e6c875822507c20f7c08f8569101a0b4a1cdcead001202b479282f921c60f84852811f006601b42f381e3048e0e6c1da90850f5e436c04f9133075e47ec48890f30d4617fc98686df22150f868a690db084a0f9462142f99d5a42940568f25023e00cc004806d05f20f7c1f090eb044a091c842809f017a1ecc3d4840f010a172c2e4818921b643d489e8fc487c33c9403690a50d62091c842809f017a1ebc8a19133101a22bc488862f21e617fc524849f0d3609b416742f99d5a42940568f25023e00cc0368009229a436c17c90eb29aa172c20787b30737091c05e809f21090be679290a500da091c842809f017a1ebc899891102031fcc87940ad8012023e12f806c801342947569017043e023c08480ad07be040487180091e4a15a43f48ba1264605060a090ea80133ab404780ad202e429400490eb0b9a042410f829d806a459a004d0a500da0f7c80b821f006a09348428009265605062eb870121e9002608487e10fd244cc3d5888901063da4004805d1222260a080c3df0212429480b821f006a01b40808f251132436c1fc90eb0b9a2e8420787e90f66305a080d0a5202e087c01a81351ed222243d387e302020cdc8754101a14a405c10f8b9f03e2436a056cead015a438c8529017043e2fa410f804709122faa056c08f02123ab48529017043e00d403680470b0e02b4792810121d62e843f491430f5602f40048081010653540c485e5118e3f12080c0470b0e01b404780ad1e4a3ab48529017043e00d435884bb02024c8c0f885d721b643d41e382610c821b8ca8541018212011c3f491430f5627f405e8f69001203cc4f58080815b042475690a5202e087c1f3813521b63da402d80ad21d653549cc40ad80b60f9c86d90a5202e087c35884bb049a115c0f890850fc2028c1399396811f3ab48529017043e023c792811f1469023e80b90a51d5a01b4023808f07be02b487184eb148211fc5218a4907a630e44f940ada02e42942c3841921d6273c19b408fa14a3ab40368047011e438c27583e1147d023e75685870832300c875406d80da0b7c05690f11e4a023c87184270201038604880630539023e023858700da023c53990eb015a3c9487880e107be0a941fd8ad121b503860a18094811f01b40568f2521e23ab40a0808f021204ec7b4809b01c243ac17c819481c302b4792806d011e04ec7b4809b021243c407083df07f2436c2e8938481c301b435d808f02763da40a080ad1e4a43c40238587229a12ec86d84570852038215cc3f92299023e0a080ad1e4a3ab4878808f1ed2042c5208429032b452486d408f9d5a01b404790eb032a087482f81b3853e4dd20cacbf105c201b2047cead00da02b479290f1008e1aec04783f9141105060568f251d5a00cc03690f1008e161c80b81410366) (ReplayFast.packedGroup 6 0x4214052905f2a0e017410a85f92aaa080a052c5d308421b2c044cf690daa200c3d0937080db08fc001400980060a549cd4003a14a01b487180b921d6029404480030012001c210825f1e4a049c1239085185a027c0619143101a0b3410d82d720bd02e60ed80a5a02e429405290eb044201b48718003000e108405c40a5a02e429400380090006022409d905f042601b48718421014a42140a08f250076049c06387b30f5e44dc89991030b364c4a0a0d0a50276417c10984210892436c21b83df0fe504ee35185ff0bb618ec0f287f326da20fc88d808e814b022403690e300060024852800708420934792803b024e031c3d9913722ca02947b4813b20be084c100413b8bfe249a052c1e71c8a392403182b301d22b3c1b2905f0e46084c0f890db075e012c0cf825a811301b487190a521e6000c0038421011204ec842825f1e4a049c04f80a5122104ee0a08088814b0294400408980da438c00190a5000e108480b808921d6088405cc13b1e4a112440590da8113405c03690e3214a43cc0018009000e1084044905f042609ec05c8f250892093486d9085086e0f7c1dd40b98076049c4a280c680db000c03685e70012012400384431e4a10f486d803d214a108405c90f30d4e18ec05690eb0b9607fc842809f018a23d43d983df22ca0b6482f8905017a3da216cc04903c6019c305936d01220adc24c817483ff01b40a0c247000502e6001806d000e110c792843d21b600f48528421116e027c17780c480db000c00384431e4a10f486d803d00124294210841f0fd2450c49a400380124294003842121e207fc87585c70282438c361806d1e4a049c00190f30172417c10d8bf08007171c3df83151146000c052d143018501b687881ff21d6171c852806d0012001c21080a505b202e687890a5107e182c7b4936d055a02e2052c14103fe1b0c004806d014a04c40249406828343c40ff90eb0b8e42940368009000e10841178f2505ea43cc16b905f043617cc0a0908507863da4190c10f1ce50bd68788007001201b40ff822f1e4a0bd485290eb08421efc45187a12286203c190905f04360c8e13d82ca86430124003842100ce02f40488f690212026c06142f58012429447982a2845f43c4875842105ea08ba17cc5eb13a90bd62e390a508420b5c16cd05f043617cc0a0824521090b5e033938e845f43c487590a521e608bc82f821b0be2171c3df9159114108be09f822980924e820ffc06d03b752e400440bd80c61d1a056c40705b101b685280070842405c03690e3015a43ac05e8f250277049c01d88c1174102f680b90a5015a43ac110806d0d8643c48718009000e108405e905f01ca3da4098813a828318d413787510fed04ee0978a48817b405c056806d0d8643c4004800723c2019c05e82630203182c156820c817b002403390a521d60884003842121e6029453e813107be0242056c26b21e2429403690e30012001c8f09017084202b482f821301ca02f47b440e5823609e498d82cd04ba4c5a05ec007019e501c00440ada1e2429480b85d30012001c210860526da02b441f82ad1ed202e684286351d120db2056c00926da01b435f80a50556098a052d0f321c6001c7b480a1a8fe08ba036c06d04d502269be800880db43c485290170ba600240038421087e436c021806121d608841c287eb0f4221f498b861680c3405c02190f1214a174c309805920be084c1c284370bd21f843f5851722e21e849b890f304c611ec03a8e431c8e02ac1e18f6904f2017ca53806103fe17ec1f8884b10de0c8c19090cf0bee42f202cc0671889011e019809b296250bc05f4009808e002475690a5000e108402c90e3025a097c7928033018e1ecc3d787a9226601b404490eb044a0fac41c873300ba2eaa044c0070012011c8528ead00b2097c79280330842438c09680c70f6645943d7913300da022484288af0b42028482f805d043209bc10140a18d4617fc31d85e703c620fc3f9911b0d36023e15b81748113011c123800880db3c9485290f3048e1c3202cc007084210f422190db1e4a00dc08f80c70f661ebc8a19165227e44cc406949721d6016482f805d0432237c879806d210a22bc13785a1040501662218f25087a436c210860511d60f7c464404780123ab48528007084243c40238f250066047c06387b30f5e1ee48a1889722ca44fc89987a1101a0224842805921c6113c98b808f21d6171c1129358811f015ca5b40898c6a22bc48a90ea80b3108402c90f3023e3914724806d21d60894a4b9317059a436c219843b0112417ca5382771ed221848674089907e3da413e9537219d01b608f86ab0bfe19ec7b4806d20be0864477406d8bfe1784894911b0c5901669b885d10b9e436c87a805727f5011e8528ead008e438c09690f10012001c06782451492421435f86391d5a429441f888b20bd011e8788007087e436c2e880091d5a108412290850c6a011c8758845292d011e0df80099d5a42940038421202e00d410f8009008e3c9408f80c70f6644dc5d081412655011e8529017043e1084221844921c6436c1f2843680133ab48529017043e00d4003842121e20e143f49143001225947924009800e429480b8ead043e0024871812d019e28d2004cead000e108485290f1202e174c01a821f070a1fac3d0937121e61fa43cf843f21b6)) (q (ReplayFast.packedGroup 6 0x2e635f8bf08077000c05c803a808f0c5c02340bf8c62258205ccb9f01723fbc84f803510e2174c3f587a10e0200e205cc0b921da404446f803506c621c205cc009202602b646f827b22bd027e094916681230aa41d5403b802200ec03940899eba3d947b185d926e101ce81b8fdf20b2416c7a381f31172140a01dcb9f0006098c9cd826d055200ec7f790112016404c31885d122d21cb43809014807709b401a803b10e21f8c4038073022a0b32039d09f214234c402fc72d008f1c04851403b9eba3d4c7b28f5b03e222e43da4039a13e428485186310e5a1942003cf63000e1cb47b3401184c62b3c81b8fdf20b200260f987e3100e04a416940079eca34c47b14003800600441298009000600443548007084239147249017007200ec756842f20be085c87585db0a021fcc1ef840908021bec86d8511008e010c2ec83b9210a21243dc805f01723c9202fc045027a019201dd0170c761aa403a8215028e2f5c82f85ff0d96446c9124039a02e00440048003000e108401c8ead008e421412c8f25007602e43d99137220607c42e690db21d610043f94039a02e002400180110d52001c210803920be017402f90e3008e42140398f25017202243d990eb0f52176c2ff883907be18b2039c05d006a108422490db0bb20f941dc88490f5a04ac041405fa02e00440038421087a110c86d8f250bb2011c84280b924c24caa023c0110482000a01cc0750012004400180070542182c454841b007201cc106403980060044004860b054222a435480070886489c2498f251ed226e402340118012000c003842121e2004487585c700be3c940568091089e17b411d941500724212048c00900060244756842f20be02b4024800721e20044875805f1e4a10840a180bf04763da4842809b050a4dec4009143067e030c01e82a301c1024604880ad000e000c00490f1002243ac02f8f25084200cc10e905f107e08eca9b8f69210a433c19f914f26b50246056800700060024878801121d6171c210809f1d5a10bc024905f0be608ec84286350fa2194c7b488a1026e018c44b809107be186205fc143054e11ac43c409f800e000c00490f1002243ac02f8f250b8e00cc04f905f017e438c0908590817f0044875809f20be17cc0038003001243c402f8f25006602b421080c51ed2026c08580bf0f6645943ec89e0818b000c00486af000e43c400890eb00be3c9401980ad0842391472482a7170a544411d9085067e1ecc8b2913f1136525c14190db219e10cc21d81b70ebe1542056c01121d600240019017015a051c10b8706815b001c001800921e20044875805f1e4a00ec2108aa10fd2450c05c80c5018e421404c809b05361a7c7b4812505361abc5c2867b2a22181c8f4405f80be094480b405f847e421431a842100be3ab4217905f042e10bc82f85f3047e421431a85c70fa23da432988a1226e0e1401f8ae31f89017e2e38421264e0cda008d0f10012000c00386ad0bfe027c82f813b1e4a00448d680ad0006002411d90850bfe1ab48d683df000e1084019833f0f6644fc1a081948023001c0018009013e417c09d8269013e417c0a09017042a3ab40038003001204ec792803b0bfe1ab4210829b224a03f47b4911b00be026c31680c50bbe1ecc00890da81fb0a6c892841b03d604dc031867b016203f48f984508283001c0018009013e417c09d8f250bfe1ab48788141202e46b411d908502a202b675680ad0802113a0a8c0070842017401981510f660cfa0a8c3df227e1ea41a0883921b60fe48714141800e000c004809f20be04ec79285ff0d5a43c4210803b15421fa48a180b9018e0314842809b053644947b4846b0346438c2278121260a3ab209dc5ff0d5a43c42108251202e08fc84286350332085475681411ed2017c05183610ffa04ec008c0430021050609e89228277436c20089bc813f0024001806d85424dda004c0030012094c0364047a1d6001c2108ead028e042c02383eb29aa10f48714089800e108419b87e922861e7c05c949721b61124792406d80da405a008d13f226e07741d685d9077a00440fa84d102a2057c52f8fc480db00248798003000e108412c82411e4a4214099863701721ebc899822d05164c42004d0f321e2000c0038421001243ac3df889d226601b40448ead009208ec84286d515663da2044c06d21e6001c21087bf1146450c0018007084208ec84282511e4a027c01980c480db43cc00384210f7e228c8a188a1226e227489991710006405c19b8ead00da421436a8f6901723c94044905f042e538205cc03b067d022614f806304ca48348cf406d800e10843df88a1226e405c001806d20be085c550823f1e4901b680b83371d5a000c14a936a801343c40048bb70006094479290f3000e1084019823b0171002687890f30006001c210901700123ab40368f250076022405cd085013e03143d791330daa4dec7b486cb2a0d0226003800321e643c40048ead00da3c94044905f01723da43e190e30286029205cc13700c60a6419d920d01290226302829526d901b680b85d3084208fc842806d01110296203809480db174c8cf83df0802436c9b880430d4a0ee2004d0170ba643cc001803500da3c94052905f0d9600247b49085270e27f2052c035000e108410a932b0fd2450c447406d8ba643cc001800700da) (ReplayFast.packedGroup 6 0x31d40bec17d01a20894874417d81a21cb411290e482d306fc003415f82ba3a9410d8e7c82bb089410c905682a7399c0688eab1d42134c6814143828201ec6764141827a1e4403d876d19dd04f659d876d168103fe71f8e2f09a6384a06bce871d5239f413782cb101220148b2913329c10346753872d1d5502e60948ae0814b1db468640898c0a1c2454540439d0e3a9c1b68e5c807f31ec4358a68807727b413a82731ec9001e003803b007e010c04480b9206e4bcc84e94e5014a1afc84d8d29149231bc2478487189648346304089808600fc01d826b027e1afc044909a817300fc03391b504d5010e01f803b213e000c02186bf213602e462b84230b16426463788b324de473205cc26b017200fa021c03f04c609ac0558142807f00ec747803b04c63fbc0038215206e088c057909c8077001c135803f019e034402180d7274200ec1358007007e033c06880432742035c35f947f149231841638c07058a0c645ed80dd025e3d7a01dc26b084210fc01d901120263ce4805813b0ba203fc9b8403b8426416c82c8f47027600ec07fc7a10232203c16740d7808609ac01f80d1019e098c0558063233e4834037833b158203fa021c00304d600fc067800704c600c409b8acf008639c479c811514921afc2548a3f00fe2852021cacf0c2610840ee821f1d4e3aa47028e5d0c62174c32981410502038444e88a111461e8423d843f1d3e20dc43d913f101e3a843a683bd075a010c33a8671059e0ee406c80d701ba17d428b879d071205f48ee403f800e098c13580ab007e054c808813d1fbe4bcc80792ff2016050c35f815d201904f601f8153202640443188e171c3209ac9be900f0be2054480692c91e720a0422c811b027a19ca0a9c00704c609ac05582210426054c82b905925fe414c0a186bf20aa05762118c5682a709ac00392c904420114033937d0d7a439c7b0892f1c6a43940a890dd08b2315c630842308ee11d488b90d309f614ec90392f722e505460338045027e101201fc007007e404c10f8ea8807f001c01881370c0a000c1318acf1c0e09ac01f81411c2e40448068e711e7212448058505137e46120a0cacf043e39747518281023611640708e9f0e9a19d409ec13d059d04de09b8e71044a403a09bc221043e3a9201fc0070062381c0018263007e04dc70b8e711e72089408a8281201e1814282870901c240243a682cf100a21ec33a84570df622f209bc137000600fc003803104c6088410f8ea51cba0a040708e9f0e9a301c63b82330eca30f45ed837516f104de35e8007006203f613180af81c20eaa050c0132705027e08c82ce807f001c018950104c500e652482c7180d00c6ab3821f042639f2003c031213e000c8508fef0ba618c40038e8f04d604dc23886bf213600e421080cf0ca6228489b81f1070a426401f8439088e3e84050826b008a388c71282630156079c031809f015e425c2a8874d005a31da01cd09f1fde09ac01c909d25fe42642118cf48073427c85085d30be203f484c8039112a05749a990a307be534201cd09f0ba61f8c43f8385007200fc89e8fa0826f09ac00380311d1e011484f90a10c623fbc13180ab027e034c2e98421087e194caa19098813f0d1c04f40b9a516098a018c031017103f61f188808063001c1358031084210fc07e90131d52435c21b83df026e3d940a086bd17e104de8cf826a81fb09ac0188441086a10fc210800704c602ac06780fd1c32385c8088e71201618c42e886530f42203c3da9009068e027c79c82810595027e157809f283903f6018800717e21084135843f02a21af42548059233e04ec07e81370076465c44e81f122e24d447ae41519d4e3a84aa1803a8063001c131826b015600c47548143808a04fc0694141973e016486b905b03e209e43f1880702320b32018c003000e09ac0188109026a04fc72e8e711d4e0a0431885d322d2459c3968043007e3aac750913d1ccd00c6003826304d602ac0698031009a01140288e711d4e399c75088710ba61f9c3f587e30f921e8443e880700761ed474f83231cfa211c1548e990616054c0b483b726a64e6c752413d907a203a09dc27b05023d1a09bcf6321aa04969a8836303e103f68298f4703e20a048cb40e185524e6a050c0a11ea50226001926b0b1631ba003c0b90112001c85084211fde427c31880c78ba64c9c0f94089800e1084135843f086a110406780e104c609ac05580891c32385c808900b0c621744329889d0f4245c440788df0a061ed47ef8f39018e4022044c26304d602ac01a88710fc21fac3f191710f42201c46f85030f6a022401d8e371c72416486580c7818e0aac1a3809f836e0bc201dc5d326e1001e01d8003013e001c07e90ed21c2404c2e9812d053903f607e9011201e40342e3812d07d64d4c43e880f05a503f600490df21ca0fac2e6833725564d4a063c2ab288d001e001803b000e027e1358fef213e428484e85d31a6207cc39687eb214621f49a983df07d2534484c40078076000c13580c7000e43b487390130b8e027a003c00720223d8c872850311720cda003c007201e3ce42e385f122b6140a003c5d303e61fac3f1887d100e140c7b0800726a60f7c1f494d11eb9038687680092025027e01a809e818f09ac09a803b0d7a04a452440c5825a04547af40c3825a459a01dc26b0076))) (q (q (ReplayFast.packedGroup 6 0xadc0ae427f800e0dd4150894a82931aac0df814883b70344003800323960e6c0ed83bd0d8650f4258914d0ec6057c1ca82670d2204fca11840502fa09fa128c01d002a024a0edc39b01a2472c0038003081e0ef4361943d094a12c48a6825103b6099c09a83ab2a6e0c5a0edd1cb083a191c12280bf0d420d540ae85ab03f201240ed43bd929a001c35580d10736091427b439b81a2472c003800304c609ac32380ab019648d4198841d07560d249bb803107fe0d8e32385ff0c4a18ac04980230e021bec1214149a97205220afc6850dde19e42c187630ebe0d8c2f58a450e1613e40af43638ec61d7c0f186850cf2160c5c981f9099a00540af86dd06c5057e12294510aea057a166c267026a0c5a0afc0b70d9a1bf2068c0070cda000c0af8689059a53ac4d483bd01a21b0c2598095083e0e6c1338513083603346318c59183a2c349108c4c87370ab4159824502ba27340d1839a883f1e245e340d1800e057c16683bd01a20ab44a643bd86ea001a166c00702be1a1c00182ab083a0b341f1833f8d5606fca5c81b6859b098c20c82ad09be0ef20afc007067e057c33c8331246a4ddc068878b27f6508c00a869f04cd057e19f94eb000e0b349bb80d10d861284259809502be2fcc5f08bf517d62fa45f6954f17c903468a494eb00061aac3158701297206fc45981b701a10b3619f94eb000e098c13580ab01a627fc0268045019a4ddc0188a3515ee0b345f1433f800e000c20f867906621a1491a93770ec60e540818691004a0cfc9c54025804a253220fc2ab081e0b1c20ecbf317de1db45fa441ba84654940be441984c609ac15680ab251200c2207cc0918161db46024409809e091406980a9062d03fe07f80cc880b1a1c1229377062e04d40df86c2836f0bc40db43e784c6191c34383e68807079c0168362842341648298ef90422415a1ffc3ff0426086c80743ff9fbe088482b42f983c60be21fec4a70d3a16b424a88b312d50fee82a842320a50fde2db951687e70c5c946907d04de41521f8c38f01d10f9e9fb923487c70eac15d82b7067d0f8686e905521a2172c36c43bd812a00c21ddca9515261db45474235a7f61072012c68500de078c312867f104a1c041b19477004a08d417d43b98a560e2402b83ac876b28c4517876d14550eb629594d300920e221cdce7d1ce63a921ccc2b322410e269fd9182838747140e143858ba6267a1bac2a104c50d8e342806f0cfe19e4749824307b50d8608191e901d10d5678e821b1df10cfe08c8f6104363d1a19dc2a104cd0cd631a872d22d10c5e18b8f4f04de3d1a196c5ab0d410c8e15d83aa862f09cc4e3430b9cba09cc74342f1825a047c78d42a185620eaa062c0c51d46046c72e40bf8c8e182c508403d87d20bd2003c0bf279e02fc01e8003000e31bc15082ef18e902fe01e80bf213e000c0038c57061631d439690a32846452417843158b1e4262185c03d017e427c62b80070e821b8c8fd90990852508c78542f58b723a3a178d09908523c2a16bc429084e426415c909a807b02fc84f90a10c62000c00386bd007a452484c403d8bc21c04a0a81bf21463e84785872d007902fe0038003017e0b5c1778c7505424f4463742efa29215cc3a08745284647b216cd14b08a50b5e05f800703c6000c35f86bd095a125c25885e100de187ca7787c505561c04384941510220764a5c824f019a0b360948b4a8557291ca828a4a84b737dc6f8876d1bf105a65788aef0eda2ba205fc003000e05a405f86bd04b6315c1558a490b721d0463a82a118de167c8fd80cd24de3c8c625872d076e4352155c003017e1af4003816904b62fc413382c7180e08cc61e85b90e8231d438982ab18de26a45ed85290e162de460d86e9058b05fc5ba42ab8eda31dc151c39316710a6e9b98d5084b702fc35e8169000e0a6c5f88c5704b631bc2cf926f23f603340a283ab18960ad41db815d1d41096e1518c750e82543c9fd80571836077c371825b16150a8e00182a18eda31dc14fc02d23fd029668580a51a090a6e05f86bd02d2099c5f88a49058e068c60382ab02bd0a66019808284d33c8413d8ef884cb13ec27e81f58c2248b205fc0072972001c0b480bf18ae452400385e10006505438087090e823c8c2738c7518d21cb40fa90d4817f02fc00385e1000605a40f186bf096e293c25c914d020a53bc1278251282a1c0438481df09ce076412dc1650199094662c8c550eda316a127cb09161a1db458741f583be134c79141df9f7e3b5c2148fba827704ec82d82791ec902fe0039149017e0f7c0b4826703ea04a41d580e103bd08b663b8c6f0eda31d2100c0b1055e01aa05fc0070bc2000c0b48267229a505438087090e82139ca5b8013270602fc068c0d103bf077c51a40bf834602fc22b833b055e0eaa0efc2191df241645309052807b10a401e84d303bd02fe05f8e511d4e3aa47508e7d0c6217445469469125507fe82e905309a63e1a068cea101a211320face511d4e3aa475083410c6210a42e8884483bb39440edcea708523a820dbce51024e093a05fc11f1e423c7c05f8ef88347068c728810f1cb9068e08a811f1d95067e08f8ea882d3001c0278169033e1af40d18131048a00ec603938105824ff410741a382d2001c0278b94833f05a4a5c800682d3001c027800302d21af45f893fb0e82) (ReplayFast.packedGroup 6 0x34421980290b4a02fc61e871718ee0ff4695826304d602ac15982b102a6037c84b4029800e0344020805100be15b43a287190e2e1d0484f843301ea17ac014909d18ae029ca6e8c4b229a426421183e90852426c747813f1e15029e068800700a201042b687450e8203d402f909f0e2e315c52480a70a4e50dc691869d28463c2c1338429056642647a9932108d9029e62b8c4b229a42641db92d918d100a63218029128e029c16b8f0a81eb001c068804100a2017c2b687450e2e1c74695843304c609ac13f80ab05660ac484b80a7017e31dc61e815301bf0df40e18bda817f1c648638642814f006c07a80d280bf0144020856d0e8a1c6438b871d0e820344003918705de1b0c25c84a1095a017c17c914d2132508c84f8f0b04ce10a407480de8133013c12280d320e202a431a87d11ea5017e84e826304d63fbc13f80bf056653441369525206e3d4c84c8e8f07d22c1a028c05101320104068909f000631d439690a32292543c8c780a680a301049e7826b04c602ac003809900820344028909d02a6034c02f9129206e4bcc5f8405f894622cc053405180be001c1318647013201042ff8051080a1a6a028c051116a0102028c0070bfe017c04c80d1213e3fbc2e9826b04c602ac32380d30026005c022805102023a3c84c9037042a4cac3f4879f0f26426c10684bf0d3618a41de420d81a21bbc02085291c463894003869508ce09fc288951d0309017e001826b04c602ac04c804101a2427c003805f18ae31d439690a3041a034c937859f1896534418a420d84d6054e0098045020250ea02fc00301a20264020800704c6191c2ff81eb0d2e0e6c45a826b230a426484f89ff00be515204cc04101a2427c00382ef213a1b0c25c84b3095a0264343878b02a645341c485b921323c2c747842907d2310a06fcc5117fe290406f8f5282a719fc343909d04c609ac05589ff01a6481c009804521320834747889f07d22fa204cc04105de1b0c25084ad096612e4068909d213e001c0018451229a426417a826d01323c2c13384290566054c5204099a13e171c027824501a641c404c937b100624943d090a3092f1cb488842f581a2010417786c3096612b4001800709721284228914d213214a484e909f07123c2c13384290c8e310c35083e905ea460a1c4d14d213214a484f85c7009e09140699071003a02a47a9952507123a3c10683e91b5640da228d09f213a171c131826b1fde02fca9290371cda3a3c2f9805d17da2fac5f48bf517e60814248872b2a990cee5f984a918110bbe020953f000d0106068804105de000c068909f0676010463a872d0662428c61e8c1b296646545bc440f9f420ee6273840e867701040688003045a0bbe3a086e3014f033460d8b0b02de05947d0404181a2427c0018007014e1a1c377833104fe0bbc84e802d22924ddc9389099206e1a4410e8e8f009216e411a8093255e428c4d990890e5a01047d042ef892e029e068909f000610cc00382ef04da1a0c344867d00de03bc1dc8451213a171c0ec824f0676000ca1190a3048a1cb48388c79185e4444375817b113a44cc9bd888d014e1c541bb94d888a30ee40688625086f1c0438494152292428c2738fa12132103e26980cc8773001c1ba82ef81a2427c2198007081e1d04082844d0c8e10dc217942327f60bbc8a48f0b0036012484c80ef1d1e10a41dc8a86886f09ac228801b086d103e06880070006103c20e9377206e07f46178c310eda30aa254c1fd185d125e00384330d0a01bc3129231004a10cc33f868500de189441286ef0cf2098c13580ab0e02090a228c495213a1d04371872904c609fc0ed877f0c161a0481b92f308a112562ff81db0899124e1dc849d0d41124697986d888ff085474744758eb23c2a236c10b1d1d114684f826b1fde500c2e9909903e21fac3d0887d0cae194421185a121361aac84e861907be0fa425e813f1d1d10d608b8f5282a704347a940d181a20cbc21a80d10e82001c0a989550dc6306c6348bf1089a076c30583ff05de47eca11950f18ae077c0b28b0a82a70344226810502a51136492874082a703443a086e308661b8400386db13aa054c21a86c303b6182c34082d907720ffc220c18b14690b6625e85730f9e09fc325824505b110ee743826f1cf910de014859d01a510d641a80d08867078c0f382628863191c89293ed047110be2ff81bf296e099c00d81da883303a412281a283b7079c32380ee82a724c447182c70fa903460ed83e301a231d40ed8153066230f4585841918de167c5bc80cd0837497c60d441986622c2c003827f12aa254c20d8267009e106220dc95512a6191c11c801508334b34496440585621dd20edc0d103b631d463b870f13522f6c1d58b7907161bac60d82c51879076e0a980d1000e000c34e88b50459054e0ed815307c70e4c3b143bd8d2a01bc0f382b12461054e0ed80d1000e2fc40a983e31491054e00180d1045a076c00385ff02a617848b5894b0737191c15988db0d2d054e00385ff0006034411681db04c609ac32382b301561a5c2a388db0e0210648c280d32a4a281c289804d02a50d56198827f12960cc43238239002a52da13fc2630c8e48d20edc0d1180e29241638bf081a3001c00180d10212076c1368687239610741508267059e2014899827f0d8604fc09a83ab0086)) (q (ReplayFast.packedGroup 6 0x3a2008c00f011a1fc400386bd1a0a00f49008cdd1a1a072464192a919c6283c59e400f811a1fc4219800f025626442ff8141014a0f8c198827f0bc20c7c918400f801e41643f890371cfa023400886ab20aa04b4039842f0c560bac01291490a5a00a2039d03720b208447ef4011801e1fc473e808d0d7e00442f0862b00e612c48a694150e021c242564073811a1fc400790371cfa20d448e820480230044039400f811a1fc4007812b0bfe050405283e306a90506226899103b504ae41a803d814a1a441ca8b38801f02343f8800f0d5604ac0828141229225340df8149004a14b401e82b3046d0506312861f0e021c2437d83ab04c6191c13580ab05624d2c13f92a906924f8c121412b828210bc0958025067e027218fc3950d2104ae355862b1d1e426c09582eb94f229c404e84830d0a29d20a0c625000e09ac13180ab0e021d0420180c6801f1894315808d0fe210cc00386bf001e050452784b129de4534082813d282a1c0438484e7037e03340b18fbf03be3f0c3968cf6840b04a404e400f8fe21afc046826b001e050409a813b07560c6434841418fe202340038835123a031e09e81d10139011e0a08cec801f09ac7478fef008e003a026ca7903a62862023d09f0ba6428435f81351ea655549a8400f9fde09ac007804d1f42011c974400fa13e3fbc2e9805d1c46389413582630156034c21080c7265618bc2d086310fc21fa43f58205214245c43cf87a10d5617fc1018657213609b4396879304fe428c84c85dd0872111c007834721120c7c84b4211806a39d2046c7f1011a08442079059206e119c1ff85b905d5119e2079059011a1c04175c74105d64172207c211011a1fc4207846704360ffc87285b90e820bac8744467a13e427497985b90e82428c175c72d05d5103e10894b9081d0ee637b86ff0771103e108808d0fe209ac7108045081e084c8088e170e020fec3a09015027e1cb4468900c881f09ac0228e23213e1c043a090a30e5a0fec2338dfc87f71bec3848065077346bc04a42118fe2001c10890371cfa00c40ae85e1282a103c7c3430d92e2086c10c8ea4834b0ee47d0408d8fe2001c046830d092a0fec361943d027e3be40d284a11f0d0fee24a87f1061a0234a5c905904d604fc098817120aa4bfc2c583fb020a3794396870120b912563f8830d206e39f4018815d0bc250547c387f1000e103e0df840e861b02343f8800704220c3410d84950d8650f409f84a11425125610894b90fe20234108830d042609ac80883ff027e04c435f900d13ce3ce42c582790e02125480a872d06ea3532186c007061a1b0ca1e813f1e1606947d084a193664bda186d4b9213e09ac1318fef008a04fc098846701561afc4f3862b0e021254851872d075635ec04985f713660c32233c13f0b16426a1dcc1a51e1508463f8800708fe12a423387f1094e11fa046c7f109420ee482c84b31cfa01242dc905d0e5a52e48a481f9012a02343c089b3121607fc10844b38fe20ee481b84a102ba1784a0a87010e124524256c1ff09ce0332207c1a51df10ee625087f1086e0124207821b0b724524a5b8095011a434c874852b13660ee47de440f886e01242dc90a32292025404690990a5626cc2074437886e086c10c8ea50bc21c24380941522923aac73383b91d4110de747821d213a178421b44a78952129c00344a98952086c10c81bf1d4912a6747821d037e4272233c21b0432394475285e1282a119a253ce8f1e16087484e85e1282a2612250c7f104d6098c05584a1206e127401844a18fe209ac13180ab08fe127602280d309be025223fc03108fe3fba14cc05d053112160018215043a405c87585e108ef50540d28fc4841b083476581131ca111b6a73869e877b012437783bd0f2d0be69fd874085730be477c4237846e2814501876d19f207f46cb418b8316027202bc057057247ec8a685230f2d119e0d28e6688a706947c34235809208d404a445187421d8a21fcd4b03aa2a42212c1631f0e3f041488fb88847334466a876d19ad10161d0928687fb14ac20986b712310ef62958094873735fc6bc43898742029a1bec47715ba41f4870828d1ebd0c5682a907d050e438206fce8701be3aa216ecea31ca2044472e428999960b7450d428585120a1210bcf61042e3ce217ccee7042e3c7217acecb1e8e3d840e18f3885df070c2f981011ca10b5e86e900d04463a8a147c5f302010a261448f4705063d3a144c28f051240ba142cf5b20a20a1483c42379a7634f43b68d36841b043408e8e5c80833c8477c82871e0d00f601e90df00823c7a0fbc8a70412082c11b949d0b564bb20e1c5f30b9a185c955932281a3034447041538e9e19248ff40d181a2085c10e8e70827b04f459f41018b9a088c9cf833681eb3a1c754828d1cb9037e1438e7c81a3403c752821520ad02fe26481f680a302fc028905b0506420205fd079219a0a1c82840a7aa72160c3b384fd2825017e8cf849d29ad0146148828b205d010621290d4807b4a0c21384231e3100a682a8e7d20a60fec1f28dcb1b9e1db46e84007808200a493580d1000e10cc02880410ada1d1401485a5017e427402f871707fa34ac7118e250a961d0405385eb23c61a4c63084a718962924242909b007a114c02b92d9240900f621f803d2131029e02880410ada1d1438e805f000e) (q (ReplayFast.packedGroup 6 0x1d9c161860d0b4d0406060804f0fe2031400493fb0e8205a411481f90b56169c02340c18fe203140038009018248e40804117a6d603f2060c0c10fe2098c0488008820300f407ec1371fde3a3c111909c818b002406287f113e903be3f880e5856e0eaa062c0090fe21af405787f10d7a252c3f886bd01fa0022030c0c500c23a3a021ce8f06163a3c14b8042801f003c16e40c7a65e1e5a03ac0750419030e2c582d681834e6c00440bd9f42428c187908881730c6452840b5834611d204cc44511bd023606685751c2a1542042c551068e02d434f4047808e2d22039c269088a394446f8f20805300a47384061886a426a023c0b902263d4a014c1f11d41003e0078f1b02163d7a007c121022e3b2a004c7f1001243c482f90a5001e00a4875821b008e018402480731e4a099c04283211ed20f0c05e90f307be0a9453e4085a14a086c792800721e20184871842719ea113c2f6847680e74294875821b001e43c402380611a0a171c046824521c64214039863507be2ea2030d0a50436405c135826300c2000416583df1012467c8b289051ed10186136827704f209ec8678f6921e603a41c68768808f429410d90f1132226342e385f31d5a011c05690f300c23c94133811f0066191c73989f11ed20faca6a82b301d2438c2f695111d264792030c21b00ba43c42e38245210a09bc36c40479d5a43c42e390a5202e011c01a80c321c500a63f8800920be00a475694b900523ab487890a5001e1f1c80b826b010a438c203813f173e549486d842100c10216682807307be100444090da80e733ac8cf848901ca3da2014c00f000e42943e390f1005201cc87180ad21e616ec1ef83f921b606fc792811f05324c541a040738f8e04b468280ad05a643cc40485bb0f520f7c0e98084805343c485287c7202e098c01481f307be1f843f487e322e21e7c40388df21e617fc8b585df21b61e4c871867b1ed20454477402980ba4294878901704c600d40f987e10fd245c43d588df01062224879812d1ed217fc33d90e2801f4294878800f21d61b0c35e85f30b8e086c4cf86171ed2224c43e91712266203c0148073078602348428b4d1e4900a6852821b0be63ab4023889b0e0a42141228f25023e0b4a007d0a521e218ac3e380991d5a003c355802921c64294878919f1ed2039421083c881331f1c05690f30d56438c09682d3101244dc89f81f30f26065480b408d845e17f2039d0a50436098c1e18f6904f2457c48240479d5a43c42e390a5202e00d419b91670fd609ac08a887d1ed218643c294d4801f429435f90f3080e2d3c7b480bd233e012413540098fe20234004800e807b341401e87410dc648043688cdd019a34340b3923f10c6209c0e48c8306a2338c8c98b78801300243f880470d861af4039813f020a12c425283ab04ce09ac99086470562057c024832d03f101ce3f880470d7a002403983bd07cd01ce3f880470d7a1b0c004808d00e6026402482f908460304323849301290306133805f00990266135826301561272039c433000e1a2433e868300de03bc06340478fe2002402394b900e609ac131827f008a02ac1d5834906c501cea5c8374809b0c5ca9e404780121fc435f8025027e00a6a5c826a804b18ac04a4011827625ea004c7f1011a0024007cd05000e074c59e40098022003c04687f10d8605040128109287a12c40148047009a108c00482cd20b239f482b8073048a453477c905307d210a4672404d863e1d8a004c7f1011a003c0088025021250f436184b10052011c2528141027a108c13782790012453402682cd0c8e091435085ab282a08dc0c481de809b3a1c12281dd046d002613581351e72076c0048f62808f40dc747909d025617cc8a681008053003c3f886c3004a12c4a1e8109011a0044136820505a2202444b80291cfa415c039861b229a0fa4829402984da0b444049165226e084444d805d21ca080c2cc8029229a090c86982b3048a00dc7b080c11e3900a6995900e804b1fc4046800f00221b0c003802507c60cc413f9149008e026401490591cfa415c82983e90c3622544219497293210842048ef8805309bc13b804d083200a483c409999a2074c5954047a06e026409540258fe20234007801102821b0c04e8149084602640128e7d20ae047c08a8ef91e8e4b1c3c292b120a6242c1f484df008d0096094826f0d8600947434099a13e40dc747909d0be6171c30b889510fe040404c8245023a3c2a04cd09f213a171c81b85f304ce41c404c8635234104060808fee82931fc4046800f0022050404e826d0292081411890591cfa415c08f81150b8e3be47a394230566417419a902e846309b4108805d022a090c1598f6104623d8a121c2672846013c0fc85c505961b6440390e520fe43a443f8496842309b47538ea50be6171c30b887d101e0b2a102d09f206e3a3c84e805d046105261368263056605241028e7d022a3d1a102c1db022a3ce41478f6083b73a9c7388ea5070a39720a4d09f206e3a3c84e805d0b8e12420a0c6c308661d0436d86e30dc211344ea810502820be48a4801b03b61a041d682d8828304143a086db08661b844ea86e30d8609ac13f80ab0ab2034ca01801b03b61a0430489a305b104ae84f8e8f213a42642e383e9006e27c2014c395071e448420c8316804b02e41d58399071a) (ReplayFast.packedGroup 6 0x18b42db814b00c6024c97b83ab002e15f406682ff225a07fc18284cf12fa0c0c68c41a3804a0bb2093c127021e3d7a012c00503ce001c32086b108e2176c09086b3004a187c2e188650e0206520cfc2131ee9065612683ab029615f4896834906861b3a0beccf919ee1db467941499e163c8477c8149169e3b2a012c0250241057e301847902bb14ec2a5893882933c2c77c82131dcd048609080d70062001c00280a5049a04dc0a4870102a300c4002800707560514157912d099e16fc1a1816f060a1fea0a4c007014a09342ed864103ce29ec05a8669098a1304a67862307ea160426580e10a2208041d541378082053c53d412181ae00c400380050d6209343318041029e027206bc00704820012039ccfd1c790106020807321360bc475140738242049c74740419e160bc47284005800a001c02082530092097ca604041853e010403980d702ba037c05240d782ba01cc0208007000a179c05294150e021c248a484e702920332039c041000a001c12f80d72292094c33480df02560424039412ba3f203b453d40d7800e001402085e702ba5054380914909ca03349ee81ff086e2fc406b89e5015a3f02070c99110c9010600380050bce078c0208b39240247fc39b83950a7a18f438f85a90b8653bc0954041800e001412f804102120b94070807380e6037c81b907121423a3c42d8f0a81c3001c020800505ca0382062cc8519021db46434041800e001412f815102ba037c331809d026e108c02080c482bb001c129800482a3001c002825f0bce1acc35880ed0cc60274a0a87010e1245242738a29029310dc0ff40c78092031a095c2651266460a06fc30d025640da039c12b01be01ca095c30d025504be0cf8f208257057473e40df85a6035c404916501be416c84090e704de226a06fd32513c50106020811f01bd03b60db8e8f1e16048484d40e184be29aa039cf0b00e63be2060cf8704f63f02057ce9303e9017e31f89ae80a318441794005815e0384130805f00a20014669804d026a04ac18a400580a2017c08480e104c202bc13682c1026a04c406082c910124594095800520aa237c87040c18256426a028c05f01c209840578a4f0182014459c839526ca013409a86c1062a53bc2c5898880a3017c05780e104c204140608423027a013402880c5026a02f436083150e021c2437d858b17de4cd44e081b901e603b42c640c1858203c4348405f81c20984057800700be0524669804d00a20314054806b018248048ff83950a96040c1ec84430bdd030605e80a514f606d44c8898d0cd2196c33387ff10ca0c542608727098902f670f827b1c75017e0708261015e001c0a4865f00be1d242c19539167202f437783950b5204bc026831501520304a07810308d201ac1328510825f2ce401fc395007d017e00386630846027402680c5025204bc06b805f0629052605780e1026f0afc1368319267d04ae2c58d0481c30664057c0e102920984018812b027e04c4057804d058204da0a4c2df025505065a981d3180d04de2c58d4a8257038417640ef977e074463940e384b2001a070c00705c20984018809f0d6202bc0708131009a0b041d583190b1626b2070c2e1013e009401840c5a06e41c414390a081831ac431590e120aa41f48cf87351d4502f69d9871f08f61b04238862b0b660bda057d09b0612415204fc3ff206e4bcc84e403188fe00c481b405985e64742004c2171e8d001e004809f25760024003809f018a001c02c809f21e243cc1228f25047642940ca85d10502043c495825d059d01660039017017a429404f8009257643cc057826b00b2030414080c5aa023da2060c09119a5016687890a50ba64aec02c40afa02e429411080af21d5016635e86bf159e2e7c02c8f6921b63ab408a89c2817b002404f92bb013e001c80b90f1000643cc31880bd05c208fc792932901760b7c53d40bd8012027c14a800727364dac0a340a1838a038a04fc007210a43c400480c1214a028441f8f6904e60db48998805013d0286060800721e2421406290a504ce028431a81e10006390c8798275017a43ac2e385f101c234144c79169059620244028807112e3a4443d822b10fe1864388910f03264dc428d949e81c3001c8528e491c8a00241128ead02a2438c9b5800721e6000c00482290c9e04c40b994271ed222fc9ce40bd81822532050c00701824294062908521e2002413380a1107e3da4139836d2266201416582cf023604548718ead0d5602f2062c2630183001c8428009018201b487940c1800e000c17083a1219e0a2c16f82d5087d02f611789628143253435e403d8552244a003c00707c600249bb829e800f002401e812b0012001c3f88090809f0284a5b4043a6ee00ea003c03d0fe2099c02780c505f202940608109000e00249fd81f9296e0e6c2d585af0b4e083c00f806713660bfc02180bd02fa08945e081611f7900f63f8826b04c602ac004803d07c60cc434f8136807b002406287f104c603bc003803d02820aa408b80e104c505063f883aa826f1bbc1318b3923fe527415487212469040695d81f681831fc400480c104d60404095c20b041216ac00981f882031fc400480c10122099a077c60b055a07aa01dc03b1029030600480c126ee002407780c180120304027810127fa082a080c0c1048a1fc400481010726))))) (q (q (q (ReplayFast.packedGroup 6 0x10441b3814480af14ac02b85b929a5035e00080a9000e001431d846b01ae19ac2f3809f0f621a4206bc00500020cc400380170002027c060d23d0181005e347863b0bce005a057ca29150a2a0c50d8a9324be2a02054c0010662012c00380050c76176c2ff869b08d602a44758407223619ac91e80170062011c99e401b83ce01344bf401783c607e400b801b05f61a2c179881681530014003863b009617fc34d849f0fe5012e16a804a80cb1bbc3bd404b8ede0002014c63b03c6179c0ba400982b60bea000c00700ca179c0148007000a0004004804b00ca02a412f80df014a4524334812b029e0c8ca884065809600240008005000e02a404f80a500ca098415980e90cd21a74a8885bf08de02bc2958588815f33d46808ceb078e0edc057406580ca03460228131280d019603283ab05761a7407980c080cb02940038a7b26ae001c682898d00ca458c6758387091e437475183e921a1019631d852b1176104c304806481530c8c1b2404b8012001c02580a904be26d48c040a9800202a40258009000a035c068826102960eac158869d08c64754128869f099e030206bc04b00120514068c0010152001c004824d009a0eac18c80c0818b1b8c1b340c1a5e23412054c0a90012001c04f85e700ed02f68ce86cf221502a60258001000e001431d85db06ca17fc3f98697118a47540ae866a8097002400080070152097c0258a7b064e02d2025c0070152179c025800900ed02a602580090002027c3ed406581c21c2c4c882f2809700240008007000a18ec2ed8365269e17fc3f986970a560f4c88d866b0096019401886fb03c6091ca5b88ad057a004c00b91b107220612032c007000a18ec004934f0bfe000434b87f307a6446c2ed866b009601460238a7a8097176c623801d08e614ec2a2854b00b21d0c00c80650771002616f80050002001c31d8009054e1a6434e83d72a220144129804b01a20662025c095280e14ac025840a80130b7c000800700a2094c3ed80090742096415c810d04820b541428a9080a3001c00282d506c90046008812700a10006003865f0cc6001435386a30d5202f400080c100ee053c054813d01d2133c06281c50839030600380050d52197c33186a300ee062a054c90d04c101de04f80df005301240fc4001817a001c33180050d461aa412f824d013e0004084813107560aec2118029087602a41378fdf00ee415a054cfeb20fe01de2e6829c805340dc7f7909d051e3a3a000c0070cc6001435186a904be027c060866502fa02f4054824d0d4e18ec04e8001084604f4014892307fa050c21d40298d4e1aa47128e23206e426c8388283090212342459097131633ec674806b10ae11bc3e54001800a001c35186a904be027c331809d0182197c353826d13aa1bb40398367027a01a400082cb101244dc014812d00ee0f82000c09f206e3fbc84e8b63000102f6003865f0cc6001435386a30d5202f412f824703f201242a780df016a027205ec0070cc6001435386a30d52027c06b826105ea043c05e813905420b4c211880904f244dc7ef8ba120ad043e04f82f5021e004206bc005000e1a8c354809f0cc609340268423057a0e4434840c19326265c3b68988817b3c2c77c815f1e3901a604a91b50a5601a420540af9e32414c80581c321a501ce29286dd0e1500962e68490803b0ec41d98a008023046c7654005800e001401293f500220a8c896401181ae00440028025000e01cc123801d013e0a8c669401d81ae00443f78073000a001c320802527ea091c0f391ff0546518411c8cd3003a0054049803080e700140128073000e0014320802527ea079c06b865f0fde4b4c1c98239002a3a4c3b08825072a199412380bd013e02bc1ea83cb024a04ec9b240bd8fde53ba039c153055e2ce2028cf530222426a012c007000a091c0038005049a009406b809f018219040f380a5132234140288b3d0292062403983ab0afa073489684cf190501ce01280c101ae001c002824d013e3414052866903ce19044c88b3d031201440a48195026e04841d58151055e1cf48968cd300e602f41a34189813e075c53d4149813e341417a81490272043c09d8a7b19a649e4977410f821e04e208dcf0b02363c6a028c50f00a103060038005048e001c33280c0824b40dc7f790a11ea6049484c4139813e40dc7f781c3213904be00b82fa8183009406b809f0d8203e40028007049a04bc25284b7018204e40a482f50942107450981a50642114a060c025013e04f40038005049a06540cf814501620eac157912d0846133c9d481070312007c0b580c0825f001c002824d01f2009406b809f02fa0274097809507be068c05d841c8347027c7858ef91dce3c741348000825f027c0ca812f033e047c0568ef8833f39c473e82ef1d49065604f90371fde0bbc84e405189fe1434028870a82bf4c74765412188ca02da07cc663000d00960038025048e0012012c007004a035c0af8669014a03e421e8701032903e600380050242009406b824d02be19a40528e210bb61c040ca930529021004025862d01f24c241e64195845a1d6c12d816f03fe27940cf93dc82bf001c0028121004a035c2ed86410cd6068c0ca8407097604e40af88ea832b4bfc00385db000a1904335930703ce11c44328701036a188c0ca85c2836b4bfc00385db049a) (ReplayFast.packedGroup 6 0x3c0b44011800a01a2005c0070cc6002a007c0b5049a00ea005c007001609640038001002e0014005939b0045002e00280170002001c9cd8011001e006c12082530cd20664061800b26ee2a3c209837c8037003c5488a7b01fa091c020803a8023001c0008017000a4e6c0f286690cce196c8fc94cf09820ebc2c0919b0c164fac2a29412800b0b54000800500ce006c00b820f0c1a031c8da8064800b004439b80170036001c002825f01fa012c023809c800b004439b801b000a005c00380b50096027407e83b5048e0b0c1c882ab03a607a2025c0f90021012605a825f01f9004600d8007009202d412f80fd00210126002801b002e001c53d8ae901fa091c51682c30722073453140058036005c00080070c160014353868700c20004003820f0026460407e866301390016003801b002e0014011c25f01fa0142008c01700a1001600082ad000e18ec00b80b504c2179c008800502d1006e00d800103ca001c35187ef29de005c01186b30d624df4030809d2706004c3028659099a0124720808880934604003402381f2006e16a8007000218142ed862d002e0794005938326fa004c011801b10ba012c030818702d241bc8ce8049018a1d0a025c00103ca001c2ed86052706008c00d885d26fa005c0258169016a110c02f866a80974e0c011805880934e0c01185db00c6013c130401ba706008c30285db0c5a14ac0f2863b115a4d3c4328310802f001c00b82590091005e003804904be006c00b8085049a00ec03586c1027e03f402581050845021603580070092097c00d80170d8204fc07e81730d2101ae00d800700021ac49be814c802f006c00380010c161a9c00b936d0299007e17986f28037001c024825f0002006c126801f003601a69bb8000803f00ec669939b022d006e00d801f054500960f286050bb65184316401f804a000200dc0070092097c00080cf049a01a405285b5041e007c033807101fa49e42ed862d0036542c161863f0c7a0e2c0a680c9034214ac06580cf07f21c040b584e701fe0232034c049000201a43f7800700b2196c33381e510ca032c003825f001601ac07e8067027e4cbc049870b018a102a035cd05167a074c5f840598cb6199c0f286050c5a442c02c852b10ca133429b831080d3000400380058c16196c33381e5271e067400f802305f60012032c09104c1012616f804913f60002024c00101220122031c64103ca181426580590a6e0222024c261121a0512020d29700264e3a018cb6b16d21db45b24025856e1d8a00bc0e50001004630581e50d2a023a002c86505e602f2000c007002e197c0008005002e1a143438011000e1a9c024810329fe16c433f863b104a3a4c9384011800a001c00b86a30d5201a404f80010d0e004412680490d0a1a9c0268a6919a2333c2438f5f21ba403482a80d9004900460248001000a005c3428687000e1aa4020806304c226540038005002e1aa403186a3013e1a9c008803080c7000400b8041009208d2020c049002e000400380050d4e16c434286870d461aa431d804101be018c13088e900620d8432f8e9280630004002801700921a1453a8a79000e1a9c35186a90cca4cec0184063800e001400b86a7009200042d886850d0e078c2f383db00c60e540814063800e001400b86a90d46037c3538041009200043438a69048e0132024c001000a005c34380070d461aa4032804904be0934098809f009a012e3d89364809301940008005002e1a1434380070d520124031806900960982034c065064e001a032c001000a005c00386a90d46037c18f83aa809703a40589291020d012600b8007000a1a9c354814a8063426c7af90dd1ce6415200dc63b019e542a00bc01708a2000200bc0010b060014003801b002e0194024804b089200c48da804500d2008445683fa806300c43ed40578c7617fc3f9869b08de061a025c00500360124032804b0002098402b833108d9015e018804114f50126032806b002e006c0258001000e179c12f8247282a1bbc19881f9229201244f480ed145202bc026805727ca1b9c38f927080cb005c00d8001000a0214067806504c1021600d80070bce097c0fc8049029d01ae00b8669000d01961d583f10295005e00d804b0002001400386ef0662019400b806b013e334c6828a7b0ffe073c84d905519060fcc13b8279072a49c43248f6a80d71bbc31d85ff2a161fcc34d916f07a614ac38087710de614e423991b1034e01aa032c0010662012c0038005002e019404f8b3d19c603043bc8d0b0a4a340466e8077a4be2de2032c3310c7617fca8587f30d3614ac218826101960c04a1c813102ba475200bc3310c76179c12f82470cd648f40328077252e005c66993a900990196198863b0bfe005c34d4057a7ba07fc137907b1f36134c841401b8096000400380050c760cc40548057003610f422180650d36130c29594d3077a539c34f826080cb110c235911b012a037c05a8a7a80371bbc2c180070c7613042f794cf251a1a3c91e870b26064f8c03b801b05e5015e00080a90096001c002863b00ae126434d85ab0ec601dc18f4057800202a419886ef0096160c00380050c76035c34d84bb0c1216d4032852b0e2e45bc39e86e300ae021409a80e904c10216070813f04c202dc34f808524b2387c70b8e0f1c46383448b820681c3)) (q (ReplayFast.packedGroup 6 0x12c02c8601074e4b6406684c70aa6548423d852904aa00948e480370e1e018405d81d106d2018c28b83b70066059c3699251242e218c5b98a0b170500ce5b0803316b5018e2bd8b9116ba2dfcab78b6e80c3009429482552a4211ec1d392d9019a18042a9804b00b2472401b857b098e017c5af8b9d171e2dc40b386d307a2145c37584d910c6209c437919302ee32245c0405f83a2012a01bc037017607445d78b9909ae2da202cc04b234e01645528b79145a01768a983691589016e8a98369158d0166a90849b234e012c2bd8601074e4b6406684c70aa6009402c870f16f2016c0e88b67175a105c1b48b890326512c8c9405b83a22e8a02cc04b234e14a412a81d1178101460c9887480970164524805916160e9c96c805900a2012c066852904aa016c1b4804e80b731346178c1d00f605ec0b6405980a215ec1d392d9019a131c29482552392016451c8a4b148628ec51f8a1523de0f44375817b0a2e443202cc3a725b214a48e48051009615ec300853f019a131c12a802506d2010402c805b15f62c1457e8b010da60f44aa686eb0a2e21cc18c808710c5016e28c805702ca47bc434886d10a21e8c02d83b700f60fbc8fb8c2680b730cc92f8c2280af14642bd84c71822303460a83b700ad01662bd84c7161a51546268c2f18c6146402bc17b00f61bac5444051874e4b648d380cd0a5209541b48c75009f2c2c60d80771879012e2bd8529004a3094375804b1886013c8e48c56809f0e9c96c80cd0a2e00946098c250a52095462c84c718a20f4458191ef02f64432025c025234e315a024ca430166213a01fc563007d01063878715187d00fe1db85170da6232c26a403d882e11f4216403ba34e071c6554033832600ca01bc1d1174900d64288644806715e442994308053064c2bc40258ad62672011c7530eaa1c3c38a86eb1b11007e38a83388037006ca7d8e5a803704a408c81231c95005e03f833280234a8407b400b801628e2007c6d305d2206a005d1ef1451001e0789466800b157422a400380060014000800700161b2c1298ac88017000c0008ead000e3da40058001000e000c1209085001e000c00080070036094c0a3400f80023da400790f3051a000c16a82df14d1003e001806d0009002e0858034800700047568003000e4294005821f202e179c12f941503f5002e0008005001e002c7b4400f802200048528ead000e045400f90f30502005c1688809100a44dc3d487bb001e00cc875400f80b6000400385db0d62438c22c800f01ce0f7c1f2809b21b63c9422491f4803f045402d8001000e1a9c35190e3003e43aa008c005001600048528ead003643ac11280051ed2045400890f305020b444049137002e001c0008032802f000400b40118002429408a805b044a001c31d860b257654dc00890850146008c00090a5000e097c0148f2508ae0092019c247066e405a008c60b04da09f413986990022433a012c9a50f6d008e80b8e85066d006e00080051c9239140444017a14a233c8424011a10a0e3c01e400580023ab4003905f000a004435486b321e600cc87540118002417c75690a504320044000905f1d5a0014852801721d617cc10c805d000e1a9c871812d07d64c64169826f101242143d4824d0045005e10c8001000e1a8c35890f30036438a002c00120be001400b802521d500ce1209085006600d612c8f24806708740008007026620ea012c0011d5a08740cc4017800a0004756905f000e005c1209085004a43cc0718f2505fa00d2012c001000e090484285db1d5a0a9c01d8365006e11ac02b83af004a0a9c1d0897f2461005e002800120be3ab47b4801721e6000400382591e4a12140008007000609647928033021604cc149805d26be1fd43d587c10142020200bc0011ed2001482f8ead006e005a01dc5ff05aa22a200bc0070fe60f7c0008259002e3c9201bc001000e085401ac253202d005ea588001000e1e94120850721090016000905f1d5a429410c8005002302b487940058002417c0028ead214a086402e801121d617cc00b90e3025a007e1f582d3268a003a00bc21900ba000400380172632042408f93571e49005e000800704da09dc13780172a21004600090a50432017400380110fe6438c1ef812d001e1eac40682c904da09bc1b29085066244b2007c001000e20e40418f25006a097c80b400580023ab485282191ed2045413c800f21d6001404c90f2801f000485282791d5a045410c844512090016003863b00023da48528ead0bb61fcc2ff8005001e0074295863b22360f4c239930d081a1bcc00f86e306ce5032002c279022a086400080050f562034164402585064c42011c8391e49006e096827b0131005e8679085071e44b2008c63b08d617fc007d2730d2d00161ef83f9111200dc86d40018002003c0d98004801f0004002800b856a0eaa002c001001600149b5400b801e0b8400780110016001400b8001000e09641208389053605a403a80f4801f00443f7800b000a005c00081e5000e003c00d80a729de008c05a8049049a00ec01f40238022003c0008007002e0014005801b014e040401d80b9151e073450d401b803602d4030824d0d6200ec0248422803702741dd803b048e4e6c07e400f80221fbc0058005002e0004003800f020247fc01d802519a60124548400f8536) (ReplayFast.packedGroup 6 0x23e5b3893d178502365a18b57251e2d1a045cb5d17362dbc9478b7e811314fc448404380860132043cb4516e62dc433784e8807f0e4493c803f24f902161b7819c804b0b8c0124083800a26a2040c52b095501ce376807280fb0ddc195407b86be0c6a00ec01d09ba469203bd3750412060c8ec40018002429203ac69d17862d4c59e8bad0cde418a036c76b0001007e1bd801e80b71c5402d406b8cca15840b884b10dc901a636b8b8680cf2f3c0e68afe80af015c0ea81d31441018617180cb00c101961bb837b25cd018e03181d303ae2932031cb0f03aa28c2030c4b70115017e1bb837b1689017664c81c516ed016e23d866080b307244cd40578b462bfa028c041009f4de45ed404183924be201fc53f09fe1f7201ed3a703ae074c519403b839a074c5ed403780660f04586403383a61f7a012c4b12ae1001600283a7004900a650b8b1b163a157c58f8b210a2e1b4c439921710c621a442c88512a961dca012c39f0ec5002e03e845c800b00140058025038a01040058005006e00961ab83a7004a00a41978005001600cc01d92d9019a131c29095090a52331c64b816724a2218c43687d706d2329438981930af206b465a80bb09464724578403b995e07145d34033874e0014019926f2396376a019c00b000a00a40198037838e0714518403394ce00ec662400b800a002c52691cb18ed002e1d392d9019a00141978c79183e1b4c0128c5b00a2313c439886310b200a45ef8529243231948e48c76800b0e9c2c38357001600dc006950925b2033401f8033038a013c38780052396128c1b48bad0322131c2b2803d0af2015c6b1400580160d5c2c3800d009e00dc1d392d9019a00fc01981c5000a14a402c91c91459016638781c506d2289c0c884c70aca00f42bc8a9900af218c04b404f801600fc0e28005065e28bc8e58bc08067002c01f8191074e4b6406684c72a120d5c01b8565000a00cc19780572396128c02c870f1ace374c0b386d3009d01661978033001600fc0e28b9880af131c2b28a9b15aa059c369870f15a606ac566804f8af21f4c43188c300b606b201fc3a725b203342639509001600dc2b28005006615ec1978029007e015c8e584a31986324c6588167082e4944431804f06d2328202bc029065e00cc002800b007e0e9c96c80cd098e00dc2b2857b14a629940b38a6324a206ac4318a5d06d2105c0278a56807f29648e58ca6806f002c0128037007e07145d1403f806e00a40128cac806f00140058029004a472c52d81c51449001600581c70016001401481d11649001600581c7001600dc01f83a725b203340e881ab00522c7c1db851701760014a1881131332214a01fc00b038e00cc014800b03a22c6a01bc00b005200940e881c71639002e0058b0b074e009401480570016315c96c80cd098e54242bd83570a32017401b8bdb02f229242518c1b007e05948f7886318c20f4402c8d8c806f002c01b405d8066312c005c0572396285402b8029239628cc0128a41006628fc2bd83a706ae147c0bc92d9065e06ac0668a4b1486131c1e88a39001600fc431884f00b31d2c437405780ae2c2c02b83a725b20334a84847b005200940d58b0300b22bd402e83b70a2e2c1457d80dd0da6117408e921680bb00cc02b8b0080b30cbc586405780520d2c0e583a7004a00a401992d9019a14640d58059065e2f745e88bd50e3601ec1f7884d0c3a47bc02b405982120c72019c03300b20e9c8d3926f1459016e39d842909b501660288033038e469c0148b2480a300cc8d38b0a806f0cbc63a4033806e074401940378052469c1d3926f14c60714019d1a7074e49bc5248029234e0d2a014c029006600dc020d1cb178500de01980290a5200dc8e48bc2806f01440208037006600a41d392d9019a548423d802500b228c45cd940517622dac05d85170da6485a02cc529006600a406a4051806600a48d38bc2809f1c4c0284041806600a45874037806600a40128ba6806700a41d392d9019a00cc01b91cb06d22de46e4925f1b0100de1d392d9019a00dc014803303a22aec554925f0a8500de1d38029006630c496c80cd183e497c1b48c40806714a412a8c7903a2178a014c3a725b20334014926f239600cc02080371615012e5b48b99175e2d540b39340808300cc014852904aa0da416f86010a7e49f48e593af074e49bc96c80cd00822de4375817b0096247c6dc91531ae1012e6b391531b5d0106020804f189a30bc631954d181100ce01491cb004a2e8c01491cb074e4b64066852904aa00941b48033009e36cc5078d6a806731646ca8d6d22a636d2014c3a725b20334294804b00b200cc02d8369005247245528b7915a65524562402986d214a412a83a725b20334300804b006600a402d8a2f0e1e15ec2638553144e287c510956f1439016e0148033004a2892014c04b006600a4552805d16f100a602d870f004a14a412a83a725b2033430080590066012c02f851902c615ec263855323920da4030925110c600a4375817b10de0f4454f9153157d00a655880291555018654d8aad22a62af202dc04b006614a412a8ab900b62a9a02fc5190af6131c56d8acb153a2abc8f786eb02f62b64431886f23920f4456b403380b2012c1d392d9019a0094019805f174600de5bc8b9713ca2d9c9288863104e464c1b48b888067))) (q (q (ReplayFast.packedGroup 6 0xe3403b835f19b6345c4098d5b06fe028c3b584cf1af20164170916c80a300f400f833106d2026c029403d80560e340cd836904e200ac00f8b09066231cc6388bef071a3014615807701460dfc0fe876b045a133c170916d148d007e015838d03360da4138802b003e00f40288b0d03ae292c0408c7480a30e3403b801f0eda01441d482df0332022c40e876d01463452045cafd15f20dfca5e4051871a007c1b4805107561e345f84051871a007c03b876d00a20da41c683ab0f1a2de43b680a30281014657b8afd15f20dfc810878d161500f6015833106d200f416f8062807b007c1c683ab0f1a31da01bc257161900ae1988369006e08cc16a8051005600f2029c06d001900f61c5834d05ce2f646388c7318564a7c01e4051806e0b541c5836900a20eaa01ec17f0702219c74e403786620da401b803d005700ac03680a10116165201ec037011a0cc41b48b0917de2f646028c7112a231cc4a783830e1e30ac02986eb03fa072caa2806d0e5e0aac411822d05be235404e875718be19b41f684a50d821afc312861f0e021bec32c912320ca410c3678275068640c201bc0a5007a02940208525011a0da404c8037011601b204cc041099200dc0e481d3162e2c5458981fd01310296198808fa666023c0528bdf0eda2f72052c1cd049d023e0478bdf15ea2f240528bdc811f023c4d080a7039a2be2053c053039a2bf2052cbcd014755141bf87e523f902661af8e4929e9014e0bf80531d390236198805101321dac015c00d011a00ac00640a1977a0d7c5b2409b9c020d7c6be40998f1a31ba01ec03d267101463c6805081272f74047c1cd16190166551835f15d500c602c8030811b32441af8cbe81170d7c4be4059a54626c44bb8b08805700ac4be403da66e27ac4fb4031807a07a45ec402b86be4e32010c0a700621ddc3b180210b0e026c1ae805903921c4c02087770ec60dc400f8901011a074c58b88fb162a0d3c53b882d0ff200aa02cc39f00d900c604d81c9014a0724047876d003e4bea015cb1d01162c6a010c1d50392029401880410ade007c3b6802114c623944738a67078a0162010c76d008215bc00f80cf011a19944c3947d1342247433f86ef078a160c2b78059004200aca39818503de0f7405f4059923a149439f815928ed00c6050801f00b20724020856f014a0d740c9804112361ddc01691ff0a4a007c2ad858703a625f458b839f006101060ea81c901320724051809306620104082801f016602b466340b380820414051876d014d028e0e48093019a0cc404681050a2a007c0e980fb1341024e04d81c90082033400f80a30126246c1b887130a2a007c2ad858703a625f458b81670da655cc1a740b194a6299c8a98a548147028c056801f0127029c0828092815b007c054c76d1341028e04c80a3020a0292053c01f006d029600f93928147145400f81d3072e2c52020c01f00810286047809b803e016204cc01f0127074c50b408f8392023c00f858703a625f49478b16811f007c4d0408d803e4be2045c48911ad021e1c8801080eb16149ba8549282501be37891bc803f074c03a838d123601bc0ea8075071a007c3c38a2c80df01bc00f808680df01d41c6891b00ea0e340cd808b06d616fc3c1871d019a05bc1a9806f12d2059c0d483ab047e3b7a045c08b003e12ba045c1d500de007c5188a1f06be01d41c6858705da1e34045837f14360da447e408b86d2433a03ac981003e015c03a858700de0d64036801f06de021e2c381d5076901d600f805700de007c0ea8063251e287a037c01f0b0e0922018c2e906e21d744668d9b2179007e4c0801e8047447c975401f83a6007c3b584cf00ea041400f802300e601bc172855b0b0e00c45e28b8d16fa02441748087007e03344af851515cd021e082809103262f143898b7d16ae25bc09e40318ed601cc082855b0aee1db45d7929517162dec0c983770e2a0d148c9866d0cde20bc0128319174a4a8420b82fb1c4e14d2011c01f00ea04142c381d30061007e0e9807500e601bc172801f00460e440789561236e00fc00e80cd096e12c40b3808b238e08f2011c01f00ea01cc2de802301031e342674023820a02340118bc5171a026c5be4073894a01cc286818101d501ce07987ed032d008e3c6808d05ca04142ad80930046243c5b68b8b0dd626dc38781b108b62e04066808b096218ac27083bf00e602049154023811a024c337855b00be1c541a28023010e2dec46988d90362183c3fc80cd2262055c368808e81272dcc9478b82803f01d4172855b16d6007c8db809916b1007e4838b6b121201d4172855b16862d64375801f071a0b6c8d28b61136e116c5af85d516b9023e270808a803f2dac2ad807516862d640828b6906fe47f44698eb516b6024c0c9801f044e183ca41864d120e0b940478b6101e6129400e839f0085023e5b58b590dd6156c4db845b16be137c045407583a601d4047809f8f060dbc0b9408f80ea24a45b38bc316f22d4c5c4835903261c544d3407580ea133c047409d8dd60dfca8f408f83a62f0c5bc8bc10eda023a04dc09103261c4c4b78b40811b02345a2407583a6026c1c682db236e01dc03a8b7881371dac0478b7881331bacab0839101e2007423d890916b600fc1bb87152aca033204bc03f0199024e5ad835d16d102465e2835f16d5) (ReplayFast.packedGroup 6 0x3340b7807680570024294878f0016001400f927713561bbc016953b0ec2167c9e89521224203340b780370056010c1ae8047012a539c94491a70ef2099a021c1af0073105403b402b805602bc1ae8042806f1a7c00a80ab10be0c1a013c1d117150066013801903c6079ca0680d30cca098a015ca57038a288200dcac7038e328a005c0090afe007c3c7852900160e8417082d51236167c01e80cd02de006c61f8c1d161a0cec00681651f11006e0028c3d001a2c2c20d8c0d013625d2005c0090f1e007c005801b0106167c0668329007200ac02b8031961e2bd457d803715f900ae0158afe8037002c004801f0afe14a43c7803d000a167c1d593d1019a05bc21580312392469c04a801b14962c3419d82c700f239ea00dc09500720b1c025871300b201e4747801b1cf501665878afd16062c14aa68b0080972bfc6208c35186e25e46194039947a012c50a4031807200c460e8b0d067605947c14031987a2c2c60d816506b63e8200dc1fd0135002e004878f000a007c93b89ab0dde00b43b0859f27a25484066912100620ca402c850b0d6a469c33c86ab012a002c91a878b0096508c00d40599616012c02bc1cb1796497c5e6404b9476497c51c4045981607f461840378dd62cca005c00b142900c657f8a3d0057072c5e7400d81222fe41bd8c308013007c00683a105c20e940048c6f1236014a004c00d05aa0e9417083a90742007c010891b00ae00ac047804b25420bec018891b00120922018cc09185e1cc460e400d803e011401b89ab00b2014c1cf803b001a018c032803125ca092407792a105d20ddc75b82fb211605dc094812303823a6c0688f1480cb0ed45768aa322a62ad2031c01f00d1011602c894f003e30ec4a88a4718e200dc61589ab1832022c6398b0905d20ddc375807924862ccc0368bd9073e021c95082fb1d36422c02281231e29016600f8037004201941d3839f1356015c025809900960234124805905d2018c39c837724862bd481090c311ee23e4a4d801080cb00844d5805700960264010805700960194046cc79185e30749218b0c80cb092400483910061002602c835b05d2018c39c83772486255c57a90b7031e00240de404b8556293451d8a392486285201bc01f006e012c1ab839f00ca246c006872525ca02841638ac3076a2bb48a98aa280cb291c6158c05011a0b1c0fe8064809700dc176801f0f1a0294053804b00a5029e5238c0501160b1c00040a59236014c5238c2b180a0b1c050c1fd00ca0dfc1bc4065a072229c9bb937520e642a41468f54806f007c010803700ca0e7c48d80a080cb00dc00f802100ca012c050c2ab0133075c1274065a53e00de00f8021006e0e9c1cf80650132246c0489021162200c201bc01f00420bb43c680a1006e0264025842b058e292c52680a3142900de852824900ae0d6c01b40a185da1e3400f80211236023c2c280a10132024481088a726ee4dac01e908721fe3acc29582750511028685590a50122026e6178c2106b6303204cca3b058e2fe2048c09106e60dfc620409197f60ddc605408d985630141b98c3a80cb0e7ca78891b00ae0194031408b98e230ec1ad8c18805700ac12740859856301461d952b1831014e01d805280b3075c57e404b872a00c201dc03b1b860d646bd403b86be0d746b0401f803e00ec3c18351065e1a4201dc0590da2012c16f801f06d2021419785bf019a1e0c1a8810515ca00ec02094f327e62eec0e286c51932330443181fd02f623fa02cc01f0096041402c838d074620cc2b68571007601044188bba80772c2c01d8c6e81034a9457d4059803e012c16f8369005101464eb8c908097007c38e836900a20e841d480592a36090433b86c90f32012a02cc3691066502c3a04051803e0da4025838d0051012e00f832f006100a63c183aa803f0da4014838b04664afc300801e805300a400f8c89030613fcaad92990a120e340cd836900960ea417082df231a165c29e912b257e4704299849b07521c2c20285af0b6e18b2025c029003e0da45da4029803e00a402591cb17e22cf40e28c8280970da400f802905be01442cf80cd0afe012ca90878f0a52472c25a816f007a01640b181c51926330c03bc35f24263e847c3870104363ef202ccc7524f6146463b8c1b02ca47bc431886d0f46063403f8bfd103e55145bc404b86d2007c01482df00a2167c066857f00b254843c7852923964f4425184b502de00f45928b7900ee02040258ba4810306445a9870f02fe22c44108ba313a22eb203bcb570122117c0fe8f8680b3472c5854051871e1df41d5403d84164e6ca0985ab0de211843854029803e54842cf83310f1e4f4423d8059007a01dc02891a7035607440e38b1500522c9a03bc59f019a4f4422591a70356107c005831d03962f7c5e48bd512f22f42005caf516062c0458280db001500f62cf80cd27a200f402491a7035601dc0e280b914ce296c52e897914b101de5188a1b144e28945178a1f2a9e288a01ec59f019a4f445248a41142a469c0d5803c80b30da41d582e108960124028c1d1038e2c92024ca2d038a298a01ec049147d00ae0eb8168803f0da4015838d003e08cc1a692bf0a9a237200fc03d003e00ac1c6833106d2014402980770116341c6a68da506fe07f402c903905c237f202cc2c71bfa020402c408b8142)) (q (ReplayFast.packedGroup 6 0x21a2008c1651835002e16f877907261bbc8ff83f7224a099c131894d01961e5a003cc59184a497c609400382de03340038003171207140058daf001b01fc00b83b709e644d2005c5290f1e00142bf8db51936357c01c80830079001e6078aff184230cc61a816502f6005a001c41512410006004801f000204140038003067a001c000804106de1e0c0054003800e000491e800d00822714003800d008200049f3923d00120b7c00f80030cba0d64028400d86020002003c009000204146378009000204145f88009000204145bc80010012001c04f8009001a0002003c011001200041b782df003e001c2158028800f007c00482df000204140088c3d06de004c0fe87830036002c0b78015183631dc58582e9248605940368f852966001c7ca83131edd0056104937500e206ec03a87030111004e603839d187a02440fe8c1b18ee0ba4192882311aa536c1d54011801200040828c6f000248f4004800d820a013a003c12f255d000600f8001004200340038ce11a12336c66f91531675001e0068001000e007c0108dc31c0235ec6d291531779001e00f800905be0004006801100261c4c0c9802100a60e7c01d8567000e2ddc6ad89c91396369c0b091a5067a01cc0308d9900d6362c6c8807f002a347c93c803f02ee005c066401588fa147c1bd866f1d0213b427a87cd0319001e389819300124a8416f801502f60064ab0927901e2060c00e89bb1afa00fc9f0807d019a001c3e6851902c646ca00ed25f22a60334506803e80332adc4b78d7d1af222c403988231ade235404e401583262d945df896f1d6e4d0c55b40138012007c0008021001a014c1cf92a105be276c4ee8dc5234a1c3c00a8d85170e370401786eb02f601846db8dad00d636c4aa6891f012e34b2008c0110042017400981c50d1a3242009cb651646532c5df401180421972006c00d13021a42006c9ab003e0004010803b00120b7c001c02d0eee246c8ff839f26ee0072000c01900120b7c00f8003130200043b5824f03b200344ac8c2f18f20ddc3758715220e31d4410882300e62354631809d0eae3024336803f24fa0094066818f13a23162006c98100020764127858506b601b41cf92a105f600345f78951185631cc92f82e906ee03347148525007e504c042400d93a61db45fa8c3112b6497c17491a5019a004c01f8209001a011482440019302023400081ed15f6303449d8937183e028c1bb86eb17ee0c64008803f01e2137460c85310a3a016a000c981011a1c4c2c2835b004629fc06684c90a4a009c9218be5127e00fc0069413000240841d3896c804f13242c28bf518622574174803f001a504c022953500030e8c1cf800080472bdc5878afd06ee20a4174895711aa063c411927d064a07f457c40038032007c0018023049e07640138c71011630ac6398bd90e261bac1624027815200ca011c08d0062008c60c80271855008e01881cd179a2f7c9218bca8007007c348801900120b7c0168777123626ac8ff839f26ee000c045801d80da0002001c91b073e1ddc00482df003a000c036401d8002000e049835b01010006000800320be084c10d9017297243aa00cc01f17ce250c4a08c3b187e002416f8c0f15fe308400c8c410eda028c0e68bfb179e0e44078803f003a033423d802323dd006661d891b072a019a004c02b0012006459781d114d9006600c832f005600640048037008e01245dc89670097454c92f8d0e8093064c59f8b41165a159c389857b1d6e464c2778b3d105a53ac0d58877166a105c59b4047803249dc004879a806f00ac004801f14de0744598402b80122f94015832f003100ae0048019003e2f9c5f98af717c6497c5dc4027a48631ca00cc0190012009c0e883ce804f0024220401984960026004832f00320bb2005c4c90a4a15c4371930709ca1b7c271800a803300243c1836f003e0b8433180190e821c0438186f90dc21b6c49286bd0c8e277c4ea9235002a1e5a00dc78306de1ca406689f9099214942b886e3260e139436f800b8e861d04960947300aa442c2a08669243e05540374009803e002c00d83a105aa002448d8027006e07440c98bc516d22dec5aa871506b225ba004c00900360ea496c80cd05aa0b841d0800b0afe007c015804706ba14a4a90816f007a01240e8857f0a5200f496c816f2a420d740668005038e2c9492e92a12a220bec5b381671f723e1c7e08faf00be0a441748d2480934b6400280af00924974a8884251459011e56281d1171100ae1d0891a8037002c004801f0f1e00ac00d8027006e0744021c193178a2da45bd871506b23adc4b7945716aa020c593403795e62ae45179153154d009e0138ac6803714a43c7800524ee26ac377802d2a761d842cf9521224205bc4818037009a006c1ac924c80570024005801f0056010c02381d106ba14a43c780050afe071c02580830b3e0eac01e80cd02de0c641638fa1206e059c0fe8b5880972c545948b1723260ba4415881900f62ee2023c01f0012002c01580430e260d740c985290f1e00142bf8047038a02c4041859f075610ac01e80cd02de058c7c3807703fa2a5a023ca1d143e28c4375896f058a286c0418a168087010c0e885290f1e00142bf8b5b038e2c64041859f007a03340b78038808714a43c780050afe288454c8161038a295c041859f007a) (q (ReplayFast.packedGroup 2 0x1c6718b3d16f2012c66e400797ce2bdc5f18be524be2fca001d52108f64f4419780cd0006001c00781630022004c0068d691bba454c6c7401382c62de40bd925f002e359a008cb791ad6454c6f4400f865e1e3c021835d172e145c5bc8b6713ca003a003cb0b000e1464625807f076e00449288017006a) (ReplayFast.packedGroup 1 0x120b7c00f8001000a167c066878f23961804197852927a2548493783ab0a7a154c251800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33584 : (runProg 6 (evenMask 217) (s33584,get4 s33584 0) p33584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [18, 24] [40] 0 0 (by decide))
  have Z6359 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7439,(R u1 Z3 1)⟩,⟨Z958,Z4676,Z958,Z958⟩,⟨Z1879,(R Z5108 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z5868,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z162,Z3756,Z7602,Z162⟩,⟨Z1158,(R Z4813 u90 90),Z1158,Z1158⟩,⟨Z2053,(R Z5203 u84 84),Z2053,Z2053⟩,⟨Z2819,Z6800,Z2819,Z2819⟩⟩,⟨⟨Z349,(R (R Z4060 u76 76) u84 84),Z7849,Z349⟩,⟨(R Z1305 u90 90),(R (R Z4912 u76 76) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2232 107),(R (R Z5404 u56 56) u84 84),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6956,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4264 u84 84) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1591,(R Z5004 u76 76),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5649 u56 56) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3302 124),Z7201,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,Z7467,(R u65 Z26 65)⟩,⟨Z1002,(R Z4740 u76 76),Z1002,Z1002⟩,⟨Z1943,(R (R Z5127 u78 78) u91 91),Z1943,Z1943⟩,⟨Z2660,Z6368,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z205 1),Z3813,Z7657,(R u1 Z205 1)⟩,⟨Z1181,(R Z4832 u90 90),Z1181,Z1181⟩,⟨Z2083,(R Z5264 u56 56),Z2083,Z2083⟩,⟨Z2839,Z6849,Z2839,Z2839⟩⟩,⟨⟨Z366,(R (R Z4106 u56 56) u76 76),Z366,Z366⟩,⟨Z1374,(R Z4931 u76 76),Z1374,Z1374⟩,⟨(R u107 Z2269 107),(R (R Z5528 u56 56) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),Z7006,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4392,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z5031 u76 76),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u49 Z2495 49),(R Z5696 u91 91),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,Z7229,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7509,(R u1 Z44 1)⟩,⟨(R u86 Z1125 86),(R Z4760 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1984,(R Z5147 u78 78),Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3868,Z7707,(R Z270 u22 22)⟩,⟨Z1197,Z4853,Z1197,Z1197⟩,⟨Z2099,Z5306,Z2099,Z2099⟩,⟨Z2891,Z6884,Z2891,Z2891⟩⟩,⟨⟨Z395,(R Z4146 u78 78),Z395,Z395⟩,⟨Z1498,(R (R Z4951 u76 76) u84 84),Z1498,Z1498⟩,⟨(R u109 Z2320 109),Z5570,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,Z7080,Z3206,Z3206⟩⟩,⟨⟨(R Z775 u80 80),(R Z4484 u91 91),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1769,(R (R Z5052 u56 56) u76 76),Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R Z5743 u56 56),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,Z7542,(R u1 Z104 1)⟩,⟨(R u86 Z1142 86),Z4779,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2021,(R (R Z5174 u56 56) u78 78),Z2021,Z2021⟩,⟨Z2774,Z6743,Z2774,Z2774⟩⟩,⟨⟨Z320,(R Z3978 u78 78),Z7784,Z320⟩,⟨(R u96 (R u86 Z1242 86) 96),Z4888,(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,⟨Z2202,(R Z5368 u84 84),Z2202,Z2202⟩,⟨(R u124 Z2983 124),Z6932,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z471,Z4200,Z471,Z471⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R Z4984 u76 76) u90 90),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u45 Z2336 45),(R Z5603 u90 90),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3258,Z7140,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4546,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,(R (R Z5074 u78 78) u84 84),Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z5823,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7403,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7453,(R u1 Z8 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4702,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1883,(R Z5113 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2613 113),Z6006,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,Z3761,Z7634,Z174⟩,⟨Z1162,Z4818,Z1162,Z1162⟩,⟨Z2060,(R Z5222 u90 90),Z2060,Z2060⟩,⟨Z2823,Z6810,Z2823,Z2823⟩⟩,⟨⟨Z353,(R (R Z4072 u76 76) u90 90),Z353,Z353⟩,⟨Z1314,(R (R Z4916 u76 76) u78 78),Z1314,Z1314⟩,⟨(R u107 Z2236 107),(R Z5411 u84 84),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6971,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4294 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1597 u32 32),(R (R Z5008 u56 56) u76 76),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u16 Z2454 16),(R Z5661 u91 91),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u96 Z3306 96),Z7207,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7485,(R u65 Z30 65)⟩,⟨(R Z1063 u22 22),(R Z4745 u76 76),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1962,(R (R Z5132 u78 78) u91 91),Z1962,Z1962⟩,⟨(R u124 Z2668 124),Z6502,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3820,Z7664,(R u65 Z221 65)⟩,⟨Z1185,(R Z4837 u90 90),Z1185,Z1185⟩,⟨Z2087,Z5283,Z2087,Z2087⟩,⟨Z2870,Z6853,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z370 16),(R Z4118 u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1383 u28 28),(R Z4936 u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5534,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3158,Z7031,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z685 16),(R Z4408 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u96 (R u92 Z1669 92) 96),(R Z5036 u76 76),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R u49 Z2505 49),(R (R Z5703 u56 56) u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z7234,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7514,(R u65 Z64 65)⟩,⟨(R u86 Z1129 86),(R (R Z4764 u56 56) u78 78),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1988,(R Z5160 u78 78),Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z6600,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3876,Z7771,(R u86 Z276 86)⟩,⟨(R (R Z1222 u22 22) u32 32),Z4858,(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5329 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z6890,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z402,(R Z4164 u78 78),Z402,Z402⟩,⟨Z1507,(R Z4970 u76 76),Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z5576,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7090,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z781 16),(R Z4494 u91 91),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1779,(R Z5059 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R Z5749 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7267,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,Z7561,(R u65 Z118 65)⟩,⟨(R u86 Z1146 86),(R Z4785 u84 84),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2029,(R (R Z5179 u56 56) u78 78),Z2029,Z2029⟩,⟨(R u86 Z2780 86),Z6758,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z328,(R Z3986 u84 84),Z7789,Z328⟩,⟨Z1255,(R Z4894 u56 56),Z1255,Z1255⟩,⟨(R u43 Z2212 43),(R Z5385 u84 84),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z6938,Z2999,Z2999⟩⟩,⟨⟨Z484,(R Z4208 u91 91),Z484,Z484⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (R Z4989 u76 76) u90 90),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R u109 Z2356 109),(R Z5623 u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,Z7144,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R (R Z5079 u78 78) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z5834 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7408,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z7457,(R u1 Z18 1)⟩,⟨(R Z988 u91 91),(R Z4720 u56 56),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1887,(R (R Z5118 u78 78) u90 90),Z1887,Z1887⟩,⟨Z2626,Z6174,Z2626,Z2626⟩⟩,⟨⟨(R Z190 u84 84),Z3769,Z7639,(R Z190 u84 84)⟩,⟨Z1166,(R Z4822 u56 56),Z1166,Z1166⟩,⟨(R Z2072 u56 56),(R Z5242 u90 90),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2831,Z6821,Z2831,Z2831⟩⟩,⟨⟨Z357,(R Z4080 u76 76),Z357,Z357⟩,⟨Z1324,(R (R Z4921 u76 76) u84 84),Z1324,Z1324⟩,⟨(R u107 Z2241 107),(R (R Z5509 u90 90) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3111 45),Z6979,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4300 u56 56) u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u96 Z1606 96),(R Z5022 u76 76),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2483 u80 80),(R Z5682 u91 91),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u96 Z3310 96),Z7211,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨Z35,Z3598,Z7499,Z35⟩,⟨Z1068,(R Z4750 u76 76),Z1068,Z1068⟩,⟨Z1967,(R (R Z5137 u78 78) u91 91),Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6576,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,Z7682,(R u65 Z232 65)⟩,⟨Z1189,(R Z4842 u91 91),Z1189,Z1189⟩,⟨Z2091,(R Z5294 u56 56),Z2091,Z2091⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨Z380,(R (R Z4128 u78 78) u84 84),Z380,Z380⟩,⟨Z1468,(R (R Z4941 u76 76) u84 84),Z1468,Z1468⟩,⟨(R u45 Z2309 45),Z5540,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3173,Z7045,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4424 u90 90) u91 91),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z5727,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,Z7240,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7531,(R u65 Z68 65)⟩,⟨(R u86 Z1133 86),Z4770,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1993,(R Z5165 u78 78),Z1993,Z1993⟩,⟨(R (R Z2756 u22 22) u56 56),Z6722,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z292 86),Z3881,Z7776,(R u86 Z292 86)⟩,⟨(R (R Z1226 u32 32) u56 56),Z4871,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2155,(R Z5335 u84 84),Z2155,Z2155⟩,⟨Z2946,Z6903,Z2946,Z2946⟩⟩,⟨⟨Z406,(R Z4172 u78 78),Z406,Z406⟩,⟨Z1515,(R Z4974 u76 76),Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R Z5582 u56 56),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3234,Z7107,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z788 16),(R Z4508 u91 91),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u43 Z1789 43),(R Z5064 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5795,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3439,Z7277,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z7569,(R u65 Z128 65)⟩,⟨Z1150,(R Z4790 u84 84),Z1150,Z1150⟩,⟨Z2043,(R Z5185 u78 78),Z2043,Z2043⟩,⟨(R Z2809 u56 56),Z6784,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z334,Z4032,Z7793,Z334⟩,⟨Z1276,(R Z4900 u56 56),Z1276,Z1276⟩,⟨(R u43 Z2222 43),(R Z5390 u84 84),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6944,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4232,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1572,(R (R Z4994 u76 76) u91 91),Z1572,Z1572⟩,⟨(R u109 Z2361 109),(R (R Z5634 u56 56) u90 90),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u96 Z3294 96),Z7190,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z906 u22 22),Z4624,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1862,(R (R (R Z5084 u56 56) u78 78) u84 84),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z5853 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,Z7426,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7463,(R u65 Z22 65)⟩,⟨Z995,(R (R Z4735 u76 76) u84 84),Z995,Z995⟩,⟨(R u45 Z1899 45),(R (R Z5122 u78 78) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2651 u56 56),Z6316,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z194,Z3799,Z7653,Z194⟩,⟨Z1177,(R Z4827 u90 90),Z1177,Z1177⟩,⟨Z2079,(R Z5253 u91 91),Z2079,Z2079⟩,⟨Z2835,Z6830,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z361 16),(R Z4098 u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1328 u28 28),(R Z4926 u76 76),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2246 43),(R (R Z5517 u56 56) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3137 109),Z7002,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4374 u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1613,(R Z5027 u76 76),Z1613,Z1613⟩,⟨(R u49 Z2490 49),(R Z5688 u91 91),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,Z7216,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,Z7504,(R u1 Z40 1)⟩,⟨Z1094,(R (R Z4755 u78 78) u90 90),Z1094,Z1094⟩,⟨Z1976,(R Z5142 u78 78),Z1976,Z1976⟩,⟨(R u49 Z2700 49),Z6588,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z247,Z3848,Z7702,Z247⟩,⟨Z1193,(R Z4847 u91 91),Z1193,Z1193⟩,⟨Z2095,(R Z5299 u56 56),Z2095,Z2095⟩,⟨Z2882,Z6870,Z2882,Z2882⟩⟩,⟨⟨Z386,(R (R Z4139 u78 78) u90 90),Z386,Z386⟩,⟨Z1490,(R (R Z4946 u76 76) u84 84),Z1490,Z1490⟩,⟨(R u109 Z2314 109),(R Z5562 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,Z7073,Z3182,Z3182⟩⟩,⟨⟨Z767,(R Z4450 u90 90),Z767,Z767⟩,⟨Z1754,(R Z5046 u76 76),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z5734 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3380,Z7257,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7535,Z88⟩,⟨(R u86 Z1137 86),Z4775,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2006,(R Z5170 u78 78),Z2006,Z2006⟩,⟨(R u86 Z2764 86),Z6734,(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨Z307,Z3885,Z7780,Z307⟩,⟨(R u86 Z1231 86),(R Z4879 u56 56),(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2178,(R (R (R Z5340 u84 84) u90 90) u91 91),Z2178,Z2178⟩,⟨Z2971,Z6909,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1525,(R (R (R Z4979 u76 76) u90 90) u91 91),Z1525,Z1525⟩,⟨(R u45 Z2332 45),(R (R Z5592 u90 90) u91 91),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3239,Z7124,Z3239,Z3239⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),Z4532,(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R u107 Z1828 107),(R Z5068 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z5809,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z7291,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3735,Z7597,Z158⟩,⟨Z1154,(R Z4794 u84 84),Z1154,Z1154⟩,⟨Z2048,(R Z5192 u78 78),Z2048,Z2048⟩,⟨Z2815,Z6793,Z2815,Z2815⟩⟩,⟨⟨Z343,(R (R Z4052 u76 76) u78 78),Z7805,Z343⟩,⟨Z1299,(R (R Z4907 u76 76) u78 78),Z1299,Z1299⟩,⟨(R u107 Z2226 107),(R Z5396 u84 84),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6950,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4246,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1586,(R (R (R Z4998 u56 56) u76 76) u91 91),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5643 u56 56) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3298,Z7196,Z3298,Z3298⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4652,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1875,(R (R Z5103 u78 78) u91 91),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R Z5859 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3517,Z7433,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7440,(R u1 Z4 1)⟩,⟨Z959,Z4688,Z959,Z959⟩,⟨Z1880,(R Z5109 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R Z5871 u56 56),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z164,Z3758,Z7603,Z164⟩,⟨Z1159,(R Z4814 u91 91),Z1159,Z1159⟩,⟨Z2054,(R (R Z5204 u56 56) u84 84),Z2054,Z2054⟩,⟨Z2820,Z6801,Z2820,Z2820⟩⟩,⟨⟨Z350,(R Z4066 u76 76),Z350,Z350⟩,⟨(R Z1306 u91 91),(R (R Z4913 u76 76) u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2233 107),(R Z5406 u84 84),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6957,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4272 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1592,(R Z5005 u76 76),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5652 u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 (R u96 Z3303 96) 124),Z7203,(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7471,(R u65 Z27 65)⟩,⟨Z1005,(R Z4742 u76 76),Z1005,Z1005⟩,⟨Z1955,(R (R Z5129 u78 78) u91 91),Z1955,Z1955⟩,⟨(R u124 Z2662 124),Z6458,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,Z7658,(R u1 Z206 1)⟩,⟨Z1182,(R Z4833 u90 90),Z1182,Z1182⟩,⟨Z2084,Z5266,Z2084,Z2084⟩,⟨Z2867,Z6850,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4108 u56 56) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1377,(R Z4932 u76 76),Z1377,Z1377⟩,⟨(R u107 Z2270 107),(R Z5530 u91 91),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z7007,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z676,Z4400,Z676,Z676⟩,⟨(R u96 (R u92 Z1658 92) 96),(R (R Z5032 u56 56) u76 76),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨(R u49 Z2496 49),(R (R Z5698 u56 56) u91 91),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,Z7230,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7510,(R u1 Z45 1)⟩,⟨(R u86 Z1126 86),(R Z4761 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1985,(R Z5157 u78 78),Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6597,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3873,Z7711,(R Z271 u22 22)⟩,⟨Z1198,Z4854,Z1198,Z1198⟩,⟨Z2100,(R Z5308 u56 56),Z2100,Z2100⟩,⟨Z2892,Z6886,Z2892,Z2892⟩⟩,⟨⟨Z398,(R Z4148 u78 78),Z398,Z398⟩,⟨Z1503,(R (R Z4966 u76 76) u90 90),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z5572,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z7083,Z3207,Z3207⟩⟩,⟨⟨Z776,(R Z4488 u91 91),Z776,Z776⟩,⟨Z1771,(R (R Z5053 u56 56) u76 76),Z1771,Z1771⟩,⟨(R u113 Z2521 113),Z5745,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3390,Z7263,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,Z7543,(R u65 Z115 65)⟩,⟨(R u86 Z1143 86),(R Z4780 u56 56),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2025,(R Z5176 u78 78),Z2025,Z2025⟩,⟨(R u86 Z2775 86),Z6750,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨Z321,(R Z3980 u78 78),Z7786,Z321⟩,⟨(R u86 Z1243 86),Z4889,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2203,(R (R Z5369 u56 56) u84 84),Z2203,Z2203⟩,⟨(R u124 Z2984 124),Z6934,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z472,(R Z4202 u90 90),Z472,Z472⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R Z4985 u76 76) u90 90),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 Z2337 45),(R (R Z5604 u56 56) u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3260,Z7141,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4548,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R (R (R Z5075 u78 78) u84 84) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z5824 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7404,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,Z7454,(R u1 Z9 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4704,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1884,(R Z5114 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6008,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z180,Z3762,Z7635,Z180⟩,⟨Z1163,Z4819,Z1163,Z1163⟩,⟨Z2062,Z5230,Z2062,Z2062⟩,⟨Z2827,Z6812,Z2827,Z2827⟩⟩,⟨⟨Z354,(R (R Z4074 u76 76) u91 91),Z354,Z354⟩,⟨Z1315,(R (R (R Z4917 u56 56) u76 76) u78 78),Z1315,Z1315⟩,⟨(R u107 Z2238 107),(R (R Z5413 u56 56) u84 84),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3099 124),Z6973,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4296 u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u96 Z1600 96),(R Z5010 u76 76),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u16 Z2455 16),(R Z5675 u91 91),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u124 Z3307 124),Z7208,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7488,(R u65 Z31 65)⟩,⟨(R Z1064 u22 22),(R Z4746 u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1963,(R (R Z5133 u78 78) u91 91),Z1963,Z1963⟩,⟨(R u124 Z2671 124),Z6570,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3821,Z7666,(R u65 Z226 65)⟩,⟨Z1186,(R Z4838 u91 91),Z1186,Z1186⟩,⟨Z2088,Z5284,Z2088,Z2088⟩,⟨Z2872,Z6854,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z371 16),(R Z4120 u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1385 u28 28),(R (R Z4938 u76 76) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5536,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3160,Z7032,Z3160,Z3160⟩⟩,⟨⟨Z688,Z4414,Z688,Z688⟩,⟨(R u96 (R Z1675 u80 80) 96),(R Z5037 u76 76),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R u113 Z2506 113),(R (R Z5704 u56 56) u91 91),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7235,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z7518,(R u65 Z65 65)⟩,⟨(R u86 Z1130 86),(R Z4766 u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1990,(R (R Z5161 u56 56) u78 78),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z6713,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3878,Z7772,(R u86 Z285 86)⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),Z4868,(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5331 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z6892,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4166 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1509,(R Z4971 u76 76),Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z5577 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3216,Z7091,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z782 16),(R Z4496 u91 91),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1780,(R (R Z5060 u78 78) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z5791,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3418,Z7268,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,Z7562,(R u65 Z125 65)⟩,⟨(R u86 Z1147 86),(R (R Z4786 u84 84) u90 90),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2032,(R Z5181 u78 78),Z2032,Z2032⟩,⟨Z2781,Z6779,Z2781,Z2781⟩⟩,⟨⟨Z330,Z3996,Z7790,Z330⟩,⟨Z1260,Z4896,Z1260,Z1260⟩,⟨(R u43 Z2213 43),(R (R Z5386 u56 56) u84 84),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z6941,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4212,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1549 96),(R (R Z4990 u76 76) u90 90),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u109 Z2357 109),(R (R Z5628 u56 56) u90 90),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3264,Z7146,Z3264,Z3264⟩⟩,⟨⟨Z898,Z4600,Z898,Z898⟩,⟨Z1856,(R (R Z5080 u78 78) u84 84),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z5839 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z7414,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,Z7458,(R u65 Z19 65)⟩,⟨Z990,Z4732,Z990,Z990⟩,⟨Z1888,(R (R Z5119 u78 78) u90 90),Z1888,Z1888⟩,⟨Z2628,Z6198,Z2628,Z2628⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3793,Z7640,(R (R Z191 u76 76) u84 84)⟩,⟨Z1167,Z4824,Z1167,Z1167⟩,⟨Z2076,(R (R Z5243 u56 56) u90 90),Z2076,Z2076⟩,⟨Z2832,Z6823,Z2832,Z2832⟩⟩,⟨⟨(R u16 Z358 16),(R Z4088 u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1325,(R Z4923 u76 76),Z1325,Z1325⟩,⟨Z2242,(R Z5510 u90 90),Z2242,Z2242⟩,⟨(R u45 Z3115 45),Z6981,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4306 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u96 Z1607 96),(R Z5023 u76 76),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2484 u80 80),(R (R Z5683 u56 56) u91 91),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,Z7212,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,Z7500,(R u1 Z36 1)⟩,⟨(R u86 Z1070 86),(R Z4751 u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1970,(R Z5139 u78 78),Z1970,Z1970⟩,⟨(R u49 Z2686 49),Z6582,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7685,(R u65 Z233 65)⟩,⟨Z1190,(R Z4843 u91 91),Z1190,Z1190⟩,⟨Z2092,Z5296,Z2092,Z2092⟩,⟨Z2879,Z6862,Z2879,Z2879⟩⟩,⟨⟨Z382,(R Z4134 u78 78),Z382,Z382⟩,⟨Z1471,(R (R Z4943 u76 76) u84 84),Z1471,Z1471⟩,⟨(R u45 Z2311 45),(R Z5555 u56 56),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3176,Z7068,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z732 16),(R Z4428 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5728 u56 56),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z7532,(R u65 Z69 65)⟩,⟨(R u86 Z1134 86),(R Z4771 u90 90),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1994,(R Z5166 u78 78),Z1994,Z1994⟩,⟨(R (R Z2757 u22 22) u56 56),Z6724,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z3882,Z7777,(R Z295 u78 78)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R Z4872 u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2175,(R (R Z5336 u56 56) u84 84),Z2175,Z2175⟩,⟨Z2965,Z6905,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4174 u56 56) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1516,(R (R Z4975 u56 56) u76 76),Z1516,Z1516⟩,⟨Z2329,(R Z5583 u56 56),Z2329,Z2329⟩,⟨Z3235,Z7109,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z790 16),(R Z4512 u91 91),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u107 Z1815 107),(R Z5065 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z5798 u56 56),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z7286,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7570,(R u65 Z130 65)⟩,⟨Z1151,(R Z4791 u84 84),Z1151,Z1151⟩,⟨Z2044,(R Z5186 u78 78),Z2044,Z2044⟩,⟨(R Z2810 u56 56),Z6787,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z335,(R Z4036 u56 56),Z7795,Z335⟩,⟨Z1278,Z4903,Z1278,Z1278⟩,⟨(R u43 Z2223 43),(R Z5392 u84 84),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z6945,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4234,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1583,(R (R Z4995 u76 76) u91 91),Z1583,Z1583⟩,⟨(R u109 Z2363 109),(R Z5636 u90 90),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3295 124),Z7191,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z907,(R Z4636 u56 56),Z907,Z907⟩,⟨Z1866,(R (R Z5086 u78 78) u84 84),Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z5855,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,Z7429,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7464,(R u65 Z23 65)⟩,⟨Z996,(R Z4737 u76 76),Z996,Z996⟩,⟨(R u109 Z1918 109),(R (R (R Z5123 u56 56) u78 78) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6357,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,Z7654,(R u1 Z195 1)⟩,⟨Z1178,(R Z4829 u90 90),Z1178,Z1178⟩,⟨Z2080,Z5260,Z2080,Z2080⟩,⟨Z2836,Z6831,Z2836,Z2836⟩⟩,⟨⟨Z363,(R Z4100 u76 76),Z363,Z363⟩,⟨(R Z1330 u28 28),(R Z4928 u76 76),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2247 43),(R Z5521 u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),Z7003,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4376 u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,(R Z5028 u76 76),Z1614,Z1614⟩,⟨(R u49 Z2491 49),(R (R Z5689 u56 56) u91 91),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,Z7218,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3612,Z7505,(R u1 Z41 1)⟩,⟨(R u86 Z1122 86),(R (R Z4756 u78 78) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1980,(R Z5143 u78 78),Z1980,Z1980⟩,⟨(R u113 Z2708 113),Z6590,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z3854,Z7703,Z262⟩,⟨Z1194,(R Z4848 u91 91),Z1194,Z1194⟩,⟨Z2096,Z5301,Z2096,Z2096⟩,⟨Z2885,Z6871,Z2885,Z2885⟩⟩,⟨⟨Z389,(R (R Z4140 u78 78) u90 90),Z389,Z389⟩,⟨Z1491,(R (R Z4947 u76 76) u84 84),Z1491,Z1491⟩,⟨(R u109 Z2315 109),Z5564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7074,Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),(R Z4452 u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R (R Z5047 u56 56) u76 76),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z5738,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,Z7258,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7536,(R u1 Z89 1)⟩,⟨(R u86 Z1138 86),Z4776,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2017,(R Z5171 u78 78),Z2017,Z2017⟩,⟨(R u86 Z2769 86),Z6736,(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z308,Z3886,Z7781,Z308⟩,⟨(R u96 Z1235 96),Z4881,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2180,(R (R Z5347 u84 84) u90 90),Z2180,Z2180⟩,⟨(R u124 Z2973 124),Z6913,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4186 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1526,(R (R Z4980 u76 76) u90 90),Z1526,Z1526⟩,⟨(R u45 Z2333 45),(R (R Z5593 u90 90) u91 91),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3241,Z7137,Z3241,Z3241⟩⟩,⟨⟨(R (R u16 Z801 16) u32 32),Z4534,(R (R u16 Z801 16) u32 32),(R (R u16 Z801 16) u32 32)⟩,⟨(R u107 Z1830 107),(R (R Z5069 u56 56) u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),(R Z5813 u56 56),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z7292,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z159,Z3737,Z7598,Z159⟩,⟨Z1155,(R (R Z4795 u56 56) u84 84),Z1155,Z1155⟩,⟨Z2049,(R Z5194 u84 84),Z2049,Z2049⟩,⟨Z2816,Z6794,Z2816,Z2816⟩⟩,⟨⟨Z346,(R Z4054 u76 76),Z7811,Z346⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (R Z4908 u76 76) u78 78) u90 90),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u107 Z2228 107),(R Z5398 u84 84),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6951,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4248,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1587,(R (R Z5000 u76 76) u91 91),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5645 u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u96 Z3299 96),Z7198,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨Z1876,(R Z5104 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z5862,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3519,Z7435,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7442,(R u1 Z5 1)⟩,⟨Z960,Z4692,Z960,Z960⟩,⟨Z1881,(R Z5110 u78 78),Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z5993,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z166,Z3759,Z7604,Z166⟩,⟨Z1160,Z4815,Z1160,Z1160⟩,⟨Z2056,(R Z5206 u84 84),Z2056,Z2056⟩,⟨Z2821,Z6806,Z2821,Z2821⟩⟩,⟨⟨Z351,(R Z4068 u76 76),Z351,Z351⟩,⟨Z1312,(R (R Z4914 u76 76) u78 78),Z1312,Z1312⟩,⟨(R u107 Z2234 107),(R (R Z5408 u56 56) u84 84),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z6958,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4278 u84 84),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1593 u32 32),(R Z5006 u76 76),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5658 u91 91),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3304,Z7204,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z7476,(R u65 Z28 65)⟩,⟨Z1008,(R Z4743 u76 76),Z1008,Z1008⟩,⟨Z1956,(R (R Z5130 u78 78) u91 91),Z1956,Z1956⟩,⟨(R u124 Z2665 124),Z6460,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3817,Z7659,(R u1 Z207 1)⟩,⟨Z1183,(R (R Z4834 u56 56) u90 90),Z1183,Z1183⟩,⟨Z2085,Z5267,Z2085,Z2085⟩,⟨Z2868,Z6851,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z368 16),(R Z4114 u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1381 u28 28),(R (R Z4933 u56 56) u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5531 u91 91),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3150 109),Z7008,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z682 16),Z4402,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z5034 u76 76),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u49 Z2497 49),(R Z5700 u91 91),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,Z7231,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7511,(R u65 Z62 65)⟩,⟨(R u86 Z1127 86),(R Z4762 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1986,(R Z5158 u78 78),Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6598,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3874,Z7727,(R Z272 u22 22)⟩,⟨Z1199,(R Z4855 u56 56),Z1199,Z1199⟩,⟨Z2101,(R Z5309 u56 56),Z2101,Z2101⟩,⟨Z2893,Z6887,Z2893,Z2893⟩⟩,⟨⟨(R Z400 u80 80),(R Z4156 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1504,(R (R Z4967 u76 76) u91 91),Z1504,Z1504⟩,⟨(R u109 Z2322 109),(R Z5573 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z7084,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z778 16),(R Z4490 u91 91),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,(R Z5056 u76 76),Z1774,Z1774⟩,⟨Z2522,Z5746,Z2522,Z2522⟩,⟨Z3412,Z7264,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,Z7544,(R u65 Z116 65)⟩,⟨(R u86 Z1144 86),Z4782,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2026,(R Z5177 u78 78),Z2026,Z2026⟩,⟨(R u86 Z2776 86),Z6752,(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z322,Z3982,Z7787,Z322⟩,⟨(R u96 Z1247 96),Z4892,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,(R Z5382 u84 84),Z2204,Z2204⟩,⟨(R u124 Z2986 124),Z6935,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z475,(R Z4204 u90 90),Z475,Z475⟩,⟨(R Z1544 u22 22),(R (R Z4986 u76 76) u90 90),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u45 Z2338 45),(R Z5606 u90 90),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3261,Z7142,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4552,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R (R (R Z5076 u78 78) u84 84) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z5830,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7455,(R u1 Z12 1)⟩,⟨(R Z985 u84 84),Z4708,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1885,(R (R (R Z5115 u78 78) u90 90) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3763,Z7636,(R (R Z188 u76 76) u84 84)⟩,⟨Z1164,Z4820,Z1164,Z1164⟩,⟨Z2064,Z5233,Z2064,Z2064⟩,⟨Z2828,Z6818,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4076 u76 76) u91 91),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,(R (R Z4919 u76 76) u78 78),Z1316,Z1316⟩,⟨(R u107 Z2239 107),(R (R Z5414 u56 56) u84 84),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z6974,Z3105,Z3105⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4298 u56 56) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u96 Z1601 96),(R Z5011 u76 76),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2456,(R (R Z5676 u56 56) u91 91),Z2456,Z2456⟩,⟨(R u124 (R u96 Z3308 96) 124),Z7209,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7490,(R u65 Z32 65)⟩,⟨(R Z1065 u22 22),(R (R Z4747 u56 56) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1964,(R (R (R Z5134 u56 56) u78 78) u91 91),Z1964,Z1964⟩,⟨(R Z2677 u84 84),Z6572,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3822,Z7673,(R u65 Z227 65)⟩,⟨Z1187,(R Z4840 u91 91),Z1187,Z1187⟩,⟨Z2089,(R Z5288 u56 56),Z2089,Z2089⟩,⟨Z2873,Z6855,Z2873,Z2873⟩⟩,⟨⟨Z372,(R Z4122 u78 78),Z372,Z372⟩,⟨Z1466,(R (R (R Z4939 u76 76) u84 84) u90 90),Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z5537,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3169,Z7038,Z3169,Z3169⟩⟩,⟨⟨Z696,Z4416,Z696,Z696⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5038 u56 56) u76 76),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z5720,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7237,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,Z7519,(R u65 Z66 65)⟩,⟨(R u86 Z1131 86),(R Z4767 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1991,(R Z5163 u78 78),Z1991,Z1991⟩,⟨Z2734,Z6714,Z2734,Z2734⟩⟩,⟨⟨Z286,Z3879,Z7773,Z286⟩,⟨(R (R Z1224 u22 22) u56 56),Z4869,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5332 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z6893,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4168 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1513,(R Z4972 u76 76),Z1513,Z1513⟩,⟨(R u109 Z2326 109),Z5579,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3220,Z7094,Z3220,Z3220⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4500 u56 56) u91 91),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1781,(R (R Z5061 u78 78) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z5792 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,Z7270,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,Z7563,(R u65 Z126 65)⟩,⟨Z1148,(R (R Z4787 u84 84) u91 91),Z1148,Z1148⟩,⟨Z2038,(R Z5182 u78 78),Z2038,Z2038⟩,⟨Z2787,Z6781,Z2787,Z2787⟩⟩,⟨⟨Z331,Z4016,Z7791,Z331⟩,⟨Z1267,Z4897,Z1267,Z1267⟩,⟨(R u43 Z2216 43),(R Z5388 u84 84),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6942,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4220,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u86 Z1554 86),(R (R Z4991 u76 76) u91 91),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u109 Z2358 109),(R Z5630 u90 90),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3267,Z7160,Z3267,Z3267⟩⟩,⟨⟨(R Z904 u22 22),(R Z4608 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1858,(R (R Z5081 u78 78) u84 84),Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z5841,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z7423,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,Z7459,(R u65 Z20 65)⟩,⟨Z992,(R (R Z4733 u76 76) u78 78),Z992,Z992⟩,⟨Z1889,(R (R Z5120 u78 78) u90 90),Z1889,Z1889⟩,⟨(R (R Z2649 u56 56) u60 60),Z6200,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3794,Z7642,(R (R Z192 u76 76) u84 84)⟩,⟨Z1175,Z4825,Z1175,Z1175⟩,⟨Z2077,(R Z5245 u90 90),Z2077,Z2077⟩,⟨Z2833,Z6824,Z2833,Z2833⟩⟩,⟨⟨Z359,(R Z4092 u76 76),Z359,Z359⟩,⟨Z1326,(R (R Z4924 u76 76) u90 90),Z1326,Z1326⟩,⟨(R u43 Z2243 43),(R Z5515 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),Z6984,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4308 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u96 Z1608 96),(R Z5024 u76 76),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2485 u80 80),(R Z5685 u91 91),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3319,Z7213,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,Z7501,(R u1 Z38 1)⟩,⟨(R u86 Z1076 86),(R (R Z4752 u78 78) u84 84),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1973,(R Z5140 u78 78),Z1973,Z1973⟩,⟨(R u49 Z2688 49),Z6584,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3845,Z7686,(R u65 Z237 65)⟩,⟨Z1191,(R Z4844 u91 91),Z1191,Z1191⟩,⟨Z2093,Z5297,Z2093,Z2093⟩,⟨Z2880,Z6863,Z2880,Z2880⟩⟩,⟨⟨Z383,(R Z4136 u78 78),Z383,Z383⟩,⟨Z1477,(R (R Z4944 u76 76) u84 84),Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z5557,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3179,Z7070,Z3179,Z3179⟩⟩,⟨⟨Z750,(R Z4444 u90 90),Z750,Z750⟩,⟨Z1731,(R (R Z5043 u56 56) u76 76),Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z5730,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3376,Z7246,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7533,(R u65 Z70 65)⟩,⟨(R u86 Z1135 86),(R Z4772 u91 91),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1995,(R Z5167 u78 78),Z1995,Z1995⟩,⟨(R Z2759 u22 22),Z6725,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z300,Z3883,Z7778,Z300⟩,⟨(R u96 (R u86 Z1229 86) 96),Z4874,(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨Z2176,(R Z5338 u84 84),Z2176,Z2176⟩,⟨(R Z2968 u60 60),Z6906,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4176 u56 56) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1517,(R Z4977 u76 76),Z1517,Z1517⟩,⟨(R u45 Z2330 45),Z5586,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3236,Z7110,Z3236,Z3236⟩⟩,⟨⟨(R u16 Z792 16),Z4520,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u107 Z1818 107),(R Z5066 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z5803 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z7287,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z7579,Z141⟩,⟨Z1152,(R Z4792 u84 84),Z1152,Z1152⟩,⟨Z2046,(R (R Z5188 u56 56) u78 78),Z2046,Z2046⟩,⟨(R Z2811 u56 56),Z6788,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z336,Z4048,Z7796,Z336⟩,⟨Z1279,(R (R Z4904 u76 76) u78 78),Z1279,Z1279⟩,⟨(R u43 Z2224 43),(R (R Z5393 u56 56) u84 84),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),Z6947,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4236,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1584,(R (R Z4996 u76 76) u91 91),Z1584,Z1584⟩,⟨(R Z2381 u78 78),(R Z5638 u90 90),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 Z3296 124),Z7193,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z908 u22 22),Z4644,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1869,(R (R Z5087 u78 78) u84 84),Z1869,Z1869⟩,⟨(R u49 Z2586 49),Z5856,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z7430,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7465,(R u65 Z24 65)⟩,⟨Z999,(R (R Z4738 u76 76) u90 90),Z999,Z999⟩,⟨(R u109 Z1931 109),(R (R Z5125 u78 78) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6359,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,Z7655,(R u1 Z199 1)⟩,⟨Z1179,(R Z4830 u90 90),Z1179,Z1179⟩,⟨Z2081,Z5262,Z2081,Z2081⟩,⟨Z2837,Z6833,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z364 16),(R Z4102 u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1333 u28 28),(R Z4929 u76 76),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2249 43),(R Z5526 u91 91),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3141 109),Z7004,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4380,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1624 u91 91),(R Z5029 u76 76),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u49 Z2492 49),(R Z5693 u91 91),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7225,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7507,(R u1 Z42 1)⟩,⟨(R u86 Z1123 86),(R Z4757 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1981,(R (R Z5144 u56 56) u78 78),Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z6592,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3861,Z7704,(R Z268 u22 22)⟩,⟨Z1195,Z4850,Z1195,Z1195⟩,⟨Z2097,(R Z5303 u56 56),Z2097,Z2097⟩,⟨Z2888,Z6872,Z2888,Z2888⟩⟩,⟨⟨Z391,(R (R Z4142 u78 78) u91 91),Z391,Z391⟩,⟨Z1493,(R (R (R Z4948 u56 56) u76 76) u84 84),Z1493,Z1493⟩,⟨(R u109 Z2316 109),Z5565,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,Z7077,Z3201,Z3201⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4456 u56 56) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R Z5049 u76 76),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z5739 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,Z7260,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z7537,(R u1 Z91 1)⟩,⟨(R u86 Z1139 86),Z4777,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2018,(R Z5172 u78 78),Z2018,Z2018⟩,⟨Z2772,Z6739,Z2772,Z2772⟩⟩,⟨⟨Z309,(R Z3974 u76 76),Z7782,Z309⟩,⟨(R u96 Z1236 96),(R Z4885 u56 56),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2197,(R (R (R Z5348 u56 56) u84 84) u90 90),Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z6914,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4188 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1529,(R (R Z4982 u76 76) u90 90),Z1529,Z1529⟩,⟨(R u45 Z2334 45),(R (R Z5596 u90 90) u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3246,Z7138,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4536,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z5071 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z5816,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z7399,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3739,Z7599,Z160⟩,⟨Z1156,(R Z4797 u84 84),Z1156,Z1156⟩,⟨Z2050,(R (R Z5195 u84 84) u90 90),Z2050,Z2050⟩,⟨Z2817,Z6797,Z2817,Z2817⟩⟩,⟨⟨Z347,(R Z4056 u76 76),Z7812,Z347⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R Z4909 u76 76) u78 78) u91 91),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2229 107),(R (R Z5399 u56 56) u84 84),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z6954,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u43 Z528 43),Z4252,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1588,(R (R Z5001 u76 76) u91 91),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5646 u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u96 Z3300 96),Z7199,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z941,Z4668,Z941,Z941⟩,⟨Z1877,(R Z5106 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z5864 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3521,Z7436,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7443,(R u1 Z7 1)⟩,⟨Z962,(R Z4694 u56 56),Z962,Z962⟩,⟨Z1882,(R (R Z5111 u56 56) u78 78),Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z5996,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z167,Z3760,Z7611,Z167⟩,⟨Z1161,Z4817,Z1161,Z1161⟩,⟨Z2058,(R Z5207 u84 84),Z2058,Z2058⟩,⟨Z2822,Z6809,Z2822,Z2822⟩⟩,⟨⟨Z352,(R (R Z4070 u76 76) u90 90),Z352,Z352⟩,⟨Z1313,(R (R Z4915 u76 76) u78 78),Z1313,Z1313⟩,⟨(R u107 Z2235 107),(R Z5410 u84 84),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z6962,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4288 u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1596 u32 32),(R Z5007 u76 76),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2435,(R (R Z5659 u56 56) u91 91),Z2435,Z2435⟩,⟨(R u96 Z3305 96),Z7206,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7483,(R u65 Z29 65)⟩,⟨Z1042,(R Z4744 u76 76),Z1042,Z1042⟩,⟨Z1959,(R (R Z5131 u78 78) u91 91),Z1959,Z1959⟩,⟨Z2666,Z6501,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z211 1),Z3818,Z7663,(R u1 Z211 1)⟩,⟨Z1184,(R Z4836 u90 90),Z1184,Z1184⟩,⟨Z2086,(R Z5281 u56 56),Z2086,Z2086⟩,⟨Z2869,Z6852,Z2869,Z2869⟩⟩,⟨⟨Z369,(R Z4116 u76 76),Z369,Z369⟩,⟨(R Z1382 u28 28),(R Z4935 u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2273 107),Z5533,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),Z7013,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z683 16),Z4404,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u96 (R u92 Z1664 92) 96),(R Z5035 u76 76),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨(R u49 Z2499 49),(R Z5701 u91 91),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3352,Z7233,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7513,(R u65 Z63 65)⟩,⟨(R u86 Z1128 86),(R Z4763 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1987,(R Z5159 u78 78),Z1987,Z1987⟩,⟨(R u113 Z2720 113),Z6599,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3875,Z7732,(R Z273 u22 22)⟩,⟨Z1207,Z4857,Z1207,Z1207⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5312,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z6889,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4160 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1506,(R Z4968 u76 76),Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z5575,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3210,Z7086,Z3210,Z3210⟩⟩,⟨⟨(R u16 Z779 16),(R Z4492 u91 91),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1778,(R (R Z5057 u78 78) u84 84),Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R Z5748 u56 56),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3415,Z7265,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7545,(R u65 Z117 65)⟩,⟨(R u86 Z1145 86),Z4783,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2028,(R Z5178 u78 78),Z2028,Z2028⟩,⟨(R u86 Z2778 86),Z6755,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z323,Z3984,Z7788,Z323⟩,⟨Z1254,Z4893,Z1254,Z1254⟩,⟨Z2205,(R Z5384 u84 84),Z2205,Z2205⟩,⟨(R Z2997 u90 90),Z6937,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z478,(R Z4206 u91 91),Z478,Z478⟩,⟨(R (R Z1545 u22 22) u32 32),(R (R (R Z4987 u56 56) u76 76) u90 90),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 Z2339 45),(R (R Z5621 u56 56) u90 90),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3262,Z7143,Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4592,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1852,(R (R Z5077 u78 78) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2555 113),(R Z5833 u56 56),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,Z7407,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,Z7456,(R u1 Z16 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4716 u56 56),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1886,(R (R Z5116 u78 78) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3765,Z7638,(R Z189 u76 76)⟩,⟨Z1165,Z4821,Z1165,Z1165⟩,⟨Z2067,(R Z5236 u90 90),Z2067,Z2067⟩,⟨Z2830,Z6820,Z2830,Z2830⟩⟩,⟨⟨Z356,(R Z4078 u76 76),Z356,Z356⟩,⟨Z1317,(R (R Z4920 u76 76) u78 78),Z1317,Z1317⟩,⟨(R u107 Z2240 107),(R Z5417 u84 84),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),Z6978,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z618,(R (R Z4299 u56 56) u84 84),Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z5021 u76 76),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2482,(R Z5678 u91 91),Z2482,Z2482⟩,⟨(R u124 (R u96 Z3309 96) 124),Z7210,(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7492,(R u65 Z34 65)⟩,⟨(R Z1067 u22 22),(R Z4749 u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1965,(R (R Z5136 u78 78) u91 91),Z1965,Z1965⟩,⟨Z2681,Z6574,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),Z3823,Z7679,(R u65 Z231 65)⟩,⟨Z1188,(R Z4841 u91 91),Z1188,Z1188⟩,⟨Z2090,Z5291,Z2090,Z2090⟩,⟨Z2876,Z6856,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z373 16),(R Z4124 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1467,(R (R (R Z4940 u76 76) u84 84) u91 91),Z1467,Z1467⟩,⟨(R u45 Z2307 45),(R Z5538 u56 56),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3171,Z7041,Z3171,Z3171⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5040 u76 76),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5721 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,Z7239,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,Z7521,(R u65 Z67 65)⟩,⟨(R u86 Z1132 86),(R Z4768 u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1992,(R Z5164 u78 78),Z1992,Z1992⟩,⟨(R Z2755 u56 56),Z6719,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u86 Z289 86),Z3880,Z7775,(R u86 Z289 86)⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),Z4870,(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5333 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z6902,Z2942,Z2942⟩⟩,⟨⟨(R Z405 u80 80),(R Z4170 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1514,(R Z4973 u76 76),Z1514,Z1514⟩,⟨(R u109 Z2327 109),Z5580,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3232,Z7098,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z786 16),(R Z4506 u91 91),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,(R Z5062 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z5794,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,Z7276,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7567,(R u65 Z127 65)⟩,⟨Z1149,(R Z4788 u84 84),Z1149,Z1149⟩,⟨Z2041,(R (R Z5183 u56 56) u78 78),Z2041,Z2041⟩,⟨Z2807,Z6782,Z2807,Z2807⟩⟩,⟨⟨Z333,Z4020,Z7792,Z333⟩,⟨Z1275,(R Z4899 u56 56),Z1275,Z1275⟩,⟨(R u43 Z2218 43),(R Z5389 u84 84),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6943,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4224,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u86 Z1560 86) 96),(R (R Z4993 u76 76) u91 91),(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨(R u109 Z2360 109),(R Z5633 u90 90),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3291 124),Z7188,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z905 u22 22),Z4616,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1859,(R (R Z5083 u78 78) u84 84),Z1859,Z1859⟩,⟨Z2575,Z5845,Z2575,Z2575⟩,⟨Z3500,Z7425,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7460,(R u65 Z21 65)⟩,⟨Z993,(R Z4734 u76 76),Z993,Z993⟩,⟨(R u45 Z1892 45),(R (R Z5121 u78 78) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6314,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3795,Z7652,(R (R Z193 u76 76) u84 84)⟩,⟨Z1176,(R (R Z4826 u90 90) u91 91),Z1176,Z1176⟩,⟨Z2078,(R Z5246 u90 90),Z2078,Z2078⟩,⟨Z2834,Z6827,Z2834,Z2834⟩⟩,⟨⟨Z360,(R Z4096 u76 76),Z360,Z360⟩,⟨Z1327,(R (R Z4925 u76 76) u91 91),Z1327,Z1327⟩,⟨(R u43 Z2244 43),(R Z5516 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3134 109),Z6988,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4310 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1612,(R (R Z5025 u56 56) u76 76),Z1612,Z1612⟩,⟨(R Z2486 u80 80),(R Z5686 u91 91),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,Z7214,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,Z7503,(R u1 Z39 1)⟩,⟨(R u86 Z1077 86),(R Z4754 u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1975,(R Z5141 u78 78),Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6586,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7697,(R u65 Z239 65)⟩,⟨Z1192,(R (R Z4845 u56 56) u91 91),Z1192,Z1192⟩,⟨Z2094,Z5298,Z2094,Z2094⟩,⟨Z2881,Z6869,Z2881,Z2881⟩⟩,⟨⟨Z385,(R (R Z4138 u78 78) u90 90),Z385,Z385⟩,⟨Z1489,(R (R Z4945 u76 76) u84 84),Z1489,Z1489⟩,⟨(R u109 Z2313 109),Z5561,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,Z7071,Z3181,Z3181⟩⟩,⟨⟨Z764,(R Z4448 u90 90),Z764,Z764⟩,⟨Z1742,(R Z5045 u76 76),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z5733,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3378,Z7247,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7534,(R u65 Z71 65)⟩,⟨(R u86 Z1136 86),Z4773,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1996,(R (R Z5168 u56 56) u78 78),Z1996,Z1996⟩,⟨(R (R Z2760 u22 22) u56 56),Z6729,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z304,Z3884,Z7779,Z304⟩,⟨(R u86 Z1230 86),Z4876,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2177,(R Z5339 u84 84),Z2177,Z2177⟩,⟨(R Z2970 u60 60),Z6908,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4182 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,(R Z4978 u76 76),Z1519,Z1519⟩,⟨(R u45 Z2331 45),(R (R Z5587 u90 90) u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,Z7119,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z795 16),Z4524,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u107 Z1827 107),(R Z5067 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z5805,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,Z7288,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3733,Z7580,Z146⟩,⟨Z1153,(R Z4793 u84 84),Z1153,Z1153⟩,⟨Z2047,(R (R Z5189 u56 56) u78 78),Z2047,Z2047⟩,⟨(R Z2812 u56 56),Z6790,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z340,(R (R Z4050 u76 76) u78 78),Z7800,Z340⟩,⟨Z1280,(R (R (R Z4905 u76 76) u78 78) u84 84),Z1280,Z1280⟩,⟨(R u43 Z2225 43),(R Z5395 u84 84),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3080 124),Z6948,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z512,(R Z4240 u56 56),Z512,Z512⟩,⟨Z1585,(R (R Z4997 u76 76) u91 91),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5641 u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7194,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u86 Z928 86),Z4648,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1873,(R (R Z5102 u78 78) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2587 49),(R Z5858 u56 56),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,Z7431,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7466,(R u65 Z25 65)⟩,⟨Z1001,(R (R Z4739 u76 76) u91 91),Z1001,Z1001⟩,⟨Z1939,(R (R Z5126 u78 78) u90 90),Z1939,Z1939⟩,⟨(R u124 Z2659 124),Z6366,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,Z7656,(R u1 Z200 1)⟩,⟨Z1180,(R Z4831 u90 90),Z1180,Z1180⟩,⟨Z2082,Z5263,Z2082,Z2082⟩,⟨Z2838,Z6848,Z2838,Z2838⟩⟩,⟨⟨Z365,(R Z4104 u76 76),Z365,Z365⟩,⟨Z1371,(R Z4930 u76 76),Z1371,Z1371⟩,⟨(R u43 Z2251 43),(R Z5527 u91 91),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),Z7005,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4388,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z5030 u76 76),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u49 Z2493 49),(R (R Z5694 u56 56) u91 91),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7508,(R u1 Z43 1)⟩,⟨(R u86 Z1124 86),(R Z4759 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1982,(R Z5146 u78 78),Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z269,Z3866,Z7706,Z269⟩,⟨Z1196,Z4852,Z1196,Z1196⟩,⟨Z2098,Z5305,Z2098,Z2098⟩,⟨Z2890,Z6873,Z2890,Z2890⟩⟩,⟨⟨Z392,(R (R Z4144 u78 78) u91 91),Z392,Z392⟩,⟨Z1497,(R (R Z4950 u76 76) u84 84),Z1497,Z1497⟩,⟨(R u109 Z2317 109),(R Z5568 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z7079,Z3205,Z3205⟩⟩,⟨⟨(R Z774 u80 80),(R Z4462 u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1768,(R Z5050 u76 76),Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z5741,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3386,Z7261,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7538,(R u1 Z100 1)⟩,⟨(R u86 Z1140 86),Z4778,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2020,(R Z5173 u78 78),Z2020,Z2020⟩,⟨(R u86 Z2773 86),Z6742,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z310,(R Z3976 u76 76),Z7783,Z310⟩,⟨(R u96 (R u86 Z1241 86) 96),Z4887,(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2201,(R (R Z5358 u84 84) u91 91),Z2201,Z2201⟩,⟨Z2978,Z6916,Z2978,Z2978⟩⟩,⟨⟨Z469,Z4198,Z469,Z469⟩,⟨Z1538,(R (R Z4983 u76 76) u90 90),Z1538,Z1538⟩,⟨(R u45 Z2335 45),(R Z5600 u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3252,Z7139,Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4540 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R Z5072 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z5819 u56 56),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3472,Z7402,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z161,Z3741,Z7600,Z161⟩,⟨Z1157,(R Z4798 u84 84),Z1157,Z1157⟩,⟨Z2051,(R (R Z5196 u84 84) u91 91),Z2051,Z2051⟩,⟨Z2818,Z6798,Z2818,Z2818⟩⟩,⟨⟨Z348,(R (R Z4058 u76 76) u84 84),Z7816,Z348⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z4910 u76 76) u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2230 107),(R Z5403 u84 84),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3092 124),Z6955,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4258 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1590,(R Z5003 u76 76),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5648 u56 56) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3301 124),Z7200,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z957,Z4674,Z957,Z957⟩,⟨Z1878,(R Z5107 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R Z5865 u56 56),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3522,Z7437,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33584 ok33584)
