import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s28231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 8781695104366632828964) (lf 57349)) (node (lf 88858040197222780681601030) (lf 918826692624613416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443769540) (lf 1144006672785080360) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1062977062656868435) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152083657170948) (lf 3490145) (lf 8707800059272789360708) (lf 9740205152083657170948)) (node (lf 128654337392778) (lf 1144050654458658936) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716473473078771784) (lf 16643981358) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826572574799) (lf 738678309214519308) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 819744752580083736) (lf 97316511015049) (lf 97316511015049)) (node (lf 2007205) (lf 7822338305145354944536) (lf 2007205) (lf 2007205)) (node (lf 8120901717) (lf 112163608428616) (lf 8120901717) (lf 8120901717)) (node (lf 13724936101522781798484) (lf 747685509006147604) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560988168) (lf 1335420) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17047216310) (lf 954849988058808350) (lf 17047216310) (lf 17047216310)) (node (lf 1585320401457348688) (lf 139646433460288) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953151) (lf 882803394237464626) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3162431) (lf 8560226090190170095654) (lf 1597579)) (node (lf 22542605918217) (lf 136349106503726) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 100059182383148) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 828750301493657608) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454313395251101828) (lf 3162479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060971) (lf 9150341748868272947224) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085524113) (lf 1008918473160097838) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913796814) (lf 7231862344203410636812) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1204243) (lf 107213658374184) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1143997876692549656) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 131955220676686) (lf 14564270233) (lf 14564270233)) (node (lf 17114800375) (lf 7010555462912068419604) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579275) (lf 1144024267454660680) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 918821193724297246) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 954875279510765644) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1044939577892864062) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 8781695107665167712298) (lf 11074084997)) (node (lf 57727649128457) (lf 14228258900) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 13825065004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 1008889885857529880) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 131953610063926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 1153055654421626892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220755) (lf 1335342) (lf 1220755) (lf 1220755)) (node (lf 66524279136281) (lf 1080950779504066590) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056415) (lf 16644014200) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 765703206855852070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613777367054) (lf 131954482577520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 954855485616783400) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1144050653250683000) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 140753327358060) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 8707800048277673082928) (lf 10134560903)) (node (lf 128105521160357) (lf 1117002668415320136) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297806) (lf 1144030862041055276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 7674701293364533772296) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378164161762451490) (lf 136349643374616) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 974871) (lf 927841587118587958) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 8781388847497343172622) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893331) (lf 1597504) (lf 10268893331) (lf 10268893331)) (node (lf 136901614182553) (lf 8855256897381701435422) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843421) (lf 112158508154944) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 1044928582776586282) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863905425) (lf 1116976280136253464) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 109962437656616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 107762877620292) (lf 15906676901) (lf 15906676901)) (node (lf 3473689) (lf 8560081973902582349860) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 548875) (lf 3391789) (lf 6789194543922755797030) (lf 548875)) (node (lf 100616656707719) (lf 92368641425448) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769480) (lf 900812292772921384) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500738633) (lf 6272532570977943535624) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 92919001325703) (lf 3195235) (lf 1153052360450097232) (lf 92919001325703)) (node (lf 59926672416811) (lf 86871619387416) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595533) (lf 116553870213166) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438291535) (lf 801728703997820940) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 97316510998665) (lf 1080947480969371672) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638441930803) (lf 918817895189413912) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288921) (lf 131954818023496) (lf 6510288921) (lf 6510288921)) (node (lf 16712114405) (lf 828750302298963988) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969714099905612644488) (lf 109962102112320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356228145) (lf 86869740617758) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 8855365006862502707272) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099733975230) (lf 1071954578587369522) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3440961) (lf 7010555475006696325162) (lf 872488965)) (node (lf 57727649128487) (lf 900819990696493110) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939107644646129676) (lf 123151745138732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899561) (lf 1062937482117349384) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 819738698689380376) (lf 61026184060943) (lf 61026184060943)) (node (lf 8265082710607389065360) (lf 113258019799086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 7010528436916257636364) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 360483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 756691603112132638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 123159530176596) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 765702107344224292) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 112163273277516) (lf 10805747853) (lf 10805747853)) (node (lf 97926681115941660810297348) (lf 8265096195010743402526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1144026463994871884) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 1044942876427747396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 7231925414389403238448) (lf 13221601413)) (node (lf 101716168335525) (lf 1179772) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 16643981356) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 7674611221371986198536) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270128132100) (lf 3473785) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605737) (lf 819738699360550936) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 900819985864589366) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 765699907113009166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295441557) (lf 131954482479150) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 10603577374) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 927851479636181056) (lf 1663131) (lf 1663131)) (node (lf 141303956185273) (lf 882796797167697958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104910) (lf 711652313672171544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 900812289283047464) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 936825693877698572) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 7674701319752812838968) (lf 13355835527)) (node (lf 128104984289417) (lf 1080976070419546188) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535523156041) (lf 12214255662) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 8560226073697495678984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 918817891968090136) (lf 16308953267) (lf 16308953267)) (node (lf 1777863) (lf 1080963974449463350) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 7010528438015769264142) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 14227767331) (lf 10671546515) (lf 10671546515)) (node (lf 35738356211743) (lf 109961766567966) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 1080977167783411776) (lf 794719) (lf 794719)) (node (lf 1711436586065756252) (lf 140748898172970) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 352291) (lf 86871082647582) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 131952670539816) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 129757338665068) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 7674674287159932289060) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 8707655927592038826022) (lf 1335429)) (node (lf 819747502366670982) (lf 112159850332204) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893214411) (lf 8265096200508301541416) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 8781289765007005958152) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 9150296712871999160344) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573265) (lf 139646432968750) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 936836692819181580) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114910844559501) (lf 10940039198) (lf 114910844559501) (lf 114910844559501)) (node (lf 93694038668630720082395158) (lf 8855392002071987912728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272277) (lf 116561923440716) (lf 15101272277) (lf 15101272277)) (node (lf 8121147507) (lf 1062937482922655764) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822190145161560200) (lf 116561319460928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028272) (lf 8855337962174994251806) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 9150666034429723279432) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304358969585) (lf 882806692772347960) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 9002803834970951778346) (lf 1409392645)) (node (lf 31339370061861) (lf 1080963975791640630) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 12214255660) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 6493992579054663139336) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743823) (lf 1008889885857513496) (lf 34637770743823) (lf 34637770743823)) (node (lf 696403) (lf 136347764326446) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 7231916387398939181068) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243006692703223812) (lf 112161125400620) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 8855193846986918133790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 139652204838996) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 855774099891798052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220749) (lf 1008922875703066708) (lf 1220749) (lf 1220749)) (node (lf 117111478853765) (lf 9371900839435329765406) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1144027563506499662) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1044949473497514064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 8560118009296671146032) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 113259361976384) (lf 97318121824393) (lf 97318121824393)) (node (lf 100948774286038799349235726) (lf 1117002666804314156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 7674638242969750470664) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472331) (lf 3219847) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914795126824) (lf 819738703387082776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9002984002601856041108) (lf 1116992771199598646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 855771899660582926) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220741) (lf 13087719478) (lf 1220741) (lf 1220741)) (node (lf 12416639129) (lf 954849988058660894) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 1117002666804314176) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812229816) (lf 1098969579281874982) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805829777) (lf 10201727000) (lf 10805829777) (lf 10805829777)) (node (lf 57729259987013) (lf 100066832859176) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 116009483894820) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 6789167521225479897124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3408215) (lf 7674728341350577111096) (lf 1122313)) (node (lf 8560118005452542083208) (lf 954876380364570702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843434569) (lf 100063880069166) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 1153035862943596552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600770206283894702214) (lf 1179683) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466517) (lf 1080947480969347096) (lf 1466517) (lf 1466517)) (node (lf 1728663) (lf 13690830912) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1153022669206519822) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 123155906297886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 1080980466318344256) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 882802294725836848) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400995) (lf 1080950781652107294) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 900812289283194920) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 17181696160) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 1153022670682914852) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 7010591501604692099110) (lf 1335431)) (node (lf 1035927981061849222) (lf 100065222246446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 9371954888128416448552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 747685508200841224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261177481) (lf 3342697) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068262641749675245580) (lf 92369177608216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132506252353741) (lf 1008916274136809518) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 6272631652368769122316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638247921714299016) (lf 1008895937332641822) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407757334) (lf 1080947481775046680) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 13691224140) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 7231862348601457147924) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302683) (lf 136350381572160) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 7600977379558972555294) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1144024264971616328) (lf 843877) (lf 843877)) (node (lf 141304291852528) (lf 1098979474886524984) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 7674728333653995716650) (lf 4630683653)) (node (lf 57728185999397) (lf 1179712) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 1116992771199516716) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 8781388844198808289288) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3277173) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 10200924184) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 109963377180726) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 7010591487311040937996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243039678052057092) (lf 131954482479148) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 86864505962526) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 139653010145376) (lf 1810643) (lf 1810643)) (node (lf 113643491687329514818043960) (lf 1062939682751217700) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 1116979577328959518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 9372062998708729348180) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 1099005863165591656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 8560145030894435418160) (lf 4764803079)) (node (lf 101716705222821) (lf 9664692288) (lf 101716705222821) (lf 101716705222821)) (node (lf 131405666967695) (lf 113258019799084) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 7674674271766769500168) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16107577488) (lf 113259898847256) (lf 16107577488) (lf 16107577488)) (node (lf 729111) (lf 9371846809433940754486) (lf 729111) (lf 729111)) (node (lf 141303419347121) (lf 6789140487533087719438) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 1080971125167358006) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 819741997895434270) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369941) (lf 954875276826345536) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 828755800662409258) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954577) (lf 927825095786348568) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535120437257) (lf 9150404808059149271080) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 116010289201200) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 8781415881189735350308) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9003056044246666379320) (lf 9740205143286557491204)) (node (lf 10994736874783047434250) (lf 1117024658647875696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192781) (lf 13825065006) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957302051020) (lf 720657313635139596) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 927828394254614662) (lf 13087408192) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515669) (lf 7822320290746845429784) (lf 1515669) (lf 1515669)) (node (lf 9076798002143725928598) (lf 16107044928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 8560226076996030562318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 16107044931) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216607263) (lf 139648580960286) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 1117024657037197376) (lf 1843297) (lf 1843297)) (node (lf 141304358985975) (lf 1071953479075741744) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10773348923200854310916) (lf 819747500822282280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595131529) (lf 1008898681950699560) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1071972720797663268) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 8781505953182282924068) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 9003074047650059616292) (lf 548869)) (node (lf 88859811120685952419553314) (lf 954855489643642920) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7969930299079227113608) (lf 7527172394363048755240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1071984268823871592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432583) (lf 3514795) (lf 8707908145663846449220) (lf 84122371432583)) (node (lf 128654337392778) (lf 139647641436284) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716473473078755400) (lf 1015854) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 747685508469276684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 10939990040) (lf 114908697059465) (lf 114908697059465)) (node (lf 2007189) (lf 8265060162915189489688) (lf 2007189) (lf 2007189)) (node (lf 5973385241) (lf 113263120072776) (lf 5973385241) (lf 5973385241)) (node (lf 13724936103172250566740) (lf 765699907515662356) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330573028832560971784) (lf 1597564) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139650796011678) (lf 1008893184392560670) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457315920) (lf 7600977402648716738632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358887615) (lf 936846589766008882) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1153035864956862502) (lf 1597587)) (node (lf 57727112241189) (lf 9664692270) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 376876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 882793497022201864) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793297612932) (lf 3244399) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 756688308603781144) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178546321) (lf 1117004865827602478) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374734) (lf 8707601870102859120652) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3422724115) (lf 11275624488) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 756691601904173086) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 136353267253326) (lf 16711884953) (lf 16711884953)) (node (lf 16712130743) (lf 8560081965106489327636) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319067) (lf 1080976073842098252) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 9371864810638310735902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 9371954907919625748556) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1062953976402378814) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 9003056036550084984874) (lf 13221568645)) (node (lf 57728185999369) (lf 15033565280) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 14227767340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742763) (lf 8781397851398063046664) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1116976278525034520) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 136351656640566) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 720657313769357326) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 1597486) (lf 14295408787) (lf 14295408787)) (node (lf 35737953443865) (lf 1116979577059901470) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 139654620758136) (lf 2056403) (lf 2056403)) (node (lf 141303956283625) (lf 792724804620124198) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014031999119) (lf 1144046257687216240) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893181639) (lf 1116985074618040360) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 950373879711924232) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 140753864228980) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 8707908134668730171440) (lf 11208302727)) (node (lf 128104447385737) (lf 109960827469896) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 1117024657037197356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722466349) (lf 8560145008904202862600) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11289920813158002606098) (lf 10201563160) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038938879508502) (lf 9371873831031705026614) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014896) (lf 6494001589552452780046) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671562903) (lf 13423370312) (lf 10671562903) (lf 10671562903)) (node (lf 1116994424628641944) (lf 9150404802561591132190) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14832804045) (lf 1144026463994478656) (lf 14832804045) (lf 14832804045)) (node (lf 139654823035114) (lf 1062942981286101034) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1008894837821472912) (lf 83572548403224) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527523827993837576) (lf 112161460944936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 116011631378500) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 8707655926492527198244) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 7010555472807673069606) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 9664053292) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443753096) (lf 9371846801737359360040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 7010402333927667777544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110511187370119) (lf 3228003) (lf 8781713156148537688168) (lf 110511187370119)) (node (lf 24741897609229) (lf 711652308303462424) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858316945) (lf 131948912050222) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438094895) (lf 828750301762093068) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697043081) (lf 1116982327987077144) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 8265069170114444247064) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 136352864600136) (lf 8120901705) (lf 8120901705)) (node (lf 16712114389) (lf 882793497827508244) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161576596) (lf 112161125400640) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047669808) (lf 1144001175226941470) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345441441) (lf 927851482723237960) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099197104318) (lf 1098976176351641650) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 7231916403891613597738) (lf 1409359877)) (node (lf 31338833174537) (lf 918834389206007862) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 131948911902764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 1098966279136378888) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743847) (lf 10200907800) (lf 34637770743847) (lf 34637770743847)) (node (lf 8855378520966094717072) (lf 1008922871206674478) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 8707628891700623392780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 1335340) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7379454321087469649950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 131955623329876) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 792723705108496420) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319061) (lf 1117005968225271886) (lf 1319061) (lf 1319061)) (node (lf 97926681115943859833552900) (lf 8855392005370522796062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 8855392031758801862734) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1062957274937262148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 8560090987698906873904) (lf 11074183301)) (node (lf 92919941079177) (lf 17046831230) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 1015852) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 8560054936911655288840) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006484530044932) (lf 3506553) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 62125695672361) (lf 7527091320773662916632) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 918834384642506806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 792721504877281294) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876933) (lf 136350381572142) (lf 10268876933) (lf 10268876933)) (node (lf 11511308769138242404392) (lf 86865713938462) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056347) (lf 954873077803057216) (lf 2056347) (lf 2056347)) (node (lf 136904835801273) (lf 936839992696242214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843072142) (lf 83572547747864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 1008898681950552104) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 950349690858405902) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 8560036937906308562980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 8707718987882426777656) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 1117004867438575692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412365) (lf 100059853537326) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 8707800026287440527368) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 927825091357048856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023641) (lf 1116992771468492854) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 8560054940210190172174) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 14228676692) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 112160789856286) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 1117005965339246656) (lf 778319) (lf 778319)) (node (lf 1711436586065690716) (lf 801737501433020464) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 417827) (lf 10604380190) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 136350717116456) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 134154579869812) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 8560118002699601379364) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 8781442903887011250214) (lf 1597573)) (node (lf 1035927981128999074) (lf 131951059927084) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772262603) (lf 8855392010868080934952) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 720657313366704136) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 711652312329994264) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595473) (lf 918844280247222318) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 1044923083876270092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114910844559497) (lf 13087522846) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855654) (lf 9150539907251877609496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368585) (lf 123158993305676) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 1071944682177413140) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 123156241842240) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 9150485867354883948574) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191840) (lf 1080973870054113352) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304358969569) (lf 936849888300892216) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8560118005998136262698) (lf 2483134469)) (node (lf 26940786647049) (lf 1116992772810670134) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 918834384642424876) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 7010501413119470108680) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 61027123585067) (lf 1080947480969183256) (lf 61027123585067) (lf 61027123585067)) (node (lf 679955) (lf 1144050653250650158) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 8707655913298387664908) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981044251920580612) (lf 112163272884268) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 9150341752166807830558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007691) (lf 131956428636256) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 882795697656070180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1810581) (lf 1008922877850550356) (lf 1810581) (lf 1810581)) (node (lf 125908377247941) (lf 9150666011339979096094) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1008922873085821012) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1062963872007028816) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8707691961886615994416) (lf 1105927)) (node (lf 128104984289447) (lf 123154966773824) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465358) (lf 1080976068271767596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 8560081958509419560968) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3375485) (lf 9731940485) (lf 9731940485)) (node (lf 132503030800529) (lf 10201071640) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002017000365523092) (lf 100063880151094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 1098966279539032078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 900819991971561526) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 1116979577059917854) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 109959484866624) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 140748629737510) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813471) (lf 83572547911704) (lf 15100813471) (lf 15100813471)) (node (lf 40136939708425) (lf 819747495453573160) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 122606553661476) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 7010528450110397169700) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 8707800052675719594040) (lf 40133852209157)) (node (lf 8560118009301034107016) (lf 1117005966950203470) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62128917192783) (lf 524334) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218402152652) (lf 8707908112678497615880) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927820697673220230) (lf 1335440) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 2007219) (lf 1116976278525181976) (lf 2007219) (lf 2007219)) (node (lf 2023623) (lf 13825065024) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 8781505941087655018510) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307647519) (lf 131951999451166) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 1117009263874179136) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 936845490254381104) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1466531) (lf 1116979578671136798) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 918826688061112360) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 950356289404665892) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 7674701308757696561188) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 8560118003799113007142) (lf 1597575)) (node (lf 1384489) (lf 1179694) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9150666016837537234984) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 765699906710355976) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110512261243017) (lf 3195245) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 756688304577249304) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 1117002666804314158) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 6493992581253686394892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850316) (lf 1008913529518686238) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9372026936926361485336) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 139651667968076) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 6494001592850987663380) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 10939760704) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 7822338308443889827870) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 8855365009061525962828) (lf 876647) (lf 876647)) (node (lf 141304291852512) (lf 140749837697080) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 8560172049193664806954) (lf 4630814725)) (node (lf 57727112224777) (lf 13422952520) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 524332) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 1153011673687425032) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585039) (lf 83567179055128) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728659) (lf 112162400469046) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 8560117989505461846028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1243039678253408260) (lf 136350381572140) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 10603560990) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 136355548954736) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 1071946882005975076) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960965571011592206) (lf 1144037461594194016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 9372062969021915398174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1144030862041382996) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 140753058922600) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 8707718983484380266544) (lf 2617368583)) (node (lf 97318121808009) (lf 139647641436224) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532684431) (lf 1008922871206674476) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930667) (lf 8560117987306438590472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 131953274978448) (lf 116558433779736) (lf 131953274978448) (lf 131953274978448)) (node (lf 778263) (lf 9150503894947532996662) (lf 778263) (lf 778263)) (node (lf 141303419314385) (lf 7010501416418004992014) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080579607) (lf 524323) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 7379517371482252951582) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 1008918473160097856) (lf 8389369933) (lf 8389369933)) (node (lf 8523849851) (lf 855777398426681386) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805780625) (lf 954846693550620696) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 819747499480105000) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 122607358967856) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 9002776810074652622884) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 1153051259327840312) (lf 9740205152082650513412)) (node (lf 11476942986) (lf 131951060025456) (lf 11476942986) (lf 11476942986)) (node (lf 62128917192777) (lf 14227767342) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307833233612) (lf 6051198665889813790732) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 79724190736521) (lf 123158389719136) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007225) (lf 8265042148516679974936) (lf 2007225) (lf 2007225)) (node (lf 1777753) (lf 16643981376) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 8707908115977032499214) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330428896601853558792) (lf 16107724912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11732696719620923899934) (lf 900806791725056030) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 12986944728738600517712) (lf 131949717749824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985967) (lf 1098975076840013872) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11342749829) (lf 11275468840) (lf 11342749829) (lf 11342749829)) (node (lf 128107668971721) (lf 1080956277062369320) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1044951123838697520) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 1153055656032239652) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1080956279210246184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 7822320299542938452008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 720652915320127496) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454791) (lf 3539297) (lf 1153051260133146692) (lf 92918464454791)) (node (lf 26941055131685) (lf 711652306961285144) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858317001) (lf 17046683694) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856700463) (lf 765699906978791436) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97317584773263) (lf 13087473688) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098979476094877844) (lf 8855355973274968883224) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510288969) (lf 116561655005256) (lf 6510288969) (lf 6510288969)) (node (lf 16712114419) (lf 792721505279934484) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715094462601) (lf 17046986878) (lf 101715094462601) (lf 101715094462601)) (node (lf 17047216286) (lf 1080950779504230430) (lf 17047216286) (lf 17047216286)) (node (lf 141302345474257) (lf 8855355999663247949896) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204578824383) (lf 1044932980823097394) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8781695105466144456742) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 12214992950) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344237589254090412032012) (lf 4295344172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803301) (lf 936836692550746120) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793767399558) (lf 3285391) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 9371702677753190219800) (lf 61026184060967) (lf 61026184060967)) (node (lf 132506252353681) (lf 112158508154926) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341966) (lf 6494019602851450667020) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013707411) (lf 13087604776) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 6715371534432717832222) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187708924056) (lf 13825441870) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114783987) (lf 8707655917696434176020) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269909) (lf 1117004868713644108) (lf 1269909) (lf 1269909)) (node (lf 55531042054213) (lf 9150512888952648220702) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 1080976069077368908) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 140750240350270) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 9003074050948594499626) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 16107307120) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8707854107422429315212) (lf 15033172012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 1153012773199069192) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 83571205586968) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 12214829110) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 738678309348737038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 109964249595950) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023593) (lf 86869740453918) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 17046683772) (lf 1728667) (lf 1728667)) (node (lf 141303956283609) (lf 801732003874881574) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8191075032088930599054) (lf 139648916504700) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 11274666024) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 936823495659749384) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 9003074054247129382960) (lf 13355786375)) (node (lf 101716705222793) (lf 1144024266179592264) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092016033906830) (lf 131949717749804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792429613) (lf 8781505937789120135176) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 1378164161560985618) (lf 139648178307096) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777875) (lf 9150539923744552026166) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 7010510423617259749390) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893319) (lf 13691805772) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 819742001921966110) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 954876376337989696) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347548) (lf 1071950180540858410) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 303139) (lf 1143997877900525592) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 116559507521576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 122608701145156) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 9002803831672416895012) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 7231916401692590342182) (lf 1106053)) (node (lf 127004935774343) (lf 100065222246444) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 8855355982071061905448) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7674485120582419595272) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84122371432581) (lf 3309923) (lf 1153055660864077932) (lf 84122371432581)) (node (lf 59926403964965) (lf 7379409281792660979736) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 136347495432238) (lf 123709085573321) (lf 123709085573321)) (node (lf 110621361578709332567834670) (lf 855771899526365196) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 97317584773261) (lf 1116976278525206552) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638441930791) (lf 9150512885654113337368) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 13422788680) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 936836693356052500) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822186296669536392) (lf 113260637044800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 7527172388865490616350) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345375905) (lf 8265096218100487585864) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881518900173848766) (lf 140749435043890) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 8560081977201117233194) (lf 2483101701)) (node (lf 57728185999399) (lf 927841588460765238) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082829) (lf 136347495284780) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 140748226887688) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 918817891967926296) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609906933904) (lf 1117009263874179118) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 6789194529629104635916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074131) (lf 548908) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 7527028273677414498334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 136353669906516) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 801730904363253796) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1319053) (lf 113260637421646) (lf 1319053) (lf 1319053)) (node (lf 117111747322053) (lf 9150539910550412492830) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 1080977168588996686) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098986071956291652) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 8707664940288851722288) (lf 13221666949)) (node (lf 128104447402149) (lf 109960827043904) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 17046683692) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 8781415865796572561416) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3539321) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446957) (lf 8264961083723387158552) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117540287063797563540) (lf 1008906378532094006) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363505) (lf 801728704132038670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108257235077) (lf 10939760686) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308765289750265880) (lf 900806791724908574) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956932425629850) (lf 1008916274136809536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360920) (lf 1044926383753330726) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140077751713934) (lf 83572547764248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 1080956277062221864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 116009215361044) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 8781397866791225835556) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 8781505964177399201848) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 112159850725452) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 1008906378532012078) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 8781587002582412951560) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124972175) (lf 10939924524) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515699) (lf 954846689523925016) (lf 1515699) (lf 1515699)) (node (lf 1777815) (lf 1144014369366966326) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 7010564466812788293646) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546503) (lf 15033172003) (lf 10671546503) (lf 10671546503)) (node (lf 35738356146207) (lf 113260301500446) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 113258019799104) (lf 1040479) (lf 1040479)) (node (lf 1711436585663037532) (lf 828759099197292592) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1351843) (lf 86871082795038) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 11275305000) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 134155385176180) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 8707691955289546227748) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 9002803832771928522790) (lf 1138823)) (node (lf 1035920284480454790) (lf 136349106503724) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 9150539916047970631720) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 7674512142180183867400) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 92919001391241) (lf 3260777) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 9371657641756916432920) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556937) (lf 927851479636181038) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 1062937482385784844) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6493974569610265067656) (lf 900827138461597726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730989123407855638) (lf 954846692208443416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 131955086458956) (lf 16711885013) (lf 16711885013)) (node (lf 8121147495) (lf 1098966279941685268) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595987) (lf 123158389325888) (lf 2080595987) (lf 2080595987)) (node (lf 175926222979120) (lf 900806795214782494) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397716005126304) (lf 1117002667073142856) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358904033) (lf 1044936279357980728) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 8707691958588081111082) (lf 4630618117)) (node (lf 57727649128485) (lf 100065222819894) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 1008906378532012076) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 7674584199774221926408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 1116976278525018136) (lf 61026049810447) (lf 61026049810447)) (node (lf 1745107) (lf 139646433460270) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 8781442889593360089100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408274) (lf 116559171977260) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1515577) (lf 756691607138664478) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 136354475212896) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 936838893184614436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1810573) (lf 1080980471888609364) (lf 1810573) (lf 1810573)) (node (lf 117111747289221) (lf 1080950780309930014) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1080980467123880020) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1098992669026058320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1153022671488221232) (lf 1006706695)) (node (lf 128105521160359) (lf 131951059927104) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644899552838074382) (lf 1117004865827602476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 1153018270757289992) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758505101) (lf 3391869) (lf 13758505101) (lf 13758505101)) (node (lf 11879645328) (lf 109961363914776) (lf 11879645328) (lf 11879645328)) (node (lf 729159) (lf 9150485880549023481910) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 6125057700878335901710) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1745045) (lf 900827140072210486) (lf 1745045) (lf 1745045)) (node (lf 101717107875993) (lf 86869740470302) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 1144024264971190336) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302006923448) (lf 792727003643379754) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88521357598865) (lf 900803498022076440) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259986953) (lf 7822239234749645635624) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 116009886548010) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 7674611236765148987428) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 1153035866164822072) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 113259362353230) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 53331750395977) (lf 13422362670) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957302051044) (lf 8781695088973470040072) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 927828394321764490) (lf 1179715) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16443138213) (lf 83571205734424) (lf 16443138213) (lf 16443138213)) (node (lf 1630359) (lf 14227767360) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 1153025967741452302) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253401) (lf 16107044899) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 136350046027806) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089183) (lf 116556554731584) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1044931881311469616) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 86871083286558) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 927833887450071080) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 936838888017231908) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 8560145024297365651492) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 7674728331454972461094) (lf 1204363)) (node (lf 26940786663461) (lf 112159850332206) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 1080956277868068904) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 792721504474628104) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637904994347) (lf 7379454317788934766616) (lf 34637904994347) (lf 34637904994347)) (node (lf 132505178579089) (lf 109959484866606) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 6789140486433576091660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252850312) (lf 1080971123556745246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015777091751) (lf 1116976278794076184) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 116562057658446) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 6494019607249497178132) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1117002669690388552) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 8855355976573503766558) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 8855392030659290234956) (lf 942183) (lf 942183)) (node (lf 141304291786976) (lf 882809991307231294) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 8560226092389193351210) (lf 9463472261)) (node (lf 31339370061833) (lf 13691387980) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132676) (lf 13422362668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 6494001586253917896712) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3342709) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 900803493190025240) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 116560447045686) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 8707691942095406694412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 13087244332) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 918821190502809630) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 16107143280) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 1098968479770247204) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399830) (lf 1144037463741677664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 1144001175227432990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1117024657305698416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1071986464424575084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 8781505959779352690736) (lf 4764852231)) (node (lf 128104984289445) (lf 927851484065415240) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297862) (lf 1080980466318344236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792478797) (lf 8781478916191355863048) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794827) (lf 3506557) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 123155503644696) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 918834387863830582) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 7674584203072756809742) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691192343) (lf 1335360) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 7527091324072197799966) (lf 16711622825) (lf 16711622825)) (node (lf 15101305045) (lf 1080976068271767616) (lf 15101305045) (lf 15101305045)) (node (lf 8389615723) (lf 882798996190953514) (lf 8389615723) (lf 8389615723))) (node (node (lf 15100813465) (lf 1008889889079164952) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874249) (lf 9371765736944066543656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 116010423418930) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 6789194542823244169252) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 8707746012778725933118) (lf 79791760605869319544422404)) (node (lf 15704875170) (lf 1144046256412147824) (lf 15704875170) (lf 15704875170)) (node (lf 101553901350691461298487368) (lf 15033172014) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957302001868) (lf 6493920523659648335884) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 97316511015053) (lf 136352529252472) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443187365) (lf 9150485864056349065240) (lf 16443187365) (lf 16443187365)) (node (lf 6510288981) (lf 1015872) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250681444) (lf 9003056021156922195982) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573011789929414664) (lf 16644333688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833759) (lf 918821190502973470) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 136347764326464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985919) (lf 140749300826160) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1026913085091496068) (lf 92368640933928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 1116985074618204200) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 936849883133509688) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 8560226089090658467876) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 6494019617145101828134) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1116985076229275688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 9150485872852442087464) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755017) (lf 7674476113383164837896) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110510650499207) (lf 3162467) (lf 8707908152260916215888) (lf 110510650499207)) (node (lf 26941055131661) (lf 711652307095502872) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 109955995140142) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 792721504743063564) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559503) (lf 89620398735384) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 9150503878454858579992) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 123158724870216) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 801728704534691860) (lf 16443662549) (lf 16443662549))) (node (node (lf 6789122479188201341064) (lf 17047249022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139650796011678) (lf 1116979577060065310) (lf 139650796011678) (lf 139650796011678)) (node (lf 141302345441489) (lf 918844283468480584) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099734106334) (lf 1062947379332612146) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3408193) (lf 6789194546121779052586) (lf 1089541)) (node (lf 26940786663433) (lf 100065222328374) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 112155286683692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 1044923083607834632) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399556) (lf 3342703) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994319) (lf 83565971079192) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609906966728) (lf 1008919572671741998) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144045712696983758) (lf 6789167508031340363788) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013723795) (lf 92369916002344) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 92369580261406) (lf 105015642841239) (lf 105015642841239)) (node (lf 761931) (lf 139651802185806) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 747687708834709540) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269901) (lf 112161125793868) (lf 1269901) (lf 1269901)) (node (lf 97926681079912863791333380) (lf 927828392979054622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9372062994310682837068) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 936856485370658884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 1153055656434892842) (lf 11074117765)) (node (lf 97318121824421) (lf 16644178040) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898083468) (lf 16107044908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 7010528434717234380808) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62126769446959) (lf 100065759117336) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771141) (lf 139650191573046) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 747685508603494414) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253525) (lf 112163272884270) (lf 1253525) (lf 1253525)) (node (lf 66524816023577) (lf 1144001175226777630) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 918844280247222336) (lf 2056395) (lf 2056395)) (node (lf 141303956283577) (lf 828753601639153702) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8191210140627843104918) (lf 139651063988348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 92363272077352) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 1004417075240370184) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 1153051258790969392) (lf 11208351879)) (node (lf 128105521225897) (lf 1008918476381487180) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712209) (lf 1144050653250650156) (lf 1712209) (lf 1712209)) (node (lf 59930162339885) (lf 7674728314962298044424) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 113809185431691) (lf 3473791) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282388627) (lf 900803493190172696) (lf 12282388627) (lf 12282388627)) (node (lf 1827033) (lf 9371900852629469298742) (lf 1827033) (lf 1827033)) (node (lf 9445818464107209818288) (lf 8781397854696597929998) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282175639) (lf 13826023502) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211759) (lf 10603724830) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 1008919572671742016) (lf 1810637) (lf 1810637)) (node (lf 1711436586065756268) (lf 1098971778305130538) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 319523) (lf 756691608480841758) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 123156577386536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 129756533358700) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 1153018272636338212) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 8560081975002093977638) (lf 1138821)) (node (lf 127005875298439) (lf 1179692) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302231115) (lf 918826691282436136) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 8559928836122088685576) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92918464454789) (lf 3342691) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964941) (lf 8855148807692109463576) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353743) (lf 8322023470) (lf 132506252353743) (lf 132506252353743)) (node (lf 110620845065368920025317422) (lf 882793497290637324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114909770817677) (lf 83571205759000) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638307680295) (lf 927825094444171288) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 139651399532616) (lf 8120901657) (lf 8120901657)) (node (lf 1117027414004498644) (lf 1044923084413141012) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7969822190145161576584) (lf 116559171977280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028280) (lf 7822320294045380313118) (lf 175926223028280) (lf 175926223028280)) (node (lf 9445746397716005191888) (lf 8855392028460266979400) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9408965512754617893054) (lf 855785095008075832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8707655929791062081578) (lf 4630585349)) (node (lf 57727112241161) (lf 1008906381753581622) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 139646432821292) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 927825091356885016) (lf 61026049810471) (lf 61026049810471)) (node (lf 8855446076609772716176) (lf 131949717749806) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 7010555458514021908492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074117) (lf 1597484) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 7822176178857304195102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 14228095060) (lf 1007699) (lf 1007699)) (node (lf 2039929) (lf 828752502127525924) (lf 2039929) (lf 2039929))) (node (node (lf 1810593) (lf 1144027565989544014) (lf 1810593) (lf 1810593)) (node (lf 112713432342661) (lf 954849990743326750) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1117005965608026190) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 140750643003460) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 9002812845468741419056) (lf 13221798021)) (node (lf 101716705222823) (lf 112159850332224) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644900102929465414) (lf 1080973869248479276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 7010555456314998652936) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446953) (lf 9150404799263056248856) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406036) (lf 1080963973643763766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 828750301896310798) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295441557) (lf 12215148598) (lf 14295441557) (lf 14295441557)) (node (lf 12416639145) (lf 927828389891784734) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1080973869248479296) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 1062940782262845478) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805829785) (lf 819738704729260056) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 92367298609192) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 122606285127700) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 6494019616045590200356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 1153025970560024632) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 1144026465202847820) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412361) (lf 1116992771199516718) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 9002947931467330224136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 711647915559436422) (lf 13087408174) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466533) (lf 1008889885857677336) (lf 1466533) (lf 1466533)) (node (lf 1728711) (lf 13422362688) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 7010591488410552565774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282224791) (lf 15033720928) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956079) (lf 116558836432926) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 1008922871206674496) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 855780696961564720) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 900806796556959774) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 139649252048936) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 17181597856) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 8781478931584518651940) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1153018272770555942) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9664692268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1008898683830009896) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 738678308946083848) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110511187435657) (lf 3309929) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 6715371531134182948888) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724066449) (lf 954873077803057198) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 1098966279404814348) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674566190327676371080) (lf 954852741804097566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104703966975552176150) (lf 9150666008041444212760) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368537) (lf 136353133035596) (lf 14564368537) (lf 14564368537)) (node (lf 8121147447) (lf 140748226986004) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595979) (lf 131954482479168) (lf 2080595979) (lf 2080595979)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 9445746397715736690848) (lf 9372062992111659581512) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303956250849) (lf 1062950677867495480) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 8707718980185845383210) (lf 2483200005)) (node (lf 31338833158153) (lf 1144014370574942262) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 1080963973643681836) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 8560027915313891016712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 1143997876691894296) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 12214337590) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 9002803818478277361676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182981044251920580612) (lf 131952334995500) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 9371702681051725103134) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 15033401440) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 1044925284241702948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 990879889287708812) (lf 1144030864524427348) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412670172896167502018) (lf 9372026940224896368670) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1117009264142909524) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 1062977066146562152) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 7231979457584931782704) (lf 2617319431)) (node (lf 128104447402121) (lf 136349106503744) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 1117005965339246636) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 7674647250169005228040) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 3416479) (lf 13758472325) (lf 13758472325)) (node (lf 16107577512) (lf 112160387203096) (lf 16107577512) (lf 16107577512)) (node (lf 974937) (lf 900819989354315830) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 6272631653468280750094) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295408773) (lf 1080963977066709046) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 100066161770526) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 927853678659469376) (lf 6241820749) (lf 6241820749)) (node (lf 9445854496202495295672) (lf 801734202898137130) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 123705863954585) (lf 918817896531591192) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 8264961092519480180776) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 122606956314666) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 8707628904894762926116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 8781695115361749106744) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 1117015862554853472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 13690830894) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 9003056017858387312648) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927828394321764486) (lf 1597584) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515685) (lf 1143997876692058136) (lf 1515685) (lf 1515685)) (node (lf 2023575) (lf 15033172032) (lf 2023575) (lf 2023575)) (node (lf 68727597867109) (lf 8560172033800502018062) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759301653) (lf 16107462768) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823216672799) (lf 10604216350) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 1144030862041055296) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 1062946279820984368) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10773348921001831055364) (lf 1144001176435408926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502109321) (lf 954855485616947240) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 950373881590972452) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 8707718976887310499876) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 8781532975879558823974) (lf 1335435)) (node (lf 31338833174565) (lf 131951059927086) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1116985074887098408) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 801728703729385480) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189349391) (lf 7822176175558769311768) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353737) (lf 1144024264971190318) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 7010501415318493364236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7674638256168252833928) (lf 1116982328389730334) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505339063) (lf 9372062965723380514840) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 123159127523406) (lf 16711885001) (lf 16711885001)) (node (lf 7986798647) (lf 6567833605142233874452) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579283) (lf 109962102538312) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 9150503881753393463326) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9150539935839179931724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303889133792) (lf 936853186835775550) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 8707908131370195288106) (lf 10000343173)) (node (lf 57728186064937) (lf 13825605710) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117504253868195217548) (lf 13690830892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365801) (lf 918817891967942680) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 123157516910646) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 8707718963693170966540) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876947) (lf 139648916504620) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 954849988058644510) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 139654083887216) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 140748495519780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777399822) (lf 1117024659922944112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 11274649640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1144046255204171888) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1099008062188847212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9002866888664269963312) (lf 9597689991)) (node (lf 101716168319113) (lf 1080973871396290632) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 1117009263874179116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 1153022668803866632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 3359103) (lf 43432789794823) (lf 43432789794823)) (node (lf 1378131176212152338) (lf 131951596797976) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 581655) (lf 9150512902146787754038) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 8560027918612425900046) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691241495) (lf 548928) (lf 3691241495) (lf 3691241495)) (node (lf 16711622809) (lf 7822239229252087496734) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 1117004865827602496) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 936842191719497770) (lf 17114816755) (lf 17114816755))) (node (node (lf 15100813457) (lf 1080947483117223960) (lf 15100813457) (lf 15100813457)) (node (lf 99135754527527676485877828) (lf 11274813480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 122607493185586) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 7010555471708161441828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152083657170950) (lf 3473761) (lf 8781695118660283990078) (lf 9740205152083657170950)) (node (lf 128654337392778) (lf 136349106536568) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716465226540220488) (lf 16107044910) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 107212584632344) (lf 114908697059469) (lf 114908697059469)) (node (lf 1351829) (lf 900803496679899160) (lf 1351829) (lf 1351829)) (node (lf 5973385289) (lf 17046683712) (lf 5973385289) (lf 5973385289)) (node (lf 13724918087124272316500) (lf 738678309751390228) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573028832560988180) (lf 16644595832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819284126) (lf 927828389891932190) (lf 12819284126) (lf 12819284126)) (node (lf 1585320401457348696) (lf 1144050653250650176) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953199) (lf 828760198708920370) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 30239724216359) (lf 900812294115098664) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906121) (lf 92367298756648) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1062965522885083192) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 8781587017975575740452) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p28231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1674056840b054a0a6c71f8e4903d2086c22382ef05fe395c70a8201024600143d044479c7e396418590e284030a94205829b1c7e39240f483bf015a086c2cd859d0be209dc7348805100e09843d387a91cb21ff4408830b088e08023d2c5b30d3d1e8617190df040110ee3d0800a854b02b410d81ed05ee396417f830105de38547378e5702461ba40f587a51c7e0a9418582e3101e1e9c3fe843a8f4b102c1df80ad03da093413d827d016a02ec32686530232424c3728a128877080c10085f300b6434221cc7a500150efe2058e5103da309c2058e5103da370c6e382ff1c2a0efc01880391c0e399c21d8e6b051210e221dc43b22010efe2058e5103da370c6e383bf1cd60a541448e0708733924140c0b5036a069c06082810caa15321dfc2ff1c2a10e4703804706020bbc17b8e6f1cae39641df9101083610ec73385cf22071eb487851019b86371c88048b7916e23444495101836a069c87cc64b0cf50efe25e84bf1cce0e6c21d83bea1e30e5c2e784bf075510e62058e51050e43c4724442f887210bc2a650f18c9a07b413e42838f46203417140ad881639440f680ad21e207f400780471c0e0a1c14a82831c9143c6056840b1ca207b4613c5a30bc239ac14a82891c0e392405a82808fcb233c40647b98f721f925e1c70102722f063d888ba917f204445f880691730e6c1df47fb90721f5e45288b8815b0c04737840b1ca207b46e182ff05ee385472c80ad008e07f486985db1cce39a425f823f0e622f043eb8bc2815b0bdc72c82ef1cae0bfc70a83011cde381c01890d31cce0e5c2e784bf0f5a0eac20d80ad084239ac2f0864d0cf502b670390d31cce0c0473782ff1c2a00c425f82ef1cae048c0f68e490ff6309c2f081fd001a43c405682ff1c2a0bbc72b8123060239bc37481eb05ee39640f68803101a09dc1718645061639b471f85fd04291eb609186e903d620cc41c87a30f5a20343ea88b921f20b8a613ce671c0e39ac2208421184d43e637f8341026d227e0338214854b102c72881ed054a0a8c868488f8422084c00a90f88ff739242058e5105360a7c3fd80671c191fee724840b1ca207b414d82a1042a17f473645fb8f6a227a22dc8cf0ff50f362cf87b5111d01a61ce806908b617ec1e650ff8c8609d287ec6a90d3e1e0c738464b8c92192c2a650f79c92394414d829d064a398287ac17106610a0e1418e6aa1e7191c735440b85fe385417b8e5903da102c12390d31cce43f48798e6121ee07f40068215042217e418383251cd2395c2e28123060239bc25f87310dd243d417150f3881643f487950f78816091c2d081ed04260c1c17f8e150bca39bc205824721a6176c20290e505ee396473487310b7e43f48798e61064a43da87dc24703da43ea87ec24703da07a472490fba1f607f42d1827ca1f70034007821521f316ac13f50f79cae1ba487690f58dfe203446788b4a1e70bdc72c90f30612438a879c2ff0816091c8698e6706020bbc70a8e6f097e00e472b812321da2034878c7a30fa204e2205c40b21df0c0473750ed82460b7a875c80d21d3233c40e50e78736013c2f383baa1cb12f425f8e670736013c2f383bc8817102c71f47d78a2a13423d8c7b10fad102e20590e385de395a870c8cf1005102e0f382ff1c2a0bdc72c81230dd20c2c171880d0f4620cc45a840b21a6399c1cb85cf007212fc37f83a90e5e1cc41e78e691ce21b7431d440b85ee396418581e70dd20bfc70a812305c6203c3d387fd101a1e8c448821b04ba39a42e187310be2102c30a805b1c4a1aa4706810505b1437e3fe90dd91a2203a86dc1eb045a0c2c2058447800e0b8a220c4470a76110286cc41508851f2e43b87caa1af144c86ac565099d20de45f8836a1a707b402785e703f91fce45f87f28caf173401b81f88183195c060828091171ea4445859ea1a3383473680bb0d4919f62ae85110b2119e633c85a30cf9433e0f4805b055a0812866c8e10fcd03de2a4843e81eb03d400a80f6952f0d1419d8347152d399619f83491591393602b85f10409391e5e1860f18a1384660e8c1b0df2304a092c1f3216a009409281b69c170674060854c850719341414e099c16382470882b11c99382615d82b31c11382e7238e0b056a3992865c7130e7643261c990c7918a231c4144bb38ae2162c2c487870a8e1172595cbb316562e4c3068b90a18b2324861c8b110890a6e71f8e5105363922860c5710a3212842c850bf81d20fd25d9cbb31666182c5984bb38c1e18445d9463d8db618ee31e85a10c7542f6114821d1c6d42ee2b884870822117a1fac19903890fa61fa83e909f142e60d08024881717c41034405881613a420246518ca2193c2a650b78a42063285ac19b033a0092859c521031d42c643d861d91ae219230dc61d0b32186a857c8d710f542b62078424a157105c232485b83da07bc13847798aea13e43bc854c8f6f1edc42d44db89c2136c3b950a98ae212341e18462a14f15c424a855f0b1d1a9632982828d471a942d586a2a14b1f9c47087daa1471dcc0c8c7ed110623a20c3c19109da061a42fc0bf0501120e1ec83a7090620d4468885ea14317ac322868ea13f175c319509d8a1e0d0439b509b86d2425284cc56909fa15442bf50978332071a84ac15f0379424e7368e6b0d5e3942848c5090af5423e05980b70a99) (q (ReplayFast.packedGroup 6 0x6f48c1c4e10e7546063068611189d45fe1e083e4a2fb1b04462917b918e22b28b6c7210ea1458e1b88713068a15bc0ad850f22da458a3d7c00b10ee1eba3f7c56f0fdd1a960f886a4a2f3056c0bf50958ade0ddc84a51778ade0dcc84a517589ea0622805c73b0d02402c464486b910621aa721c63b1f7538e673a8e390446390a429c8e110a5060e1678a1282f7060c26c817aa2e7449c4144803896a200a8b8c885202720bc1ca500b8d7e22be45888aea00f13b427b87509dc7401c77182b52025393e727900b04423f7a8b7c1630aee07540e2818f0316039409f9150a2db238441288c10fb60e4c39d82410301221e2b78886901f0d4440748d58e6e0cae19588d4a2d738fc41350a38ada428a8b4d1550e6d39662b68e58a2cf05040a8802482af055c8915165882215328a0c4b50aca4502737c5690aaa1d6c73751638fce237c0de85370ee50cae46b88c286530ca427b832aa26744cc39950a3a14606f28b0c14902ce457e28b818aa2bb12c437c84c4a2b71474898c16706a244c241dc1bd10760e4a8acc811072142ce04b90b2a2af42d40db51558c3a230a8a9c0d5023d454604680830049453e3898e0c984f15a42838555184d435e25a90d6a29b14840c5481791c2205a8a5c8c30e6d43ce8798186a29339b4460486f91c221bc27151478e4a1ca42de50d5896a43528a2c5371ccd450e25a91418292145c26748318ae2127c28c858e905f20c4417485991622162737c7731cde15fa89fc4a50b2944f6285913b8c161cea2bdc50508f615ea89cc5f90c6d44de8478024a26b124c231513389ba0f92898c147031544be3ad8e66a25b157c24c858ea20f209441688e111061f9c440910703791fbe730815b110a06f441887eea257157c24d85909033231c40c512990fa449e46387dea24b158488a512382860092443c8870379448646b88d50ed5447e412882d11c2220c3f38881037a14ac2bf511d87063e9288dc36b2235204640888dea237395c73551198ec21d7c2de50d189721d7c37747ed8fda43441c85117896a158c2675115896a133a889c0d50ace122c208843e8d6f15542b4882510f2234c1c885810d6e1daa888c5d50ce9443e0b780a6a21b12d4265510b91062202884c1df0b254296852817e814f074484b40a5814a00340534c218c4a3082883c4d90afd441638287090b7944061638392a1ff1d643b450fd8d221a542de50f78a46062a6e1c56d0afe21e447087e711be370a879c083011a42d2877c523176505162b68144a17f05b485f50e9834203940e24dc78a0612c46e350e5a1320e3c871c88121a3220c41650af8a3e18ac3aa50938eb642647338e6f90f239b647088de9cd715b438e836b0ee5399e2b6871d06ee1dca730c5090afd39663b98e5791be2384412838e9ca30dc42b781458aaa201c70688d509ae235c43d857e827b051409e80249c9330943b44e3f91ae2352432c8651c2b235c4204867918e219a706c56d0eb6201c3b98e0791aa235c4714dc7898a05fc6e2c86511ae1f726e1c1bd09c21dca617c1630315309e3b4857f184b42bc46a4c218e4215d430f85bd0ec21a443c34bb382ce062a45ec8830fd922d644088831195221e1c7883b8fce20464708824901f059c395832c901b0da419d8f8e900f1d6c3b4467d8ae219f2402c5130aca1332401c563075a1332300c3470a1e06022ffc6010bfe13e23e3c72b0f1100260f7860100111eee46587b591061f8a3d4c5d50c690fa62ec83e90c711e9e0f2828d21fd1e8e17485bc8f431b7416b47578c9a09f23a7c6d50baa17e412986348c8b0c1c398834c864f058c193837e8c7f17e4129889e8bdb13a42758bb284ef02bc15682768b371f5445287f48b331c8c223c51f0c621d4a205c39708420eaa1dfc1b5211d0a9643b883a853f116c3f841f983ca07e214ec4310a990a6e1e3802485070e5c25f83a8815b144c27c400980da085a002c0090b360a94205800505360c1c87b82831cad001600282a51c9200243228e6d0bfa190c735863f0b3602b41268e69049239641df82ef0602395c73782830e620c2473090fd185630b4362838884eb1ed445e4009801216742cc80ad000a093473482491cb20a9472481e90436102c72882ef05fe0c0472b8e151cde048c3988275053a0a6c7308307053e0b8c40687a3112222d4223861a84eb02b400282491cb2093473483011cde1cc41778e5705fe00242f58e6d0bda0efc6e282751cc230b41c48783184a30bc3bb8e2511be1eec43c874f0ea613ec2c5858318511d3e27584f70e4606346108339154d0e263a784eb0ead09d60568005049239641528e4903d20efc10d840b1ca20e241848275069643a4401400985de395c004829b060e0a0e1528e4903d20bfc1808e151cde048c37482830f4100261778e57015a00141268e69054a39240f483bf05fe0c0470a8e6f0dd2170c3d087a31006221c13b80090b3d1e860568005049239641268e690e62170c10d8891116a1864223c6ff079e439214dc005054a39242058e5103da0a6a14fc005054a39242058e51054239b42fe80ad049a39a435a90f321f90a6e150829f1cda38342fe80670431001617b82a508160a6c71f8e4903d202b410d8e59000a0bbc72b830b04061ff43d3880f054a39240f482ff1c2a048c17186e921dd080646887c6800b) (ReplayFast.packedGroup 6 0x1bc48cc51878682461a907c0d1004948361d191f4a417105421f520982ba0d040c052078e2639ba902c3c108a1480e02183b8a2671be43059132a403146c3cb859691af05c446b51ff8ee21ccc3b2867f0c0a196437251fd91d247ee45e81c0a3f3146c3cb858ea2470b4c06a811f010a023c89151f78eb61d928fac5510df24264858d0b10981448e208856701aa444c85a8443023606dc33880e722460ef28abc56701aa455a8f9c3a30986108c8f8c84f10d147a642f80ff019a034c8f451ef889e1ae43dbc7b711651f8e1ef87e3084547b608591eb8ac2455a8f4c3f523cf05a401251e58e26478e3ad8772a3c313b41fa51df87463eaa8eec6050ea50b9e1738128a3b7178c1dd51d9a2aa13028a5c41108b9371e28186f90ab213146e3861d09c2452a8ebc5610b210f4e38b850309621be42ac909d1182230c437861d07a613028eac1690251474e32886a08f5f1ebc2cf51d187aa21ba8e7c5d9077537166e2817ca1eb082487a51bba3761cca8d4c889235246d41d086f109a5473621d87d0a3971be484e51c9916a160a8ddc4dd07bd46d6305873ca3534654444860b07be137439d518b881e113a8c2c853089d44d6299876aa23f1a0c1ba8776a2131a0422751078bb20eda065c7cb019510e6015812d00f610e43df50ed867a46d285ec03f00861332732c1711c9b019427c4c218aba163a46bc16b00492346236865f0846113c42988488fbf1e443ef45358ad614d2241c3970905233e0e891ba8fc3148c3f048c7a30a462a462c569223d22c62b49106914f14848d448a58f2230820c1c2c9030522862b99134913715c4884488f83e2223a3abc1f10ead09de0f382768817172c2054899868a3992113c2272179220e0f590ec8caf08bc72641e583ca195a0dfc56f037d160e2b4858285c707ac17142e183d60b82172c1eb05c90b7e0f582de840b079c102420383ce080a13cc1e904f10e9e1cb83a687530e5c1d443ab872e0eaa228c56b08a1131625884c4898312c426045818ad216023b9c56d0ee506ee2b781ba838315bc0e047758ada1dd23b8c56d0ee111562b58454889f15ac22744538ad6114a0fbc1e503ed21c64418870908f220c423487391a221ca21cc8d1087120d646888348fa723443e9488d91a2226a427c8b1109d138e46384e29003231c4004889918e2312425c8d71095202646b88089047208c45348779046226241ec82310791f0e43b87c2903f229440f47d5914a1f5221dc8cf087521d646788a09043233c410459f911a167a439c8890b3d138e43984e290e321d427147b390e2138a005c7b300151eae3d5800aa2b717c4103c1e7040d15ee2b4857a837b15bc0de457d8ad215f2895c199039e43c60b181c68eef15b43bb509d8e2e427284dc56f213543be2b8912a91c3148447050bf83ba456a855c35921dd201625a88049c6b00e4878459986ae166244fc1ef113d217e2bb90be87eb15dc1fa46ef8ae642aa1dbc39b076d0ef61cd83bc897312e437744bb83e2217a094c4bb025107f60f681fc842f07bc10b421983de086213dc1f104f516562b885948b2715c42c945918ae216422c7c5710b1d08560f78214842707bc109421183de0842269c4b509a5133625a84cc89a312d42684419873e10621dcc39b07710eee1cd83ba88bf15cc22f45978ae2165a13ec1f104f909fe0f8827e88c315cc230445d8ae61172231c57308c511962b984648f1f15d43c747878aea1e1a3c5c5750f1500160028e3485d707cc17541cb8aee072a84bc577212d07162bb81c4838f15dc0e341c98aee07223c4c5750f111e362ba878ca25b146489650d18e4a434231fc1ef0c7d03060f880c0a14f146485351c783b6034c06691c5804a04f40b08188a27f15842b881df227d470e021843ea383147c3158752a37f04ac0db51058ec21d7c34a8c21220a0e220e6c5770399029e2bb80a6899f14542b284b502aa133a8dec12b237146ee2bb90bf019a03ec012816907e946e62b380d5036d14d60dd853508a146de33c865f1f81133e38584cea36b0574848c5090ad206048949090a367104422151b1a2921cda887c57506fa443a8d7c03d013946b62b280d302a606da1f1c61107c5468e0668024a2f715cc1e184f8a1d315dc874512d8ae2157c24a8590908745ec4214e6191ba214644188509c2b21ac46e48818ae244b2422c3e10fc7385442547e18e420d7c3efc7510eaa1c1461044cb8ad23984440887d1106231c46587df23050f8e25a80750a1e0d248d184e109ba06043f087e31162220c42288cb07c61cf41d086f1099546ae07280e90049460e287834900ea18448c1457f8ad215fa8d4c4a3012e062427a8408a34f0cfc38b8736a34b0cac3b451a3896a143c1a4861123421cec26f88c9119622c444188450fc60f8c0bd83a1025613328d0c50f069201d4308919f83021eec39d519d91861cca8b0c35122c1466e2b7815b037946660959114a32f20941c85195918e210a8c9d12902f546468b98180a31f1f7c463918d90520e3a8c1d183030123860b181d5012e062246fc8e10ada237c3b94dc39b86136426b90a2a31715d434c87870f161cac1bf5189867e461e38b873a8f8f15dc1be87c6a30b15dc34c80ed0f0e13cc89a483f90a620fa261c4b1098520ee2b7883a8fcf15bc1c988251052238446387e7118a))) (q (q (ReplayFast.packedGroup 6 0x4c6e37482e4a63317e418e8212a62f176c131804103f94c5612b93148cef16ac33b47cb8f9607e298ac5f900c6085a989c2ef0659467e0ad919ea6231a04654530f8bfa084a635c06704210dde1b8837718d54c3622590a0a617018c10a530980c60842983c06325ef17e410a407b80aa01ea14fc29f25ed4c162e886e90df94c0e1b8836b16ad0b863f887e505c11f2e3fb87cb018d4c061bb8b66a5ff0e1419652fd80ae081a97bc05b05724bda97dc06300494be61b88beea5ef17cc102529589fa4a5297ac41d18054bce5fc8bf508d62fca978c6171feb21dc3ff4e638bfa227a719c51d0b250c4e1898239046e398a189cff5048638ca188c31309c20c42977cc37067e318a976c3f321cd4bae03d883d0f894ba628e81e121dd366e34587749b130f0423784509b0736246c2846f1b3511e623c847308f6360a6c4c46b08ea3622973c69707921172972c3f90bb2010c1de52e383ba4892970c50508de15f296fc5050b051ce638b86110e714b76285860b24c9471647388e910b2442c22784d50af9053628b808d029a06228d5c1490aca145c26691150bc646b40db91b9019a0eec04b91c5031118a63148752a303010c2ec83f90775451e0ff8375203138f60a484cc9c6322bc43f4e2f9c6208d411482411c5d38c6718823b044638f2718d1ab1c61391e5df91811c8e318a801c03f014539fe4a78951228d00ee01b803b006639fa7f2c47b08ea268a7edcfdb20060a247f246538182194c25d854ca3930a3478851ab845e3f128ccc55d0a22164a89dc5530af914c62a984790af909be0f781ed04dd138e3348fc0873300ac8cd81c10a62065c0ca805509c604e41cc91cca173222489390b88c0f141c23d91c922750c5e0f381eb062d12ce30384b28a5b14b422751498a1e05fa85cc50f213a46640bf48038eb61cdc8a4877082db144c4014045808a0124266416982d246ac0b481cb039205b485c52dba28e1e3296cc565212e05a40cc84ed02da07240db84cd0162012401252d7833a066c047c08f010a009296ac0b101e5167e284857e896711d42aa85090ad242440bf802b07aa0f6c437852d0966108c32e859f0f6204e2467c0d3119d4b4e27684f5080d4b461e580eb08bd4b3e1498fd28c5f026431751a381a6468a8eac19f23a94b3639b832b0ed905a60b49096a59701ec3e18896a593103c22951e782da479a884c477081e0f0488452c38abe4b0a57cc5010a162be293fd27f0e754b1e28c84a1081145a637c9168a55b157c95645978a3212842cb52c591121cea961c49b0b294b061d18faea2d345a426052bf81f2124407752bd8cd21daa317c62f09461012852c15b214a466a1fdc5290afd0fb61fd83ed09f14a9e953857ca57705740bf52b98746130a95bce15100d41f633483a320f9367e2ac855b1b3d46c63ad91b10ee54ad62878889224e1cec270817ea567003c13f52b1874642b2957c48f0b29226e2b0889aa45b140437c855924594ab624c8594a55714642c952a986d2057c1d8c8c5071d054e1d8815310094a9e46f8878a54b449c43e9098a5471be439b52a18a3e18ac20051058e421e24882878ca53f17e410c529d801e027a8f9c4ff23e5002e41e800aa5370d046e35299816a09fa94bc48908c146be03191aea3970e7c2a648b5a39622d484c52958aa215f2949c69908b94a463148388a3fb1be48fe528fa26605e48da528d8eaa1e243c687090bea4462945d1190f0d4a2640d8819117a42564729094a50f167c15283a6a0ab08cc82a52858c5a0e2234dc69d0d3616f2937d1150bc64a141dd90bd24de061a942c55d0a3a4454266867d25070fcc8f8c2fb030d42b62ab90ad23e21302940ce3f0f6549fe43888caa4fb057c897871d09c6239293dc5e3076d45b63c9916ca4f303440db5277a21615fa93ac35b030d49ce0b280a0a4e337c427c526f8aca0bec88a526d87861172935c08924d305940c452678ac6445c26686f1074246ea932c889232a46ea911c65f2446108a931c1db012e061a927c49d249d498627584f70311497e02483b8a4bb13dc0c5525b8a92110a92cc0490bc60ef292bc3c123154956291862d06c21d52929c56701aa444c2089251877a177c221524f81aa110a926c6112311492e3c887210ea9492644886148fbf1c843ef5247812a061a09ec16321d2217c09e52458e421e1a921c71d23c544ce8ca8889226549062f388b8a47f216443f523d82c6063a91dc46b231548e60a39238a38b05948e2523986be061a91bc06304d948d61d086f1221948ce1b290f4a4630df40e34431896a153426681b7009210c490c522f90b2239c3bb522da2d21312915c049077510ae425861d0856130c914c0c5237d489e05880d8a44b127c2b085190b2137166e284c4a44714cc3b244df82de1cac1be832c87cf143437884d307420f9c26f83e0a4431cac1be878ea10b12f41d192032109487e3418774a43b144c0aa88028e4f13cc3aa42e98e4e0ba425c521b8a6e1dca90cd08f01b145168668e6d212b451484a4c218a2230828ffc7130eb6138c43888e511b2232c8ff52178eb61c4c3b85215807e027a84fc5d7213e16b438742e790ca13020b5c16b05cd482e068920a90af1fac42b8534a3fb48243dd909c9ccf0ddc8fe8e6689bf137c3988180a42700f406c8015013d48463898772a333) (ReplayFast.packedGroup 6 0x44948ed928ca80f0fcc85e83ba878f0f1c056540581821532a01c60d1809473e1f891cea80314048ae46778baa19dc31953ff8cd231729fec4eb09da0cb29e9c4ed09d60cbc9c893d2a7f71bac3b153578eb64d5a9fcd3f51f2d16ce2d185b30e1d4fde2f29322a7eb3c449f9c1791c514f6e2f18049117119ce33993daa7e31d6c69f53ef8aca0bf49df53ed8e561e329abd35723c9139e273854c816b15d406080b50a9a1d8413f53eb8bba177c26946738b4a16cc33953e98a02142c6c653e7881e11ac34591c50eed4f96885913b88d644ea9f1c0b501b14f8669c837918f94f7e2498460a7bb15949dfd0d7277d4f6e2ee870ea12b1fac84a53d983020f747c953d79a0e18445f353d58c22155c1d191d8a7a7082401253d18aca134a91bc273246e027a9e7c19b02d547de37c866923ed4f36334937aa79704f447053c990be00929e3c1d114a9322e1bc8c8aa78b148489850b188ea0e8c858857ca78719a43b353c1868245e29dfd0e709a54ef6233860508094eee3f78772a773154c2cf53b7a2f244a6894859ea76b0b3c504538d8df24e32553c2c7059a2a9a4ffc60b0c1a27fa9d9c369198d4c0e9818b7896730b1c1668b38a7630e348b5876690231a0c1b78810a75f1a1496453ada2d60e42865c37111be136486553aba2fa1cea830d06120cd4ea616782cd177d4e8e8668e6d27454e9e1b888870a6e3962830cf770b1a4182839d0731f2d237e3898371072620ec412853711bd4e9632f8766a7470dc49d0d2110a6e466a839d07b0b1a41ca9cfd0cd1cda06fc29b92109383158428889c0a33f143c8cf539d83e247ac05a8024a703051c9c0539b873a12dc27c51d98a024762822ce3d0a2e476c9bf4fdb89ca13c40c44eb79fb63adc149828520893ade832828d206139f675b84bf1cf94e662d185ab0c714e5e0b08128a72b1394278818aa4bb13ac92e53938a7a152c0db539183e607bc197517589d245d2119c09704664d329c7c05f007a02828c2c1471c7a159428b937f0bc60eec85e91f0a0172f5c1648c3489ab066c0f982eb0b7242d2173c68105ce1afc26a918511510b9e389900a8103142c2ad83a30df20b9c1ef407f829e4e22000c07f0002020239ac73509ae1cf29c6c5570a024e329bac71706761be49ba538d8c160e8c8ecd1d90e79053671e937f029a476a9c5c167012a0d540c7538986b6491a9c3c0d9036d4e161b48a24a70705940458188a3db14742b08591011a020c8f65381813649d29bfc14921a94df60a3835b0315383638983711c194dee2ad85070afa21ec71f86f90ed94de6166838ca6db11b4207865f0c164db29bbc65f0c1611dc20783c123dd4dd628092cca6e714642468590a6e3156c1d19168a6df1bc49b2536d8a16156c37c83a324ca213421153658ac24d929b5c1cb039213b429f8590a6d33854260536789d21642862d115251a1bc41d0873d218a0f7a9b2c51102aa44529b1c681260311b435e52b98922164427484ed08be15240e251e98aae4ae273fc72b1cfd46ae0ed91aa8e730cfc39c48038e26200a087c10f23d104f60e8813ca41b14149064e6782be399a3f0c7910fc146d628291b4850307c41404d8386d64c021bbc37906ed11e623c8d82a23f1c7488f51f589fa47d28c3c50f230d493e2b3924ea413143c904493d8aea24f299bc561266d13262f184c8a6c31d6c73551af84a246ba57cc50f15f14d7e05d827aa417159c905523182de48c2205c03508154cce2b0935ea51b14449464dc383ba4cca42fc1d110bd23563ad83711b851e2e3f681be8e5315ec23d887f115e1b02392c7290e4a446487e878a815b12d4056444f88de0f0422748078e262354403535f83be4302617c1cf185d2346207855b11a14d760ea8163031e43a48a8535b873615944e0c155099926a62078d88927b12dc1ce85230e4213e2499c933127a26a433189c0846716bc2d38639046618d29a3c0950c6d268e2da85a7268e19d449cc39b073e159c06a849d087d1db62ad876c926724cc32f8669127124ce4d1866112654d1e2b39346a6b3051c855535791c64d5671f87649c7b159471e535391c638fc4034e398a221574886469f873e16d41ce85af09221a7a21ec39b073e157c24d843c9c5f38bc71c822f04763f329a8c39b1c794d3e3b1854ca68f0e6c1cf80d508891a7e34f845ca04b125c21f4e538d3e1192720c25b03f938be73a902504424002119c4a3268d089e7178e53044e3f2c1198e40a69b0e6c1ce8521080d4d2e3b9934989c206f271ec5171c794d1e1cd839d012e1484201534589260e7c1ce92929ca738bc7298fe10442403a950c39b073a4a829a1c25d26494d0629184b7073a1c8c0b384f8a67f05bc198533d868e4522421c47122fe210c360533b81ce105c22f53398f22491299bc49103be1652946c55d0999132626483bc8beb17d432785bca2db146c3c98721251a45b23b3c7670a521db299ac6610d794cce2b08e328fdf14a429b87eea6632ff45fb86f917fd4cbe62b868b18cd4ca613d827d001e4ca232bc3bd087d079e0f3865697871ba45e1532d82120b528d7c109235d20461c988110eed4cae0f8827f0b6a0092994c5a303f9375e6eb8dd2a64f02d413d4dd79bb60a146eb53258bb64c8e02381fca64345c484c531f989a0dc459d4387863a0e1a98ec5f90425)) (q (ReplayFast.packedGroup 6 0x5c404080c7084e080456a8adb26da2b62213caf90ab6276c4ea83a30df2182c23b926510990806063808102e2124456a81df15b611dc305841b0746441a063c08102e2031c4e8411587821f8a063c0c703be197c2ad8ad515b24dbc285860b022a1d9a063c1df28a10206040817115bd02062ad817120c2109c57c91f713b627544ec83a30df2103c1e08469215a1304040886310d2184442990c3109e11441f0842301ba037c0148669018e080403b51f783be129420d8adb15aa2b641d186f908d23e9c93d8fb4884f05c4213944713a1418677a85610bda109c83050b9a6d21d9a830c5610bda05c48308669155541862ad8adb15ca0f8c37c9356884f05c4397945313a104561e0840f08ee234c46e88db10a6214442388af08a2109c8bf86c101b6031403882bd02293bd60b88ad294eb47941bc8aba94e3182c8c34a5d94e228b453a8a5d0e2e4dc21e9c3d323f9371632f8663142d2826288912485370e7414d4a039c7e1d9a456ca030df22822436c36d05820e4a420c6590ecd1fae0388dc4808b144402294088cbb0b6483044018bbe1754200420184021efa20bc889232a1cf491a83de82e3143c20b834702e21974524841b2666077ca238d0d1a7a182c23b87eb1a5e155c1d191070922349420783c107be210442591f718951fae9998d0d03be158428881550cfa431424883c11a4919760b88417068e056c6a286098e264e9a0b8c41702e21fac304886d0cba18241a3850f26663bd437c8d051a3a34ac23b860b081e197c456868518f542a67d88f93069e18ea77ac1df26660d1c20d8ef50cbe42a4681846d0cf23efc17d9072a153197c3058735118638fc3b64ef58ab6143c6958d091a420e8c234840f098221a4623884f0cd2108a32ec6090cba4ccc436c3470ab6056c5208a450df2197c50d836d058e0e4c41d88270a6e4d5232ec609068e197443649698c161b02436ca410cef28ec9c68a448cbb182420d872f03be124432e865f10da11dc3058fb30cee3ec2436c34702b631d41b69439187919761a3815b18fe0db4a1c8c468c131584a2394590bda0d1c2ad815b0a1e290447a88f1147628fc37c8dc7074611a49b883c1081e04b409784c123b21c54388886910ce182442788570846037406f865d0f5d1fae0b8869b068e34c43f58d3f271a25a23f5c86d1a1e1fac252945c92d3343c436d33328b91eee39e87bb0c011fae37c83470ab6056c28783a326e213048ec871710da184466387b917de0d3c9ec81df28b91a6e9d0869b0df225a234dc3470a1e1c4c1b8941287c70dc41b68c8482e3517c4e083a107364d94383870d0ab615841f1933328b2291432f8171147e103c23684231092214c1048a1a82e34ccc47981530a2212d41a3815b0ac205c434d8a25270a42a485c80db0fd607021f1d45f13820e849b286f1068e156c20d83e31dea28ec9118a449deb4d9420d81df05f619e47cb8ef18cbe19a462343e393824d948ed800f001a14441a385610372511c3ca85ed147628fc07883e313f606e450d836d01c23bc477a834f06fd517e397945328bb292c47893a0a8b70db463f4417882e33f296ec0db0cfe42a2957cd750aae106c99981df288e354c6bd83a308ee182c88384911ada103c1e083df1082212c61d91f78cc6108a883cfa7220e3ec220bc417147117b63ca8699091e4abc2f6858e882f105c2ad933323ee511c67a8cef19f21be41d1922388ee4b74426c84d11b2488a8fbd333082e30ec2ad850f19ea33fc67786f923ee0e8c9b44417882e1cbc51c81550a2227049b2856108364ccc0ef945323b6511c61d90bd0cf219a49fa44178e5e105c51c517b8e561e1a20bc1df28a6511c20d9365187619e433482fb1f2d05c639585610ae245ec1e1848d02e2235c2c790b5082e15343bd845ca8b31e54418545787421bc471c545586f231caa29c1df28995146248867ca89f1d9c46c88890e7a33e43058ceea89b466433e944b894a1e62a24c75b19fd511e3ca913e8f57082c197405d80ba06540cb87ab0faa04c2a22c71706761cdaa21c60b275518ce2ea8632a75f4ebc56e4819868e22248938819230e427499e8601062a0c64374812305ca437c0f3544182aa50caa1fc2c9072950f637c8768a873156ca1c543b97960b045df54398cd250de1c788872243209c29b9120a75f4ebc67b543182560554a188d36a75f50bc1a3815b1a6e156c1c78887275e3112075c0eb004950d63348c3aa8671c3486a54319b8e34a23edc3690fb6449c86688171052070418c82a307254ebe41385370cd24482636c36d06d231b29d0c34702b6143c2b7871306e21d6c3b992c511ca23a446087db117a1cdc300817f0df20e62962d0cd1cda4e8235fc60b08ee1afa1e5c2a50751082623680e1275d03ae46b8209010a03ac1e5806ea3df1bc486b48ad8d7247bc45684dd258950be67b942d86da31f2a15c07503010f1e46b83c6a7ff4ffc6da542984320f242fe8464a84f169c2d78634a84b16e42da839f269d508e2d485b10c6550862d385af0c65394e2d7839d0b6a0e7c729541f8b5216c431a541d8b5216c40f781ed0c6609b2a0cc0b12831506e12d93f6a833017c07754179cda1ddaa0ac04f2481504e39b88c1219a39b490d919aa8230ff431d540f8b4616943b1540d82aa435aa05c211042601ac2ff54098a22) (ReplayFast.packedGroup 6 0x1c4c0ad93a30fde21e45fd90a29ccf141c5f04dab8abe36aa719c5592801384621a81b69c030eb471e4dab9c6621942c848c98cfa4664432c4990f310f9638b833b24fd063e37c85590782142c4648735066a062c0c7812b00e2500443283e49193156428588c311921874861940122fe04ac03881889b1f035437c85590e6a476446183a10c3a10fca00854923790a6e8d58517029238f40ce819b076a00948a89268810f0eb4289829b010e100a6c2cbe727ae0b14674d0c90e690f1e1d6816d24160f1a606d3331479300e6018d850c223032601c60d0c16300a667c55f090e4d9c8a54c13890e16421e3c153078e055a40dc71702be0c5440d910b117a304a664c369288a431c1c74c59a88a230446590cd2216304e84d8bfb8a5615fa227c67f0d32113c63c4bf18e5e1e7c69987890eb2309a5f0c5550afd2f7680988cc8f73157c89687b90cfa119c24d84870a22274451d8a3f0a1e45e430583c1025643123eec79525591ee63ee91270f7238fc41488cd0ece0e5435a873497ab0b3499a4ad186da320a532c5790899298e2ad876b0a66108a46dc8af11b5105e305850b1112105c26e913c94bb0b3c1ca4a3788ee47da4fcc75b1cb125661b68ab892af0cec1a38ad085cf141c19d92a88103020419582e70a3a05240ee841b1c7a158493749538bc6501c8f842e785ce33d4226c081065614742b081dd0b22106c0a3844d1c7a44949419184889b020419581dd0ac242fc0a382e70a3a16442338dc30e5e254c2508491094a4e2431e89570ade32f438b815f12b211349d48d051a5e142c32f93aa92b3106c33c8d8f182636ac9ff850b0c220f04700927e92af0d1419d8bd492a70b9c52048038e2e4eaa33bc50b28851136305940285cf0204195851d0ac207742c88dc30e5e19dc1738799094a28e2173c67701020cac28e856103ba16446e1872f2896254c33b832b010242fc0dc81dd0ac20e0c28e85911b861cbc17387990aae1b6c19d83711f421cc47068cc485cf254c17386770656020485f81dd0ac214742c88dc30e5e1e6428084bd096215bc24789571492297437c927d0eb6200c2268e6692af1c4c2808a2926e229224a9c2e70cee0cac04090bf037207741c18147097a106c9d9895712a60cd41a2833b030e33645ee809107460ee47ce495783ba158428e85911b861cbca2549538cee0cac04090bf05ce140451b871712a62a0a173c081065607742b090bf0a3a164423390c1244a4e049b9895705ce0d1419d89f885cf291451f89fb081e0b3c30682e692af19dc195808103ba15848608a4a92ab0e8c8564953a6e2299233bc4bd01020cac28e856103ba16446e1841b0e5e1e5433b8147217e254c19a818712aa12849c4808d187619e431e83b912ae198c4ac83a30c16420a4acccc9067e2fc24abcccf067e2fea4aac6771471254e040832b03ba158485f81470cee370c3ca8501097a14742c88467147212849c48c3b12a6255437c92ae92ab198c28091f7289e354a4a9c9551a9e4f545fd4677865602040ee917d0cee1be40a38953066a0d1419d818717b6025451a495381020cac0ee85610a3a16446e1879522fa19dc0a386f90a0212c4233856f12a625544ab849127124ea4662871702be343430593ab24fe198c1e08c5892af020419581dd0a3a15842c88dc30f2a45f433b814712a6255437c850114c64e1451a860b0e2e1cec466882f26f2285a4aac6f90a0212f4258872f0ade33a453d8d930e2e057c24893891b5a38441e0861124fd254e040832b03ba158433b86f92182292233bd17d0656020428e856103ba1644233867723ee051c4ab83350676061c4ac895312aa47b45144959a18228924abc081065607742b081470a3a1644233867723ee45f42ab850112ae256432f906117c24e249ba8a2892b3255c040832b03ba158428e859108ce19dc8fb8d0c92af020419581dd0ac219dc8be850121824e0451293850e2e1cdc46188cd1c7e20bc9d293b5071919de8be832b0102370c3ca81dd028e19dc19a833b030e28c44ac895723d919de040832b03ba15840a38dc30f2a14742c891fd244619dc9c48d0927aa2fa2911c1dd0ac2430452251fd94f612849c491fca0c30b3c3069060a3fb364c9ea8c1ca3ef155c1d1860b040145f619590bf010142de5f0860d1a1142b62808557098141868be873c815b051c0568e3ca017159428b9045217a0632056c57502ce1cac1a880ad07d642da100c50b040136ce37c93d486570cac5214c358a42076c0a48153270638f41cd90ac98230dfc3c4432b810233dc1958c11066a051c9314c118102051c040906103b634a49c48d370df2155c28080810a42076c04b818902ce45d46368c110e2e45a439b83a11186100c71f84a3274a34ca608d00b186a19a49d8432b99ee02040ed91f706560cd41a28be7028e491a195c081028e0cac69486f91a6d0cae0408c110655363638b92cc982302040ed93891a0e155c1d193d723b10cae9f481db1b6636349c48c5b182219a4308876706561cf28fbc41b230946ee0b3809b06aa42da883c355248d42b685a91aaa0c3145c9bf814705f6498a4edc55b257921360ed8a428fc7059c1a8818c810302049d744278e2639b49cf92dd0eed080626088690c3a430c46191ba810302040b88ae2810302040b8933313a1031e1b891e48103)))) (q (q (ReplayFast.packedGroup 6 0x1d9c29988c30cc223241c88365089e2fc2464c2c1178a4e2450d444f86ca0db43c7844f18e9230e5df9389141d203e8b08be527122902339c50717c22214417835122c20e3c1b2836d101e0bcc7cc86f918f5158e3398201110e2b741008c6d068e056c2268d132862158a443c85710e30b9c56348578a0e2f841a38819910a20bc3ddc2e7071e1c361b68c688c67127431946cb82b61c5c1b488188ce719cc100872f0f760d1c287870d17c2221441786cb0f363e6c1a78bef287e3132365c50f02b60d1c5f0887d224e06040389179025622144178879219a1b2c438886d072a215c24e8a1a90af25044a182c9178a18cc50d46cb8e56143c1a38be1110a20bc43d8e3f10ae1b2a438cc2306da07041c98a0f01b6038415e811d09263102365c38f06ca0db43c7878918ee1a6436286cb18f211ac7d986691845215e3ac838f06da31dc4ed8c228e1b0d1c0ad8201089a344ca18942f0ac7290c42b91b88973158c25c90fd0e1a0ecc26944b98e0e12e23ddc20115ba141c5f08ab9110a20bc1b6839105822aaa339c2010e5e1e7c33988710f760d1c7cd88870df20bec7e1488784021cbc3cf88c3068e143c0ad856f110e2f8443c887d219a205c89391490c0204ac2b388c90e2e0da418b8398919332f40b6878b1971221e397879f037231b444348c3837233041b4888786fe3e923ddc7bb00ba2b1a438c72f04021e7c43886f91f86221c1a382fb1f35221e43886f90a02080456f8add17c221ec71f87670cc22aaa438c6730e5e08043cf8871068e056c2878f9b069e221c2b388c317c221f44429127105e452409588c914ba2f92464c72f02da1e2c31d90b71f75230e3978d2917ce0554306816d1c85221e6958d3317d205540b6855509963422438c67304021eee56f8add15b605540b68ad50c162aac2aa8661059a1ca23dac4110916110a3c5c47b23511a7609592b48ce71cbc100879f0d3a12f437c8fc30ce63f047788d150cc230fa34ec2010d3a1e2c68a8ad7068e143c65d8d111a26055438b8c590c0e1bc486b8d008f171cbc100879f236e15bc695808102aa141c5f08f1710f221f4866912715be0d1c0ad8181198225d438b836907311a7639782010f3e1a7468a8ad7068e143c7cd8d13069e15545f08be310fa132c30688891a021cd4378940d1a211a7639782010f3e1a748db8d2a8d3b1cbc100879f236e156c04081550a0e2f8443e8889224e2b7c1a3815b0c023e6c1a793ef17d23cfc265823b1a1247bc39a42018af208040ba851d0f16031c471861d0d3a1d943da85592802017409583d30f751ed628e91d70af2127c04091851a211e2e10081750af21a743c5805d217e1eec3ee8cc68f171a74100851d23ae12643da469d840205d42bc869d00ba42fc3dd92e914491a76100878b14821ed4100851d0abe164485f878b029e4d4494683b5086a10cc34e833b06d2057c0db88578326221a34ec51d129e47ac935869c8f6b080428e91d70af21ed4100851d0aba053c946895322291eee2268cba8f1714748eb92e90af212843c587b5889a34423c5d2e923091d962af84990b21017637c85590a0212c42b7871706760da40af944522d248b446083970072433440b886f2136070418b805c8e7b1f44098469d85b6283451893a90cc23dda0c1c1832752281234dc6690cbe30da32dc3a10c0a47621e9c3511765080639782010ede0f4c34d93a1289a23c21e9c20107a6156437c8e0c87a708043b7872f07a6232456d43d384021dbc2bc872f07a6513420bc08113ad0f4e2268b008403105c896820109324ab433e879515f22b941a3815b1a6226144c38d0f0df2371c1e9812b17de5174319c0d505a646e496b811e87a70d1c03a86110f75080620b872f04021e6496183a5a8ba2792100d12d0f162be41e98633148a290437c855902b644b410087b5147508061a38dc7025a04bc37c85590962056c2b78467090e1a7430582010e7a23c447a8a3f074a230c4658889078238fc43888570e2a1c4406f80dd0f5e1d7432d87648d3b44b451d463393a20f4e896878b15f215bc24d89df068e056c319869d0ab21be41e987b5199232e21e9ccc107a6342234ec3471a5632f468280d50e2e0da4305913d233e2334038882f023e0af41c94633868e056c24d855f225a1cbc31985590df2371c0958a650f6a03546c791b9216e152434e4a658df21cbc68480d51b1e46e4308854917d21a7621f8443069e177c7cc85b30ce918ce961849b0abe44b43978d2b1a0a035430590a908e234742088ccf0d3a110c3c1863318f5277e2af878b225a126c56f92c30e5e2b6c37c80d515aa182c3dc847115b21044667869d08861e0c55c86338c660db47d047b5868e1cbc30591d90e7a232c3da860107b21ee24ecd17307291ee67da909f1f611e2e33e878b068e27049b2843508661bc417d83010f72311c7458f97052e3cba3c5c67d090e126c2af89c102aa10d40db819313be27643c589cc882f105c5328d1a882f299420b94471479105e5328417068e2b5a20bca651a2a105c68886f9215a303468050ad8c161cd4466882f187e0b341ca44179a2a303433e846726ca1bc428885611a02105c46c8c3f0cc21d9a851c42328ae1d92830c7ed037917b62f68699091e14ec29e845d09e61e1a809c46924ad1e2e1b680e1058e1e2a5fdc50706e2) (q (ReplayFast.packedGroup 6 0x119c290809724c645d42018409066a196a213c95d084d0f9e2b38549238642d2107c5b70ce903de2b38549216a0ed421f40998996083c04c805d19ee15542cf887d10f618741f3850f0692017467a8e33025605e407b863319de11ec89943e780ba33dc2aa859f10f638fc02e815518760d241f387670cc218ca1f3c5550b3e21f4893919500ba05541f344b38dba1e7a1f3c6f121ae15941a4872f0c6633bc354847b07ce1e7c0bc8f168133083c19593b910f638fc425805d096633d49dc887b0c3a0d2402e872f23ea48347198bdf074233bc0bc862f01321e7c71644b382aa30ec33485650ab61d9c3b586f10a66134c86b83a119de11d4211420f8996083c259805d19ee143c0ad805d0aaa167c37b887b10fa04ac71f8889224e060429290d50de633d437c91f50e6a0f6c67745258de21cd461d86f106020bec3b38f2f0cc208ec31944b38a1e0cac0ad93b910fa449c0c080711112083c02e8525096633bc9068cf48a4b143c19593b90dee04ac43d8e3f21aa1bc49e18c3a841f083c265c05d15a5083e397820f0a4a13ec02e84cb0de604ac67b86f78aaa4eda379ccf701ef33d467891f50ace03548dc8497074203da265c15b0e5e083c29284fb00ba0cac9dc887d1112449c0c08071096730ec67a86f923ea4f3439a83a12779083e02e8ad309f6144c0aa820f0966017467b85650aaa167c43e8cef0f16132c319c95d12c233c45ef863319f112ce02e832b15a612f40ad93b910f221ec43e884b1c7e22248938c3b19de19a465b895f12b61db438b91870de61bdc259420f8a2601741078ad300ba33bc02e872f0f3633dc2aa84cb1f360d3c5ef420f82aa144c27d805d140a1e1c5738ae901aa46e44d193931876241c5778abb041e155457886610c16283616187288f0f144c02e8cef19e2055402e80d50e5e4e4c8dc89a309da13ac67b8a0d069e3e6c9c8879f041f152406a856509d613a424e924f087e19c433783b5098e0ba42de90b521fa083c3c386d10c0528362aa84cb17bd281602e832b15a6156c2b28155277221f461d8cef0cd2132c3c5847517be33e41a78f9b1f2e1b5c7c949df893619f406a93330ac223ec8dc94470a92067421f84430bbe19d41de8647001a010c66780f9022d275e28092a291f74ccc2b0944d01aa126c96191b90f321524927843f0ce21b641de8043023d21b637c8a36901f142c9b8480da41e47aa3edc67f0d75113e285924c889b159c0a3835b030e052c04490b5036e4e5c9074427986a4612100c6f9288905c6387830480bb08042bc844f084e1f6c3b7805d0e5e06e41c1817106b6203c406844c82e3113c02e895702e20802227c44f217e0802407c51d1b55158e01681f6889f01742b187db0ede109c1a78371089e3e3a213c05d101e254c02e8bed10da203c3ed83710e26017447d839311be432c412815f0c2239b466b8777084e33843458c7091f721b402e87db06e2203c47d444d889a337247dc7130ede1cbc6628a4902be42549448319289a222411488fb1a5d26f61fd921090db203c3ed876f03720dc4397879b2239203e02e89bd101e1f6c3b7805d0e5e237c0ad8ae306a23e6c85f879a901f203c85f87db00ba21b48b18bec901f017440789bd868a2fb2407c7db0e5e1dbc3cd805d1f360d444078c1717f62a8a407d163101d26ee16082c9179d254e1a2833b17b523ee280873a91eb494421f48cb8582288a463c547118d21b64078aa28fb701743ed833b10da33120a5c0910296061a464c6631eed21b63ed83470402017485f8ae29037126c33e47e7a75230741648c648fb708043f381710af201740408d1925d22922365c0db038105c602e81b9198a2b8c38b836902be05c468c912d1a1a46845f686cb0fb60dfc5248601101a126c06a80711f3e047c1ee82671f411b2e1b486cb23191f9e100805d1a8a017485f881b15c6143c0b88d19225a34346418a49288e34f4163860b07261f9c4148193237a4ad2100c05d1a6e080402e82e719890806436820091870e147d2448b89164cea436c05d10da0d145f6814727122922436c05d22c234bc84c8673910a20bc339481b80ba2b42407c2c5158919ce641886d1895080602e82010ac70d1c57143b19c1609ea100c50700ba2b8c0ad8ad107610176397820100ba1dbc3cd876f06e23e94227c1b9070901762b181470ce6113c2b1820100ba0cd41a2833b030e2f5c04a8a2e80bb05d44078d2900ba32fa407ccbf089a38f48a08d13075a1bc4683850b199119ce227856304021cbc1a8880f0f363e6c1a28c19137a26ec1a8814701024f3c0c38da301220224339480f8ac6051c2b1835102ce1cac9c8844f0402061c407834517ce4e24048808901024f3c47d8a670ce7009485a8672901f158c1e9852122c2113c1008d290df231f4a178d852712290a227c563089e203a40cc50717c22214417887d111221e440b90cd0e2e0cec1b4815f1036316484d83190e760e4c0e086f3032a016c2f8822905460b9486f8204901f051c407834506762f449c48a24901f141c40c8be0889f158c1a891610aaa141c100872f089e1e6c4c289871a623e6c0a39131279e1be41a281870a422fbc04880891a1e42d401290b11a3619ce2b39278889f19cc1a291310a42051c395850717c22214417887b1c7e21e442985550402203c37c90ff0ed2) (ReplayFast.packedGroup 6 0x487418b83af07872b8c5fd8d44875f06e42bc81e3093a03ac02c88791cda031c442882f10fa449c4448ae5068e460c83a838f069e4be218bc1bd05cf36645fd8afe837b21e473680c71a1d065e2228441082212b2075c32b00b2307428385790372078c0758197037a42642c189df131e26446a5846708e63594889841107864b4499d83af004906f6075819705ce33f423d887d1112141c0de8cf515a61be494742e7837215e40f180eb032e33f443d80d519ea33bc24b80f6837b155443d861d0a0e457467a41978a0e05540b6831710fa4654444815502da141c6778ad30c1611ec93384eb19fa056c23d860b10fe22bc43c8e6d219a1aa439785790aaa18cc3cf8bdb0d7219fc1738cff0f1a31cc1b282a9038103ae0dc857903c6016428380eb032e2f8484c8d74832f01640dc857903c603ac67c887b093a035467a8cfd01ef38fc37c91f50742210422040eb8a0e065c28380d50ace05540b68cef10fa449c8ca888910f2214c8668997183a33e4569849d02b6460c5ef82d301d61bc407b8cfc81d7257488b84d309d20e841da80eb19e60f0423783e10a6a01c406d811881ef0d3c0ad856712ba21ec71f8879219a12d460e83d119fe15d439580f7184e1d9c3ac87ef0cb215341b28441082a43d455140f7832603dc91981bc87a321e473682e78ede05c202cc95705ce0164195c1db14710c5e5f089df1aa501664ab83d100b204ac0aa8ad30a0e0d048bc88fb224e0dcc43e9099191101662b38cf918b22b4c2838059032f2f8467e40598e2e0d04303815f0a0e15bc43c887d219a205c4449127062e2be4904917912be33d4258886f00b210e40cb832a98b305b456983410bde33ba612c15b26791bde1a386f6946b056c952933c92af28940ed83d10a0e32dc6608c3112ae20b48858be11989255e166839510e30d1c5634857984a1daa3ddc7d510711cce1b28e7f0f1d18be2a884c087a30f4431781db10e22b4a244c4110912110a317c62f14b20b9c51a462f94720f5640c8a2487a315e40dc817503c60f4438b8cc507a21c5c42b8cb687a30f440ba850719fa255c9548cc487a3056c354841b0ade0f441ea8cf5103232f21eac50717c22214417887d224e222443d8e3f10f2155424e80d502aa05b41ea83470f750f560ad856f19de30ec317873b03020f741ea886f0a5e37246fe876b052e0bdc6fa457388224a5a1e8c50717c221f4444887b0c3a21e437c87330e6e0d241e844858ae645920d4c411090a06a22f7c5070c16277c23d887d0d3a46a21e8c5550a0e12c48ae91f510de00e42e285ef07a2185c1d38c37906a224a60ec141279d06a62b383ad02da06a421f4c19882212249494c1789264a4a1e4c3c9114130369628bee97e339a47fe822120412f6e305872882970d6c0a54bd789e2059489b4bcf8d0248bc8c54bb38aa64f9a580c147030d2be6306918895a3058409f81888e4b1c943c449979272265a553d42310b52a8e1da802494eb00b42e681f689170cec1a38acc81d7122c07544c9809a1322533d3b90101299695a8828946f0b341c84a31852e3dda517caa715bd28161b68c23059a31fa4efc47b0b0526f62f383bc91f742948bc852b2251133626691db22291fae1e092df10f2214c91d47dda4ee20b23dcc507104a20b4736910b13791e2e0f981ef06651c361b4870c8de70b141c946e786e24eca265c49d0dcd109e1b68c7480ff01fc02e8cfc831f051c9c440998102358203fc07f0132109c2654099a5d2026203fc42700ba15bc04c807f0de62ba46ac851d09621be428093331a8e1e2c6ae860b031e332c0af87170e66230443783c11aae12448eb418f9aba182c28e816723ae14742338491031e355a3c5c51d094a475a3c3c3c108d20f823b6c3850661128653a8af680ff0264213805d0de62ba433e84a11a8e12446ab83c10a1612946ae860b08ce1574288807f22c2053c5f98ccb067e4312379c0990af2020208ac60b081e045232dc5df0bba4432213c05d084e33f232bc47122fd14962ef8674884f026402e84270cae149404c805d03721be467c90ef0a22126c896872f19de182c3dc89df08e205449298cf28caf43bc2888cf48c67198461d45bb8a1e0d0438b927e8a4b16ec02e85250c5f0d0465b45258132109c3ee84a50cfa1aa429245bb884e026487784ed09d61f7489684a50cfa1aa4287815b00ba15bc292833506924e442dd896119ea33bc5ef84b10ab21be4169912323fe0f0467945bb8fba129433e850f0e5e35dc60080d511f6156437c82d302561fac08f4525813244b420d815b00ba16ec3898cf519de468429286328b771cbc6bb88fb0a4b04ac6e3442780ba05d404c8ef519e10cae8bb8c7282e331cc67f871306f24eea092c46b01c24b2204cc05d024a0cac04c872f1ab6264c4ca829b1ade140437c855901aa051c8dc81711876152432d862f0f3d10262d58674833703542b391b9030e05c42a4808d0b52195a0b8d0f323710496204809900ba03542b385550a0e1cbc0a391b91876268c2a4819d0336109c29286f90c5e1e7c32d8187011a020c8a881250b5207b42dd81708cb70bec17b8ec1200a0a5c145908d208e193632684ba8c5f03542b3849d249e10fc32c83a12171149667a842792ba0a6a204c09900ba109c67a8cf10df2051c61d85550a0e19a4858937b19de))) (q (q (ReplayFast.packedGroup 6 0x39ec01c8ea090df00c401a8f1884533f747f582291f8d21067958f2f047e3cda40cc19903911ebe3d7823504623e523d7cf7504723db23d5cf3d1dfe12fc799427d8caa09f2099d1cd02651c9e1c087268f470d9c88047898e561e3a2c1c0ed0b06076429d853f08be1ce627a81c48e67074c912472782c6075c0e546f783a6425a014c0290b821084379c3db074d1b9e1b5915926c11ae62529200833f0d7c8b7819f26b91ade28d87930b251a26390879124a919ce02c807e8c67018c128821483830dc40e0462782ce1c8c1ac93908c47189c3119118838339b486681c08c5f33fc3408cf88c0f0db464045ef8dce4c0a2c1c1d9257115be28587388a6b13f431745258a0e4fa226dc4ff23d112e607d938e895b14849c1442b8aae10aa218c565086112861e790848907155446a44738f22441221cc56d24f910be017848287f7149421f43e389d21c9a1f0d2e500860ef42f18752838306fc0e0853709b50f563a986db0da211021e8c62d0ea90f1e8668e6d0eea1ddc29b9348878739b435b43b586e2209441688c51cda442c1fd84da8767183c39443af8eb61daa1ccc37907310e4e19b83928233038408c43998eb6366c0de88e909b20c5e8858be0837b06f46cd42e78a120ce495441bd91d203848fd41a989ca1d4a0b8c515222d03ae03a90ec80e701cc097817c81bb0de46cd40c782b60702056c0dd0d121eba02cc171018e02b409580590a0e051c0aa80eb10fa449c6128ae282e3031c67e40eb8afe42642a98da0818f02b4063812b028e055418b40c7815a1554283812b17c221ec30e915d02aa33d2056c0ad01d6031c0ed805915c60d1c68c867314cd04661b681c0818f141c5f08885105e03ac05681db00b2031c443811915720db40de41198a0e2f84442882f068e0e3c2838be1110a20bc0ad834710fa449c3008071023221ec71f836d06ca1cac61189db27860e543ac86f10df20af450282c90f121e3c63d8bc50d8e4f74092c34f04e5046663b836d071d031e2838be110f239b40638885105e1cbc2bc81b90f360464572834707c60e14642906f032e0d3c60640eb99fa141c02c80eb015a076c0928ad30aaa21ec71f87ef035233c2092c059015a141c075887d10f2433443d8e3f03b605c4678836505ce1cac2aa88530e5e04943ac81a8824b15e43c4878f0f3e19fc34c8c73024a33ca173c39915a6449c283856f02b632dc4ad8717241222d41734399996e0dcc63942e787324f020b8c50701d621e47368171094106a6a1a876a815b01642bc81b903c628e40568a2306da141c53685530afe221441781a9142d02b651c850717c221e473680c714360db41ea850717c222144178197147a292c4fd80ad237629049068a3a832f0d1437940ad86a2059c056900a8233141c5f0881910f2331c73680c681ef4f0c67840eb97c215fc2a98d6081cf12dc8e5405985ce076c524872f00b2039c17381db0232051c07b85790f3e1cac07585670a0e2f8443d88851c7e20bc0d68a410df247d4613876707421d6432c8789032e0d948dd818307210b9e07b857900b2039c07581b903c60b9c0958155062e2b8c51a8d2e862f141c2aa8be110f621f430e912722ba309456d42e78a0e0b9c69e8ae3068e312c1668395105a442c84c89df075e34ba173c72f0af21e7c283855517c221ec442887f1c7e20bc45782e7071e0e441a38a2e85cf0354395856706ca0db43c4878d0eb2151c33f876b0cb2110c2338a0518fe4cd461140f781d6141c07b81db14922f84442882f14360db40d48a0e81ef039c07580590af206e40f1850701ee06f441688c52216056c5f08ae2837b0e3c1c8834715560b0455c41a985820e4207bc49d01aa0db40d4909910f603dc64141a98a0e06a4095815515b61bdc69741a986da0d9449c849d01aa1cac0d4924f0882151c209878f128231ec34a84b907661e8a0d4c5670e560d940de836d127215d418385070cb20b9c0d486f1062e23748858be10b0634bc692846f075f05b4686431798f619642ba84b509a610bc3ac8c830aaa1daa173c6710cde0db424e84110d324b9c3998941223106a649c849d0a0e06a45f085831a5e2604692846f078e34320d4c87b1c7e06a20dec5490a96493c3c786c50f1106a63b38c828233059c39583512722051c60e85750ace12d48a085171c7a3804a199351031a0ed473280a1216a009420a854d05e61eac88c40e781d6039c0ed8a4b0a0e1c4c1b88e6f1491039e07585790372078c07381a905ce2b940de887d11120b9c1a38119078634c469f86f9236906f62838be1213206f208cc2e701aa21e443d8119092e343a173c50717f61c4c1b88e6f037a2c6484c8317282e21e20d4c3af15ca0ebc07380eb0ace141c1a383d117c2160c6df84730bde36c40d482e687a303ac1a383af01ce159c43e9127184a04ac0b68d3f0bde343a1d7c0e701d6141c5fd871306e239bc58c83170eee23a4885858313be11cc17381a9161d0c5e3418ac4837b2c545fd8dba81cf141c0738be1078603aa073c0e710f221ec0dc857903c6127406a80eb023339b41e180c701ee34c2073c0eb07860c5c43c8e6d10fa06e42bc81e301d60164063921d037a11bc89388891272127406a8c1d15ca349c4c2815b0c02460c889841125a201c45f783b5004a0b4c0738118862f1cbc2bc879b01d6) (ReplayFast.packedGroup 6 0x15142ba88bf088a3ddc14b828d1d623a9432984bb1d6a16cc3558e7d1b6a1d3c6ce48bf8c9a22c2204c5a1081122c67aa828b1d0d1feea13941f0ba315840ee81650f7247aa2b1c5d10ac50c3e155830f18d11f360b1837e889b10dc33c43d387a607bca05818f26fa4e049358161043250a417585af089a12aa3dcc16117ad115e328845708311ec60ee8eca8f531b8416c463d8c7a391c7ba47a78f720e42349c69324d91e861a690eb1445170e01585c307b612fc1d48c370c311dc64298e6d231613743b8478d8ac2077c2c8474f8cd2197c62e474b82ce0cb23a0c55f18250c5e18b88dc8e071d6c90f46db8d16103c8e28d9a8d4b141c90346718fba0e4231cc33b06ce0e3a22ac4dd08a901b603682148c6b15840e985928c471e4c6e145f98a3a475a2fbc1630ba7051c2e7c35f21ed11fe02c805c87870f0c92143b5904a0ed44588e6d09ae486a0bfc15d068205fa20fc3392235100e38983471cb10fb61b883c7232d0fa633885bc863742f426642fd872e4a1a172c7210f190b7e2e7841e84ab188c3c741e58bb20ef2064c41d07b20e9a035c255019201ac17b81e505be0bf420185f904260b9423f863f0bf20c6c1908ddf1e5a3b341f683e9006e17347c18f81083a085400a80631c3e0f641d382a5106e1fdc4308a6d04f23d5c3528f8888070bb47a242fd85fa100a20fc4bf05061fec38143cb897e0a0c3fd86fe85fb107c23f82fd0bf20f2c6ef447f8bf20f2c6ee42fd8e961d242fc82fd0011107e2fc874f1f0e0f2e18d821285bf3c1c780831b2639079612a80c900d60bdc0f28eff1e020b7c78883cb0e9d0b7e31f8ec31b9a373c2fc85d30b9a0854031806d1c2613e4016874b07da0fa47868f0b07b210741d3883710c209e478986c905ad09e6356847e83cb0954064806b05ee107c2fc81e504f2084c17285f90bae18d436e86c90c7e0c1c18e85f70c721b5416f8ec91eb60aec7b242df824629b43f887e505bd1b567628f3105623ca231ccf6909e63cfa2fbc5f9042a005413d447f889611fa13cc1e505ca18fc2fc812303d609e46f58f3d1da637b42e983e9006e17347d6839707da3ed420e93071c5601541ec83a7106610ec05480af04f63d9a1f6c6df07da18ea13cc1e505ca18fc2fc81230b92084c10a9319060e0c8400a80631446204c3f282a50f621fc413c85f7006e09fc2d193990c6a0f3c36e82831be237bc1f48fae8bef374c6e88e1707d200ac3d5813884f31ba409185f714da3b1479882b104f117de3d08f688ba713b4190800889e729b43f890e10f4d09e67628f290c8609e2172c74b0e9217e41098215064201b46f7927083cb07942fc85bf0bb2175c2ea8fab1f7e13cc79c4279815e09e445f82e489e712fc01c8123042608541838063144638a440987e5054a1ec43f883a9146a01d444e41e58bf213cc0f286350dba3f020f2cde91bce17e40f244f38daa0b5a201cf4f0806175436a84090f51107e12a806b0f423d4a201c7491ea50f2e3a48f1685fb0c6c7c6406b819209547828f4300d64c7418d8f6b0bb617e42018639079e376c6ec830706420fa47b8803902460bf47bd8a230b9e12fc1e58812880717e46ed8dd903cb1d2c1a9800880d707943a48f7c8013002410b806b09f107967828f2b006e3d0c2fc8ddb1bb2032412a81e5042e0d8c0358175095a0fa431c863b0b7e175c2ea840305da3daa201cf051ee23dec25f8f7702463df44ad86db083a3dca0f2c5f91bb63764183832106360fa47b58f7103ca07e617d8f7a83cb174c0918037097e1ba45118813102a1f9415282750fe238d41d4870103f20f3c33486390baa3dda064c2550bee0324191821281971fdc25f83ca819309547808f430192032c70c802b0bee1d043d48f4f09e613ac31d8635079e16fc2ed85d90bae3c9c7a484031ea212fc1d482a50fee079414b8e830287044416d40c984aa17dc3a08f431e02050c7a4803901920b52065c6dd1ea503263a085f702863d243d48f4f020204240898ec71d063d2c055841f01921aa436480cb262e0a5c79340c98b9618ec31a83cf0bb60e9c793883d052e1f3406447a98daa1ea212ac26704aa3d0a0a1c3f902850a7e14f81f694db0a340f24a679cf2257c7444a3b802a003c050409d802a003c04e42778b9a07e43f890e10c8609da51ac123026d288e37482e2913b174401b81f68f130c2c44e43ad843e07da0b6c16f0f12055e2a581cc82a70ce495d41438bb218e2043c49702a605b41d6920b0286021c0ab4a1780be4b52212c84b0c3a1092502c1d107e9265e0cc81cc8b0712442c14991831649cc0c3414d8a2e30d40ed829b0299257e09184bf0dd204dc5e0870092b704dc3dd83aa92af048c09843c5878a101a49cc0210026036247dc01f0022036246ac46d179d210659a8b310cbe2cb23d7c7af10812316a1d82c5059230a244ec45b0fca4bf42ce82e2884b0e8c26d922908491e0e7bc87831ef9221e0ef91988537076c14d486f8b8217c41ee86b30c2d1fce2e281e7074e20d43fe47c98aee0664073419186e21d6c3ba8191233519b628783470e6d163e28d85610b1d17ee291875081970bdc2e58421006a17ec320866d019622722fdc5cb084200d443787c90f9a1fcc2fd81f90cda19047e6486fa03e3b9c01a842101560322151c05b0546081201dc03b10de)) (q (ReplayFast.packedGroup 6 0xee0a381dd0af230ec01d92e92712010c1658d5d170a02046bc404381a22ca201dc14703ba147401d835b27024df40a5941d11f2174200fc1470012370c3ca851d03ba188c2fc801f095a49ac0b28189021612e41fa8043016b0774073814913cd007e0ee8dc30bf21e5400481470c4607e497493332712042c0699045030e0cd400f87e7275202d413bcc5d18c62efc6298db3189d02d60048dc30f2a0b041648bcc803f370c3ca814703ba07e49c48623266618ec06992e9208a17e4248851d0ac2002400f8c3b01a6042c568932b028e3f6c0c481870cf24e2407f8575034e0bec17682f7016a434475b854726620f4c11341f98a3a07746e185f90ac21e54004801f028e188c05c835b27024df40a58c2f283a058401288f903d707ac02e88fc83d72ce448e414983ba4ea402e8c1a81cf0b3c53c805d13e103465fe808117e5007e066801f270202e60c18043987600ee4fe82cb14a9007e05880cd01a20674010801f003a003c0a385750956010c377877b030a2f5c01d8fda8087051c27a917500774df451d40099b861e5428e81dd0ac2188c2fc8009007642fc0a3835b27124e049be814b004e22fc9359395185e13d40b08043090e069c0c2938701621bba021ce3d06b650740a38575095610dc068932b004a169c2dc94210e1e0bac18281a70496039c3be877b029207ac02183ef12c1010e79080b9097e26d201dc0091b861e543118043007505268279031202a0c3c82f40438086026c0488089043615840ee8175217e051c1ad81b7283a152426a91eb0b4e16e42da839b28421c3c33a8305088a092c499901120ca3c94831904d20a6048c39880f186161e82021c09b012202240ee851d26b605248f5835b283900ee00481dd004d00c64f68081149d009e0a392748013370c3ca81dd0c4617e40188147030e0bec8a08009092a4ba431d8f7b1eea009c45689ff0c22297a013ca7901e2281a004c03103ba051c0c382b705f6450417b8561036e0674176851d0312058c0b28fdb24c22b4485f8dc30f2a188c0ba85790aea19e40fc93330c7600ec0138051076e16842d180090976089c13b8b2b00862faa0fcc03103ba051c0c382b705f6450417b8561036e067417693930a3a06240b181651fb6498456890bf1b861e5431181750af215d40fc83f10ff64b4c9a688b90b5242d21f8c031056e077428e81470312058c2b081b7033a05942fc85750af205d43118dc30f2a42fc56892611fb6061c17682f705f645040fc805107e23dd422b848d010228043068a68891b279c30689f088af0774018851d028e06240b18561056e06dc0ce81650bf215d42bc81750c46370c3ca90bf15a249847ed818705da0bdc17d914103f201441f8845683f319e431d803b00a20edc2d08009044e07e45f5403b8c764cac1dc803b04ee2cac021845797d6502c11342b783ba00c40a382b7217e14743e6818883f307e40218f74856f0774018851d028e3f6c85f85752816188c28e81dd1b8600c40a3818705f6450422b85751fb60a042fc8795089a0bdc61d8eb72662069c0c481650ac2089c7279427283e18ec8e3912d091a061496a8c730f620adc7714457806207740a3851d0312058c85f8f6f07df1c345ab8367169109de7918fe120c640b48258a6d0b36255a0fccb2b1082418a0c2c5750ef6423c22b854c8173416482e86ab20b502d627880e70f72423c2a680a98b6e1062018c1dd0bf202d40958031012602e48968dc30f2a19e405440f18c1e2982032c1651c99010e0408c02806302d409581dd00ca15840db8199033a17e40188ecb00be4afa018c1dd016a04ac2b08065036e066401890bf06fd00c605a812b03ba01949c98dc30c4617e43ca94111eea3a1c01880f10f1e15840db85450a3a15d402187cb0ca622c431e40f18e561dfc92e8f7905ee4c247958f430b8e088c14f4065816a04ac0ee85f90c46370c3ca94110a3a00f408584b9014226440b2806507ea42fc45f8e3d03f21e542ba8dd91eea3dc427c8b2b097e1e047b7870d19e902e6081805f0ac20284896848d017206dc0589386817302e40cc80f0816b07740a38f04815307742fc86231b861e54a08851d0ac21ec485f8043028e15d427981b7021622fc05a8185079e0fbc89680d927c623ec49c801d016e09dc9ca925d24321d843af877d0ef60bac98486030b7a16fc0f580a91e3a3c8478f830f1e3502a601c80a883d740ac8249057061e40320c2c10b1476264405080d9030a0bdc032842d03d509de0c282f703d737cc3bc40a981b202a400e814702ea15d49ca92190ebe0bac9848f6b072e07ac09189570fa21f6421d883d00b60a0c7e28301202902d60ee81470ac213cc0db85f90c46370c3ca9411217e1ec428e85750f5e37ec7919063016a00dc816828d04ee502c80747af89e615840ee8147036e14746e185f90c461e543d890bf0c0a1eba45fc43507e646141dc47af83ea15d46ec8f051eee02d401b8f55051a09dc31e8bbf1e86022c3d78217030a17fa279c51d03ba370c31185610f2a1ec485f8043028e15d42a581990f9622fc1bf8f2b1e0a3ddc7aa8f6f056213ca458c8b11e5522fe0ce827a8f97051c0ee851d03da0bdc0fe818b0b4e17422d9c2970b9a1f2a021c147217a024c0218041007a18ec9c981b71eea391c2d98f2a8e9f0a3c7e745b38a92) (ReplayFast.packedGroup 6 0x5e4098813b000e0e8c03e42218cb207d409c8869051a173414982fb05f20bb4427880f04423d5c44e84bf0dd21fd43fb87d7054a1c043348e348bbb044416c4139851a0a5c74282930cb222c42ee81b1101e05e47ac813905f63d9a09cc293051a196414b8e85116217740d8880f02f23d6409c82ed1ead04e632c8293051a0a5c74288b10362203c44e87f910ee1fd43eb87d50fe21f942ee81791eb200b47aa8123144604e418384bd117e4c143308f6911be3d8413386dd0e92306a46fc0490c360f3c1ee83b9086a3d7a45fc65905260a3414b8e85116206c4407889d0ff221dc7aa85dd02f23d640ba872f06c6099c12786671e8221bc7b48f5f02221ea245cc123263522c60d882208bbb0a3414b8e8508160a3414b8e850b9a1964024802d0bba07da110c23b046e08847b0806b1eb117763fa87f70faa1f0c45683cf027612f40f283b90cce10d42ee48ad80fa001c098486990263cca433cf2f051a3d62431c83510ee0e9c3318616909f3d9c1468fbe90273eac1468f5c901f472478146679ec20a347db46498bb20eee02483bb21ae22e2205c1b11e0500d67818f571eb212fc01a87ad081517860208e408bbb0f747af45bf85fe4efa1dfc7311ec1032e0658f551d0e0a2c79583011d0e0a2c79582ff1e0a4f747bd85bf24820efa2dfcf7b1d0e0a2c79582ff27ba3c1402783bf901e3dc2065c665077e375c2f085bf036a069c87c81b5019516fe6ec82851ba1032e0d885bf0bbe032c79982851ee116fe78282851dfd032e2ee85d50b7e00e43248f7b1e563dd43338e1d0476158c1ed80ca8ccf12fc01c803d01b20054333889d043628ec04e83cf02ea0a0c3ddc7bb0275199e25f80390fea1fdc3ea82a502760a0c0ba83cf013d19260d893eb0bbe177414287ab148117861df8dd70cca37547aa8f29036206d40d38f03006e192c33d85bf0baa17742ef8f611ece3d7411a84bf03ee1fd43fb87d5054a04ec1418175079e0f6c9098e1a877f06c418086650bc2011c06c867b0c924f7492086671bc637941df46678cce203c6f68deb077d199e05b819d1b9a373c0da854c8ccb200c3fd86650cce3d8c1428f390362011c78883011f7e4f749208fab101f12fc520466785260a24794804703623c0c18093dd1ece17241778f570cce19a417b8f5924823d7425f80392205199e78193dd1ece21049208f5c8ccb200c3fd8f551eee376c6ec828d1e56011c0d881b51e0a486433288130cce0bbc1808f6b1ef64f744078841897e00e40918bc2902706c402382ef05ee204c6b08f6b1eda0c2c19c83371e862c24607824b030d19960d88f05008e19a433282ef06020bdc4098f6b1ef64f747b6830b0612048c7a18f6f1efa1df4a0781fd1172092c7b88e1d097e00e40bc895a90273c1417783011ed63dec9ee81231446204c1528e35101f49047b8480390060a541478f5490073d8c1438f768ff73a1c74a82891d090f1e1b883c68bf307742fc47e78aca06da3e6c4d703011f2e90a809f007a06da33bc67709b51ee6918854b24411ec60ed807e8f5f0dc41ad45338ed6381c3ba44558a661152293c50708de149c6c4885310b221e4473857d0a524842293c5070e2614cc29392a68f0312e40db477f8a021be438991b08de706642bb86db896e509233bc86310a6404a0b8c70b02e1194e39084468c7b148c1af818c833f148c0cf450b8a161be4958462385d60c122fbc3c101b6215422845d1839e17da2e7c15b068e237a2e3c15521a9063e0ed818e8b37370c279c0090f31135628f8754895b154c23586da827b03542b38199027a06da246c4590d450ca60f981ef0651115e2e286f2886f10dc7e4822f17e110de0fa823b17e10fc60e783f487cb016404043d38ab21be48a7435b8eb64564908430f82c204fc2e742cfa32615fa15bc35d250909de19d911a83f30da466141eb86ce2d4a0a4c61d1c65010e3058ce88013370c0218149001103460cc92308087010c00482bd03ba17e42338dc30f2a1474083811325d24ccc24880d103d605640b3827703f201fc15b830f06761c5c167430f96be2d6c5b28b610df247da167c07f059e2e445d5880f17690b3e03f82cf175e2e3c32f8676859f01fc2808557059e2e5432f86f925990b3e2ab850100fe182c1d193ab22d2198c5a242b7971a2e645cd8b9d16ba142c30583c10ad612c41f241f98c4614740ee8dc30f2a09dc2fc84670012010c08992e92666124408380d103d6345c0fc8335160109de99992e903ba46120fcc167057a34ec0fc8daf1b2a36dc5dc8ceb081e13fc1d183c10aae0da41c68825104e20a4429884b232a404c21186ab07bd07e66918d2d081e07e45ba8853041232020fcc55b0cbe212421183a31a1507ae0a381888087002415e81dd0bf2119c6e187950a3a188c2bc81eb020e044c9749333008603460b18a048087051c0c38189066a059c67d807f01a2010c5be8b8916b2142c305865f100507ae0048dc302931e5416c40e78c76099c134818681a3351c0408b7a816b156c27f83a3098221a4433884f11b2298a021cd5d007702045c2401f98c601745a040098012370c3ca851d03ba15843118575028e007c0db9393033200ec02180b506b64e040a5926b283a07ac85a4043828e42fc0ee92e926664e248c287e72752010c16492ef04ed010e60d805d1661))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfc366879e840717c42ce812d84b2091c7a38301006a3d42059c5f10b3a3cac1108f4303ea09241808f6d00f700d47bd4007843600a41478289005a01ec00380b31e563a1c1108f4303ea09241808f6d1ef61cc42e181b11e0902ce03d80070436172c014828f0166091c0fb8e831d8e186402380b101fa224c06c883504a502ce016807b000e032c10d85cb00520a3c7408ec51e4e03f4127886701660e9c15288970c2e1aa416c40b39d02172c33181b10c2e3bfc44b81790f86000203dc21b0166172c1cb8029051e0a240f4802d015e433c10188911126225c41a87c3075201ec065805500fa10ec0968205048e0946740824183623bfa102ce8303623c0203dc21b00520a240168f2b1e86092c03d8e1c8407086c2e586190c2e198c1d3883d0f8a080c7958f4304920c047b687311ef5080e10d807b019507de12c82471e8e1cc41808f508197032c70c82471c2d032e128825b1e4d02ce2e587fd10c61ffa003c21b019602cc2e58029051e0a2401681f50442096c13281f71d02219c20d83a7036220cc41c82a51dfe116c3ea8897040a080c30c8007068204c2110cf2b1d0e097c1808f6d03623dec0788f048197086c2e58029051e0a2401682ad055e0aac07381f50442185c4498835074e106c20e81f701963a1c0858f7284431aa4359822104b63a0479a8f3f02121ea2110cecb1ef23dbc7b98783091907de12d8e811d8a00f4084922683eb385c70e8e0504b2388418081b11c56384c078c7310139039e02b92cb00ae172c30b866325d6115a059c5f107b600bc2e587f303ce198c978409d8072172c04e82df07960a94330859d112e184a025c22d182900d639885cb005e090c01a83a70cd2198c37e88b70c3500d641c82a50fae225c37e86610c3500a601a8f5d0b9600a41e7802d00963ca204ec0390505012e02582ff00723c0a01ac029079e00b479485e721a6086c04e8f59006a386c98b85e104963d847aa8f410b821ad42f8861711220c04177845b0fca3d9c7ab86e921b500d604e8f59005a3ca401a83011ecd027601682f71e5100d60168f2921a6086c01483cf006a3d04123824d1eaa3d8435a87310c360bfc44988971e061f4c3e1802b02f222b201ac02d1e52434c10d8029079e015c01a8f03005605e403e87bd016600de0918788806b00b417f8f28805300b479480351c3600dc014821b04ba091c12c8f611e823d6404e8f5d05fe039c7b387311e0605e41778f57024603c2073c04f0bce0ef425e84c905ea3c0c7ab802b02f2048c51a87890fa1027601b802d1e5200a412e8f61006a170470d83db005e012e17f830101ce3c0a014c0351c3600b479490d31eba172c01780291ec2176c99281fd1d0a012c18084211e063d9c04e8e34805300b479482ff006a386c0168f2921a63d741ed802f0b963c0c0fa8e850052434c7ae809d86023d9c25f809c83eb434c7ae85cb27ee039e7b384bf0506027617782f71eae1eb47ac4037806a386c0168f290cb2200c7aa87fb006e4c948698f611eba0bfc17b83db04823c0c7ac818702f22a7201bc65910061fec0d8821b005a3ca432c88030ff6011c1808f670b9200d470d8f03005600dc7ae89bd097a0bbc17b8f571eb2048c3748179026e1f443ec878904ea3d0437f824d077d00de015802d1e523d541808f670b9212fc01b82a5112e02747ac87ad01670bbc7ab409d843609241308f411ec217c41ed86b50c2d00de015802d1e520c047b385c9050638d41ed86691ec209847ac82ef02f2257c7ab4035805a3ca432c8041262e3d842e0803510063d543fd86b506023d9c01b821b0496097c7a08f590be21cc430a88911126116c41a82a31d9203ec02f8665013e45040d8841b137a3c0c71a8f5c806f0c047b388030ff64c5c7b090d31eba0bbc17f82f71eae3c0c7ac86e9007212fc39887ad079638d41eb841b1ebe042c3324035805a3ca498b8f610b8201042f0825b0bca179c7b38f5d006e3a1417782ff05ee00d201bc1091476029406c8175028e106c7818e35007212fc3dd402d85260a3414b8f551d0a00b470d8109006e022613282d4806f0a3414b8e85011200dc2054089851a0a5c742840b03ea219c146802d1c360a5c74282931eaa173432c812b03ee1fc43fa87f70ff2116c3ea82a510ee0274333823901120f3c05982210c2d02ce1e7828d005a386c2e686590cc61acc1d38f5f07e6204a044c109007a4cb41288f410112027c029805f00c2456c1fa8307061a0dfc7ad408984a23d0401e81750112039c05980b11d92016c8ad830706160c347ab8f5b064e07141bf40e792ae04c47ab8121000e07cc012915b0b720c1c175409d8b9a0a341498f55052e3a140168e1b03ea219c0fb87f7054a042401e865904d202741d680a1097226440318ec90a463d04073821f053e1b247b243ad851a00b470d85cd03ea19641e783f907fa21a47af841d074d027601e80a5013a0f3c1fc80d910d2094e20d83a683ef042401e81f7075a086c11c8f411ec24c5403191af02ce02841ff818a844317a42f886331e8104e6972826907f24504052402d83ea088443382370cb204e4434802d051a0a5c74282931eaa173453a87f10fea1fdc3ea82a50f8603247af8701074e115c1e78f610dbe102c71a8f670bae0bcc7ab81230f123d0412991388e0308dc01681b1101e) (q (ReplayFast.packedGroup 6 0xf3c25e89bc813b048c37485c904361acc39880671c3a092c7a185f101130c2c30a82e321ba224a033c7310111000602790d3043610d48e790e724824bb47ba83cf097a387439886ff02f200043e188ba800b179c17790d304360c0417f828f0bc209741238067000a02747028e8b1d263a5c73c8e89015e3a0a002cfb11f263e0c7da80051e1a3d2c057c30b0e6205e409187a0813b10d41dd4067a1a6091c12e85e70bc20bbc10d82ff00ce3c3c7c28e271f2a3d340bc802b006e015c3de807680cf434c12385e70bc20bbc10d830105fe1acc03380cb03ee3c047a28f4701130f7430d8179005601ee09188930fa604c2033c6b30b82086c2f880531c42384c7158e1f0e62012e025924880a717c41ee805710de224444b845b0fca1f0c103805306163c2445c8f9880a73dfc7838179005601f2005c00700520a3c144802d05ee002c2e08dd11e563a04799804900f6014c79a843501b206d40d381b1016e02c4762806703ea086c1278f270be20ab40f387ff10ee01ac1e786170c321aa4355872f1e7e3cec0c2879880d70ee48ed8a09099a12bc25484e90d9e1192029c07b00a6022470b40538d6601ec2e083dd00a63b1404e80af1e4e02cc79d806b05b102ce2f586171122116c15781e6815f093c059409d843602ca029c07101b602bc02a805280f7170408480fd0222385c7628f35015e0154359805380a63cec15a844b2142027407140539c2e3b141ee80531e4e093c16b806b8d9a3cfa029c5f1045e185c7fa90ce8017190c00582f71e563a0479b826700a63cd417c806b00ae01ec07e8ec5015e0ab409682d681cf1ab4073412d8d521b2479d80e78be6112c071868f013b208c3e7407b813a0b6a01cc049053a4862003c029051200b4003803905ee3cac79b8267013a0b5a029c6df028500e603d8071000e00a401680e710ce3cdc02981871dfe05e41448f2b005e0e5c01c82f31e5a048c39e80f181e23b1431f8f2704561e2201cc3a10f563bfc0bc828f1d0200e41448f2b162a198404e8b1080a700b40738029051e014a078c1e9015e015421d40e780f6001c014828f01ce3a4c0d883011f723e540178f0f02f203c41778f8481e312fc2e580f081cf01ec01785cb00520a3c14482ff025a3a2c73c817906020bbc74b8e89097e299c09180e6825b0bfc01785cb264a0c0412e82ef1eda3c147bd8f6b02f212fc078c12312be039e334895a80f7001c014828f051200b400580e700f6387470293431c4d01ee98b8f9506023ee417f82ef1e1e01ec7c240e7805a385c01680071e6e00a41448f2b051e3a04134810905b6001c0168f3700520a24795809d8dba3cfa005c2f71e563a0470b82652659001e014828f051200b400383db07ae0274005806785ee3cac7408e1700ce022204ec2ff00a706c4740400b800e0f6c1e78029051e0a24016800b1dfe384c7848e791e0a096c020941b02120294050899105de3c5492e806302ca148c78387311e020cbc116830b17b1012e3f280cb0616220a005c02d0052002c00383d707b60a3c7408f3505123cac03387a91e7d00e60da84d2801700e400383db079e0e5c014828f051207a418082ef00163dec7158f8b1d2e096c0208109014212e409180a500a63b4c0ba80af239a255a005c2ef0072001c1ed83cf072e00a4147828903d212fc0058e211eda3a2c7bf825b0082042405084b9024602940298ecf02ea02bc099400b897e0bbc01c800707ae0f6c1e785cb00520a3c005804b1c0a3a44744825b02261eb405283ab02ea19a4533404b8e6212fc023806700f6387c12d80a1014a2644031816521ee145c0258f4480f712fc01c85cb0f5a0eac334884080cf04240888e24801712fc01c800707ae0f6c2e58029051e0a2432c8e871c3a3dcc7b5810b0f5a199420d83aa800f00a4144802d000e3cac18082ff05ee3dec78280f11ed9001e00380290016019a01ac10900c646bc10b80a102ce4532005c28f00160bfc18082f71cf23a5c0788e8a801718142e583a1072e07a49fb82ff05de0bdc16a810901fa04440c3807b080a00d40578e211f263c247bf802f00aa0324091800a806b00d478a8e2b02f2090c54e40358e6202747098f070dd200d203dced31d8603c47674067800e18141d08029051e00b4740807b1e4e02cc76280e700ce0ad436a8f3b261e0b5418e81090222219c70b8f35080a090c97a40678c0a04b410a85fd00cd04b61d0800d002a018c06c81111e6a101420e8c9280cf019c0598ec51e7604b420e8f35022207d616d86e11e7d04b62e583a70bd61aac3218833054a21d444b868d2142184c79f876f08961cbc3cc86e11e69039e014802d000e0a3c74080d505a902ce07e82d480f700b42f8807b0166385c11780e6816700b4014828f1d02001c996407b805a00a41478e8100cf00e4120400780520a3c0168007005e00e41288067051e0a2412d81f480cf0a3c14482211c39001e0148289005a001c2ce85f100ce3cac7a1824904960c047b6807b1c39019e00385f10b3a00b4065812d005a00a4144828f000e019c2f880cb00aa17ac10d85cb1d023c9c79d824f10ce02cc0648f350d9e1772059c83d0f8a01f40bc824080cf17ac2f8821b0b9602cc06582031d023b147938f3b01fa019c96a844908b23cd4359841d01920a9441b889710c2186c23e872f0af2) (ReplayFast.packedGroup 6 0x25ca099c97f04ea23dc10489650506259c4c38961046a2414284846b0aa615f4442882f02da258c28f821703ea25ec4a88133128505b611a89050a1211ac2a9857d110a20bc43d8e3f10f2214c39087eb135219fc06d816d12a2260c19c838f072a0d943c782e50eb21e443b586af12f50a0e4b3897f04ea08244b28961053611ac2a9840f238a0a0c3bb836b12a207d428f87eb12c50a6e3458942850711ac2a984d709ba15f491f918a841309d44b282831226259c2a9846b12f6160443c88530412250a141c91312ce25fc13a88f7042e25944b18505227621e442989a901c2250a13ac9a311ed08ce1cd839f0936157c21f4027812e076c013823284a70354129426b8df20962134c1d502c642ca133c15d0b75099670383ae84c7036c293426182aa4f4212fd0c7089d09062da85b90481097625281d90cf905b61be816c84b714449ad42598ed238fc8ce415786fa1f1c0b7815684af13f4858425387360e7c2b3902484a30e04053424f8a7a4ce20f4c1e91fbe3f4c1438e9e83ef058c010801b03ed09360ec90ee84971a040c242498a3615dc25b8561033218d43c9942484831d8c2b087c8846b058c49e422b893e4a82110c51b0f2e220210fc1df21dd085e25192a0840b0df4010801b02de0812103c34314b9080e3918202840b443c079899681671c2c28b80b2840715c428d939a83ef03cc1f841f58e4615dc0b7939a83e7150c2a084f883d307a4148828b205107a675782851d51079e74e8ea7051a3af2073c64101cd07963259110836b146c3c9874c830b0f041d188d082f319e432386750b42177c88986a082e715842ca41719d5a3a741428ea68287497c00e81b682770f041d1840f0f0e20fc2284139829e457a09bcbe109ae478a09ac26b253e09ca099c3390f4504c6163804c825b0dd45d9412791ce2164809412386720cec55a4121843e4142078c54d085a486203dc72306ae01ea071c1df00fd032e0ae8717230e474490440b78f2a17b2059c14f09a1005e9be8016815f0f0423482c70d0a1afc3db918a813b053c0b84089986a0a6c8c2407d81da281203dc51b0f2e0f4203cc3d3148101de236865f0eb60ebc340806b8ee2234a033c16307e1015e971859a80ab0b647be404b809630f2027c5010df23632025c04b0a3215842c8846726661aa48968679142230ec0278053858e308a027cdc50d521972026d1590ee9012e9129333142500e60ec86b8806f0df49f6403584ae4c1a016c01b004605cc9cd402ba03608d4804402980d2073200ec04d0771005e0b181cf07ea06643c08188801715bc8aa8954800f0e2c8719294800b1754361867480074fec3b186ed060900060168029051e000474080071e66002c43382891e56001479a8003021203f470b8ec500aa06c406a8eff02f200ac00b807700f2090c1e78f370bb248aa00bc1b11dfe00ac0bc87bf0f8a1f4c43b89571e5a0bcc79e86491e6e1acc39883dd0486186a001c02d00520a3c0008e81000e3ccc005886705123cac001872f000a374c6e881b5034e06c401c8eff002e3cdc2ec801d0dd61c3c33e84b31e7d007639780490c923cfc259912d1412079200bc72f1e6a190c35987311e7a3cfc17985e30dd61c3c796867d0f3e1e6c366876f0efa3cec79885eb06120acc441868d10462052001c001005a00a41448f2b051e3a040058867000e3ccc0028f351ba637440018f2d002e3cdc2e086b3036a069c0d880391dfe0c1437580351e7617ac00e83dd02f200ac03d8612806b374c6e886510ec61dec79f401d8bd60b5410d804a802f00b4014800b0002219c0038f3305123cac1478e8100063cb402481b1060a005c70b83f904d24b9405284c71321005e77f8123051e3a0402482891e5601c40bc802b030e255c3e880f1121e2434330870b0e861cfc48490af03c9000e0028f3500920e6c6e98dd103e60bc41798eff00063cdc2ec81b5034e04e401c8e17030e1bb40bc85f51e761ab479f86dd05b62c5c31884cf03c9000e0028f350d660bcc79e85c905e23bfc0f980490736374c6e8864303d206d40d380390a8e1bb400b8035000622440ba817908b6385c8d78f270be2433c76280b100be0364012809f024e44b41fb83eb1e7e1de43ce87630d264b5200bc21b05a9000e35985c91dfe00d44498895111a1f4c40f834d060e0bac00b801d0242036409881350836000c015866b0dea21cc2f485f10196085c79340358c3618541ee85e90be2385c06580351e4d00160248dd31ba2044421a91cf01b23cdc0da81b1003a02dc058908f1dfe01ac76283cf07e6385c0bc802b0486015403e87bf0f821f4c40f813b12ae12f479693db0dda3cf432282ea8003002c0038029051e0a240008f711d1e3e441808fad26863ea439880051f4e04440d88f0b05de3e0409180371f5e1b8416d821b04b61e84023c1791c4500de1858f49048e0b52002c28f1d1e06c41448f71051e3a3c9a18fa90d66011c1808fad1f221cc42e48f0b000a07f417785a11f021ba409180371c4600d47a485f1045a022201bc24300cd00161478e8f06020a247b893431f52086c12d82471c463d2417780528003002c014828f051200b402790d305fe0c0410d82ef000a3a1c7b68f7b1e0a3dac2e486e9024600047b9809d1eea098c1268e1d1e8605e4015803700ae1ef43e8807d026e))) (q (q (ReplayFast.packedGroup 6 0x9b4169809e87d74464922439786ce31fa1acc76706b21aea1aac36902be4182192c2c71431099e3e3854b2461052e1ae83391f3504fe8b58a3681d30ce48c78152812b1c4c1b789f880df07549c584e9220e0d5404a816721d2052c09f816927a6009419280e900dd07ce35e88a91156214c71f913508a501a62b587170682182c238913d0782230413388530a5900a61be816f0e5615d424a802924621ee40e585450a9601a43e3858709f100a61be816f0e5612542c685890f8e00dc2a5802903e50d6637891dc854f0a9c15d86bc85471a641cb418d85461c9201ac52306b21d4c0c6803506610fa61ac87230bf50f5e4dc89b70049025e04b934687a319bc1f443cb85821e9a1e4c36b0a120e3c20f85290fb90efe1a98472877715840e98594876f0d4c8b643b5a80a095a13ec27d28090eb6340875b0ab6197c20787711092234c85143ab875636c43428cb487571a0c98843a98d0a4dda0ebc51d03ae058c0c443a78d2e0f22171c23d05a6023c08e41e785c640d40f3828b1fd90e5e076849308c222842a48738863f089c18f423d873e0e5a118c2311fe23f9c11e8e3a84630e9c72f82311ca90e9e11b9054873b0e741cf845d00250e6e31085bc872f0e74009849308bd0a269f08b70850b0a14144429180023d8a090c39702423ce41488e94872f3cac5188e8685d703b49ef425784ae0baa1bac27b26be02fc0e242eb85d60dce1b982970e9d0dce74d828d1d490a267ef905b051a40a2142c2891fee0a1481b428985124b3a1b0c40f04050d5e39084d4869b1ee473181ca864f16b43d2431f978a2f441ba8bee861b07440cc885f21d2459c0db430b8b22165428d879886134d8470389da860b06648d642f5881a1172175c2571fc640bc1458eb2832315643ad83470e260642172c391104a20b409bce6d221604da0fcc36f06b507ae0fc81eb16c50b7e25d940484570fbc1158cb706e62d9a147c2df05ca3f4c1478e9e85cb0a5c1468ea885bf3afc7fb828b206d048e1578a9705bd02ae055812318710b8e0f3828f052e3f4216fc343066e2b3a167c9d903010abe1578a9b152e2a82157c2af17a60d045fe42af86722a5c5ec42ada15e147c17d874c85570aac1b7837116990aae64f836d172d0a960008e951ec60a2c79c42a38ebe1d8487e92da80430e74009821700421a64232429f8a0e13f46db429da2a2062214dc36d16ed0a4e1fd8678850f0d9c64141bd877206f41db428386ba18a213fc3f3240502ae1a38123155100ce0558032805709b40158bbe84f31754369863684eb13942734263836200940d3812881931074064425784ae0a4414a82871fad095e1298ea3050a3aaa129c28905263a62126c611165109261a2833b1649008600d802101dd09062b388f481cf354c1d18d7480b7016c07340c981920f6441b886104f1039e15c80ab01cd05c60b882411fba0a1c7e8424185220a2c813423f86ba194a11cc561255508d637c8954845b0dc41da422b87de31ca019c0330b6505fe287817e8193172c064408784a6021a114c55304ad06d639081b4800b191c002422581f65062111ce530025087634f8012842f4d1400940ad8d0e02b20f0c1e123d9081620d84a080e7140c03942038aae47ca100c50513bd01162ae804483ef03f4080805082430a4c14a8e80805700ac0908229044a08b47f0402b83ee00ac1188239201d07de7e38fc5047e3f2a090c21d044604820dec5a3256505b69af816c83431d0c311416d8392068413d40f386de1c0a013c3790379008e2da85a70045004e0798027002625cc07188f681e7009c009867311ed009e00980f3120a009c4b98913033215840e987c90eb225841a3816d2462260c12d895112d61c5c2ac81918df246944eb416d9226009c120897281e7244c0138973001215842d780130e5e058c2bb851d273616e439681d70b2206640b185770a3a4e6c0eb80210036071c0e2831f01e6040c91e40279226004c283896707360e744b08027120a0d1c0b6819100e207dc2bf887d04021bc4101896b0a26101c26886050d39080e4b089050026080437c89828403004c28381f70afe21f444494450cda25443898205130d06460c881f78aaa260a0c8c3470a0e0e6c2bf82cf10fa04ac4449127100a18044b584e113ae260a0b6c90512c605b40e888f682db11bc96f887d224e222443c85070ad60e6c0b6895102de034484b83f5130e0d94131416da412461c06583db1bc1009e48989610026141c4b3839b02c6066471e912b039e0fc44b5836501b61544013896325c2149c43e8987111248c44c1820112a1009e48980130e5e009c0fb41338d160dbc3bb402d86de0f4a009c16d0026244a011c6750879004e4b0813312fe004c4c387930a36226c47b4013930600b44bf81330046259c0c8875b06e2080c0ac85712682004c00d81bd11fe25243cb8221045601ec2528947128a028c490846900ea39c20c8c13312fe008c4b3875b06e2080c0ac81bd11dd00b64c1813312fe259c011857126821a043b7802d03222412016c1330ac215c425b81932849008e4a88943003616bc10c802102da03e41b4897f0266146c2b889670b6a16e401180e105d60dfc13f8eed1dca3ba418581ff055e3bbc4928ef306c21a9c390802c826704cc4b9420980023dda0fac51b049905b6099897f0492) (ReplayFast.packedGroup 6 0xb545df81df022e1584066827b2182045c33e80d501a607641ee83db1e6a0ee481c828d210107666058c091792301c0ef836f0cfa0f4c602406d85aa08ec121810d0dc21b7436687950f2e07f47178fef1bf23ffc03683dd04b23fe415581d926d5096618e83870e4e0d8a0fec23b0486043437086dd0f2a1e5c0fe84371bee3b747f4806d053212a412c4299856a0aec7ea8ff3063a223a12cc22f0c2201d42fc8ac2845f325c64d8c9f193a17e40c88abc80db15c428c92c709ea01b20fec23b048608bc08686e107ba09643ca87970ae20c8476a8ed90a3214742c58363063a07f476d42598dc20af43ca86a90af2112c240885d10ea12fc99981df0096045c06282991012209c1c6836503fb4dac155410d8dc21b7436c87950f2e0ac4086830105fe434c504840503fa0962135c55904d507f6869840505fe0c0450486a90af20acc0fe841b083a3be415a82b9207a43ec810441da1a60c042a08efb1dfa3bdc2e4841c8a83434c15a9329005f40fc017903a8567077c15941fda1a608bc12183230c2201d41ee83db15e64074838835103f90c8e6a58d551aa2354c148c5590df21404403410d856230ec37086dd0db21b343ca879705aa16e4086867d05660a4420d84ff056a0c8c993903c89ff3b7c77d828d264e3baa191c41b056a4c9c191441b991a32446478c890ab214041354323889640fc01793332076497c92c8573208635b46b586f91ac90ace5fe8bc7180201fc3458b290b062fd2148c23b05223b7499393331faa0ad46468611190d0a46121823b0cfa0f74148932726663b5c6438d4b1aaa35446a982b30efd0a461ee8c3b0d5215e4225848110ba21d425f932705210c866e58ed51db2502c191832108350ac661d86e10db21b3416a82b109fe4c8c08685a325321502158c2d50dc21b7436c86cd0f2a1e5c2dc810d0cfa16ec15893270b550ac661d82b121160a3480045bb97fe2ff46008bf72662485c2ac9352856319f411d82431dc23ffc1ee9333190e352c6aa8d511aa60ac43bf45b985aa1b8427fc1df022d09664fe8a5714b2296c5208a4d0e261d6c27f855904b116ce14690408b57410411d8fd88b4316842d5867a88d716cc23a846b1a9116d607d8a16802b005494e45b39a9a11a46b345af8a7e496a2d6c5670f6907f610982110b4200340fe400f802a003c05145a78e460d4c8574513a3ce0fd2139c51304e5167646b832e8b2b077c96145898ec2446496d820b06fd161627484eb0c064a2a2c0c51b1135114e2298d388aff056c04083470c12346a203cb9f080e2eb2216c42d16dd15be574808115e5105e20b89e08a9b2afc0408ac289a72e541d18bae8317134c5d841618ab60eba05fcb731a7e0dc464540bb86e233f2032c51d0ae24e5492e8187031601940b0857104ae030499580bb017e046c2c2854d0caa000a269c4d31775157618085be886710cc71c454ba51a10ce219867c84d71c4c3ad826a8a8b33ec2a1c07f16cd15060008fbc8a5b35f403f8b888883434c9928440867f2ca419f8b588a4f33d467d86f919f9144e01e9236887f110421f854908f9142e32d847c89f313e458c8669160913e633086631611139e70a823489af135c33086631ac1135e6bd86691ab911b63178cf2875b11b41d642598df2184412c44d591b61daa269cbbd176e2e8c4368b9689a30b041ca437382de0df43958372889f22242274223802603b411e8222899b0b0450f442f86ce31f220ec41d085d132637c83ee898f0bb48ea44c5867621c21f8c47112d10fbe19d90c928890f0e20a88f486e70fc41f7429597ba1cda141c2c7102101de2ad8076819f033c1e142538e120a0a064c25306e500be01780c884a70a5412944bf8d6212fa182c1d106090bae34a86910d32004c2de40df8d32231c17540cb8a1e032a056c0df015910962ab84248337076c0cd404f8ab2013a12ac72104a911262248d38897f0ad4986443780e210da25ec4690a1504f60e7813c8977337466b8ce1015e31c225ccb0f015e2b1225bc05d139112ce8a182fb02710ca61948900895f12846a24133868e18345328206824f1a2c093813289530be417d8a08809b0b3402643c3893a4362059c40f01650a760b181d521d20a721b5c36b0eb60f0a242c48523a5128e1b789e885530aa40e040b388d2481204ec35f0e16401c385814f01660d7c04e863d23020e22250c36f1905127e34581271b3512561a1943e89271c8c1a9875281d711d407542c586860b141ca447d8c9619d209dc4ff08d204ea22fc6810ced116e1b88b7488b30db422bc2c10ce111561b78b4888a70dac65f4337866e451a1ead2e50e46148c1ea83e888a30d9c872444986de31f221ec36f0d1604cc22a8d9a85530aa41e3443b8e461d2a21ac41b065d10b65b483a316d50f2619c83c88843121c8a5441b89f201b62ff806c881b4adc262434d8cf20b3446441318d060dbc3ad813083971a0c1b7813080df059c1a8872b27220df41f781d503960d34076801300dd102e3429300880f0e8c5c9439385920e4a1ffccc306ce32021fdc4fd0ce10fe61b3867087ef121c8d94153867227640a943f185da0cca1f7c72b06fa4cfa1cfc5750c4e4d043f0424f8da61b0c12791f880430e7c01042e986a61e441c4861f0c4a229488c82e884db39245f0409f803207bc00881ed10b6)) (q (ReplayFast.packedGroup 6 0x34c60e91a307ae26bc25e89a083f312648a98a4a83af049c0288199006248942b0802d0f2a15c436d81d7093212940c489d1032229020c4c5610311075e3ad85610cfa164411b84ed06ca47941e988e31c7e290442f811f04a2035460e8d112346276c49a404583620112093c0510f2a049c4e289c71506129442f878d0386468c2768c1d04a1049e0288199006248942b0802d0f2a15c438986db149212942c1885f0f1a047c27680d504a230748d189ad129a267c09389a68313055402281b682cb0d940fc405180624894016879503ae17e428e814722622b4424c848f0dae06240c38fdb070617bc8c2801302ca0bdc02882851896017459f83d3168d01462b88281037a01449ce41d780621e54086805d03ae129433e814916f10766273829883af00c40974149951206445b7412f80ba27aa086ca4900fe2dda082c55b1a2100c62c685f9006103f628086f90ab21032018c1d3006102561a38dc7025e156437c850f072a093414a882710521c54388861d1c7e2224260829927861cd42e283db0eba0bf2018c03103be1e5407e8a4b068e077c3ad809508060dc44f440fd83be27940ef89c91396043416089cc80631e540ef89e3005f0d1c4fa8a8302b61822016c7970d9a1b84017802d006204144cc839d0292295c07e81c38ac20c34276878c8293151452b41058f2e00b4018802f020a295a018c02d005e1b8436e86d90f2a1e5c2fc85610062074c0cc82370cfa0d9407a814905a603f407281b7187609ec17c82ff03ce0d240fe41498bf2074c33e823706ca03d40e182d5187615842c884eb02920aaa07acaf715ea0f4c57640318dc217e4016802f0f2a1e5c01882d3020a4ccc3c6852d0cfa01fc27d8b2917162e040ec826a806300b401786d90d9a03d40eb85790061090e5c580811ac508ee2b78a8a83af158466781ad07ed037628e81d705f248f2016c02f0d9a1b841ce86dd0db21e543cb85f90ac200b406e873303a6066411b8591038613ac11d82d301fa160c07281b704f60bfc17c8243048e048c9c8830c848f079c5df8c2318a24cbc03a8e5c8487242c186423b950203740e98237047629fa0a4c33507024d7c0a48001048e4fd40d882a484770d9406d82bd0722209c71f88251cda214c3ad8a21142a10f44ed8a73199e29aa0a4c32f05de09c206ec5f901b60af452382d326661e3427584ed09f603746598b1f04b22eea06ec0fd01b60af422d80dd02921d6c1c88825105243347369127018e1dcc5998b9309c20d0ca1541499772365460f80750475037622d8ac3163a2a445508ab501ba0e3419a8123070a4c4c18940dd8eb620944138e6d1c7e03744ed8b0d0b5a2c1a016c5610dc217e401786dd0db20af43ca802d03a6066411b867d06ca090c16980fd01ca06dc13d812b05fe0be415982b1056a0d1c1c681e7104e052463042b5954a2adc1a281e68563312c1588b2085670acc1e991e511d620bc1c68345068e2a7a159cc4b15c60ac61a381e68487090c2fc81d3046e2b941a382d505570e049af834f1f263e547108f9707ba00040254243846e0d9415e835b057a1ccc625856103a61644272823706ca06642b88391104a39b49088759280a00047db8fb31c520f7468641f994820f4c524402d8dc20af43ca802d05a607e2016c6e10bf200bc36e879505560b5408293330cfa01fc5d8802d177a2a545cb86f9068a090c03a8e7705f6396a155c5f9057a1c4c16a810526661e3403f867d09f600b41a282430e762334417838d06de2a1c5aa819116a108de2b081d30dee13b42c8402f805e0b4c11b8a3885331564a1e428d8ac2074c8f08590846f00bc16986e10f2a1e5c2fc8561051a19f42c884ed07ea08dc523428d8dc200bc16982bd0f2a1e5c0e98a4703f317e40fc810d149509661b687ed018d07e64f489f703f227d2126c50f068e056c167410d8b9e0dc41ad89e2805f1b8436e86d90d9a1e543cb802f021908ee1a1815b06e20e4441491270f9a4e9a086c10d05a908de25b8a4100ba27dc0c889f4845f08dc23141d98c220c8c1a48ae6821b04340ec41fd856616ea0ecd33303be1e3408b823b09da033406a8a0504f607640fe822f177e0004714402d80fe2c8c59a8b37005a2cba0fece731c6e39d470781fd1c9508be3c681df022e033413d80d5266619f406983b909da28142fc8243070a3824611822f196632c46568ca308b641f2121c07f0c222a345cb8b9503222e3a0ecc52d048601fc5bd81d9049a39d2121cc8d1afe35445c38d6b1abe1d6c1bc849e8477228411bc46109d214ec2c841d996fe2e2c3458b4a805f1b843668795005e0b54086c5710ac2077c3c6811709ca13a499180cd01aa069c23185a30b4a10649a7402f805e0b52036c417139100be036810d0dc21b7436c87950f2e00bc5df81df022e19f499980d3019a03540ec83b904f608dc1ec8fb0846f420c7fd828d207500be036810d0dc21b7436c86cd0f2a1e5c2b8802f1c5e422c8008e03046e41dc12c907f03be045c9b582810b664c7a017d33300da1b8436e86d90d9a1e5c2fc81df0f1a045c33e84e909da034c06680d508c628141dc827b005e3be4843823b1ff900be066827b01aa077c2bc802f09fe3bdc1ec804a805f112c01782b5192a2d3c03a854c847740f40fec28d056a308a036c10d0dc21b643ca879700da) (ReplayFast.packedGroup 6 0x2db45b783f10df2280c45541f38cc20b346968d231a16156423881f2864719842cd933303be0b540cc92310b0606240578323073a2b544368ada873b2bf45898b0d030a2b0a191cb071a222b2c170c33b009d02be33082e106460d1c057886d009e32e2057cd051a3a02bc63d43239a1634b46918c81030b1a140c242e19a22345c1918cba85ab166c0ef83490cf219840ef82fd0cc24ccc0ef82b9037a038c5b4886d16dd06f66858d2d07463eac92f9415037a0a9215ccb6b04d7038c68b411f805a311c0168259003a0ae4135410d81aa077c24d811f266606640e1810d23710ae601180d50936077c4bb81c3052509ae01682590b362b7c018802d04b21e6400e81df0cf234ec68a8293068e19a40cc923105fa33040278d2a84b300740ef8561006200b43c9851b0616087c24882b904b2313461f80771881096615c856103be0c2c248851b043e087491c826b04b22b92135c661059a19e4267826b05aa3ddc0838381103109ae330826b05c217bc1c18fa285c338a418383531f2e4fe41a182ff06060bc479c8fbf1f0e158c37a82e084d709ac69842b98ac2077c185849108ce146c10f84cf26660ae216ac35302de1c8c9fc939103620c3215ccc4727e2096e68a8d2b1a1234842ad866913b60e8c20782b8803b00c4016801d0b360b5412d89d1070f06ac1bcca0f06430b343308a47068e0e544138e3f0ece1bc437c8a09148107ce0f986851901096e016801d0b360c844e841d7833215842b8825b0a22055421881d7036d0d860a881b686932b8402e8a8886430b54018802d003a1e6419081992462283c1a2c661069219e416783448693198417e834594820c965238a2506470d1c0274321803a0c760978a4686272cec02e8c4885fb05549b282fb27f10bd632f8661167a017462a42cf8ac205544e08e110cf90a4e69d805d16e500762b08031005a1e4c00e82d5059e16340d681d303460134123c57108220fdc1498647048e192a167c51b0e8215841858467099e0a56520855914961d6c51f8a0f0d02198426a8bd4809b292c3ad8131147e0134507401d8f2600c401682d5003a074c51e8a0f059a292c0b093ad02630dc4251401da47227442b0830b08ce04c432f8679099e0072098ca6f0262287200ec01d00960b3414a401d8cf20f3c52083a31f560ad400e882727ea0b3a16ac02d14890b3e7cb839506ba02e215dccd919ce0d846714043946628a419280428573398421142b5909638fc53142b3956a017454242b182de0e02155ca8f00ba2c5a14ac2d91eed058632f8160809b1a040264271945a01dc515426b9a3a01dc688425995b201dc56b41f991461a3a0ecc1ed04ad00c601881dd005a48e42cd40d3871e20948a28cc4806300c457180d303b209642b081990ae21b6c01681d306161e6452493330b0607d425781f9138a3664087850d036e04ac0748ced02de0fd465a848d0756041c1638f7883f33494135882503f20e42135c8531a1a442468c403181a600c412cc7931a81049e3318126848f13bc8a540319a8a00b40ec856100620c2c524849103fb2ddc692868107da07e61668c4a83b300b469e4127a2121edc9b140d381a61cbc0168799189600c4524933301c6049c166811d0a1e0d1c0bc80d10b0612ec143838d105220ac44488af14e2361c6c58c9d0cc6102a0bccba1172a198c30584770d824eac45984dd108e0f7c1d089c109a504769998579161205e408e4127a66615842bc8b191b4a049c6c9850f033203442c18189198236b46da871702ba15ac1e0840f08d212c421287b283af1df447d92d882f3160c25c8afe824f2ed40408da4823b2c240408a9281a71cbc01680d303a606648968a4901aa126c01191b90386047c086c2d705f22a9a069c0310219026606a855f0f6a05e4667403183be2922016c797006233ec0188795005a33fa028c099171100b6018802d0f2a1e5c02884a503be4ccc08f867d01aa037442f8583046e004c1c08c1d01a6266c8d140dd80fe14b45bd8b8116fa1d6c0ec40d38eb6074c11b867d06ca47944718e3f053233d2028c031147101164ed82c1275900c63ca879700620114028802d01a648946cb8a81094a047c33e80d524be36e46338da7074619a47d38e231f560f743688fa881a71e543cb81df1501011602880310f2e034c91280450bf21264252848f0bf2119c3ad8a6114e629ac50a840f0ab6276c33488dd10a2108c1d083a31c7a2902022c0d3244a01443ad8031005a1e543cb804501ba12942c1885f0f1a047c11b801309da03541b28251183a468c4d2899d1356127c4a540dd8062011e3cb8a46808b034c9128051006200b43cb80470cfa126425286d7008a15842ae81211429011e52392250eb612943c6811f023a139427480c501aa497c06d8d9f024e011c5cf840717262d0c4ed866911a623744298e6d10a2116c0598775085203745d240479b3e15c41b880c70fd2433430e8e3f104a0ebc1c782810002317c0258c550746011c26d41279b3e1d6c5488b13160e2bf455a83710746276c33488d311ba214c736885101661dd42148b0d01bb19fc17a40d380621e5c0ef8a4680a300c43cb8d40806300c402880dd00a2066401892250ac200b43ca8571024e075c36d81f91a36062406984a51495034e2b08591051a13b4525858310be047c0728251018a)))) (q (q (q (ReplayFast.packedGroup 6 0x3abc82d82971fbd000e01e80d9243202c4377864f27f6000c045d3170ea500b6035814700d617e400e8047034e12ac1fe808b0126026c1e780130ede1e6411281dd215617bc1c181dd0a3a174c187835f0cf2012c16d84f7273a00b43a941a780d6051c112876f00d6011c0d88385002603c63cc81dd215644b42fc851d0ac200743d485d3099e0c3c1af84f109ee01841f080f10a92069c0ce844504f6102410c825913222034129820e84b3010404881e904f200aa078c5610ae206dc01e80f1101a07b42db800284970b34330905a844b01ac3b782250ede091e3cb8016846f339466d8cd50276337a112c5d10f3101ae03589d0834706b40d1824680d72924023806b026304c4101c9eb148a283c0b0c15b006104860888225217504461fb86c50841011e03c804680d7292400e856103a6005428c859107fa48949b9912d079e0484025876f0f32044427c9361099e238c71f806a824329243ad801d0ac2074c00a85190b220ff49129373225a0f3c20f804b02231dbc3cc8679022209c4660411182de124c1fa87a90b6a0c0409040798ede1cbc0b085f9289601e2069c5f90a3a158400e91411c7a42f41f9886523b501e60b081dd0a3a0444397876f217e1e6402b85ef0eca461403c876f0bde15e44fa808101a60cec66e416182c2038c0ef81110e5e1dbc3cc84a50cfa05240b080e302222dda0b0c161022204ba0b0c76f0ac215c40d186db035a162c2c6872f0f32044400e857914921d6c13b816126ca510485e84a90de20c043838385036247941ad840311c60af41948e3f0ece1964101921d08860294209839b246d080e397806c83630dc422a416180f20dc40a441118e5e006e3b78016802b066400a801b0f95005e0cc81d30ac200742b887990db6489408680150a3a058c0a38016821b06642b085710db6074c00e84a50f1a0a3427584ed01f60066128830d036e0be49c8401583321f2c00a800d0032017c28940c595e21e5c579406b8eb6276c0d8403586be10ec1798034809f20640818236805b0c04142401d805a007402783b900d603143c980091af2038c088910f170903161dc9333003a00b40358d4f03be158402782a50a360c2c10f8467092235746b4840f1aba48e42678c3b0cf22bc46b884d727e6080a05ccaf715ea2ba457583ad018901ae1dc933303be1584027801d005a30ec086867909ae02e43c99239099e0c2c2338491018a4fd4095806b1b0235d46a98d6d08be3582035d44900d6156409ac76b11a633fc678846d0ee233ca035cd771a2201ac6b240c595ee2bd45748ae715da092c57540b9803a30ec016804f0772043426b867903be158419a85710b361e64569816127ea0bfc0b6885f221e02e41578135018a1df411b8107103103160628264844f2dec5c3886d170104360ef821f0046146c086854483630ebc2ac8d1082c330ec19a84d70cf24fe40d88e9480d71a040358160841300041d7411182222bc20ebc47d088904461a08cc0817305d444c833d19a101a6545807f15e5013e00e802d19f20ee499981df01721e4c00e802d009e206c0348199031101a60ef881b001214b408881e70cbe096417e404f877202e43c9801d005a4ccc0ef80090ac215c461d816d0332160c8878013021a19e426b81e5009e35f457a8cd31aa6323c6b6868500d1013e0d880c50026217c02781d727f20bb48ea91a3131a263c4c584bd131107960db82f91bfe09f41eb41d79ae635446468d6b030a357a0b6c1df0a89044657980e31515043e0cc81d3059e075a027caf315da013c56440b9803a02e40168cf88173158400e802d02da07940e982a50e920c2c05c821d0626044408781ef03da09bc11340b9805a0794152816d0e92007418982d903a61584185844d0ae20d4c1ae82f7187602e4993838118d60c7c14240b9817230ec1fa84f105020822189c16d03ca06640e9856105f206da113c227124d0a96016879884cb0a946f383b08487090c6bf41e582da007401687990e8e07940ef81ab14b228241a98c3b0cc209920f2c16d005a1e641a9801d02da00b43cc83770ac20c2c2268c3b03ca0c4c0af8fa284cb27b452d8a59144e2904897855904c90dde016816d0f32007461d856106160c4c1a9835d05ee0be40f2815f036e3e8c33c864d09360b6c0f4431386a60e0a0f2c4d70cc207920b6c37702da0074016879903a6146c91e856106161bcc0cc836518760c4c1ed81b107ba07d408784d727f2241a1eeca5913a619849fc43138a3615c432c8679062607d42438a5b14b22904528875b0ab21a0429943db83a606642b08c3b07ae4d7c15883f486ef0e140b641e79abe038c5be41e5893629620b6c377046e161c00e802d0f321bdc27b84f103a6206411b85610ae230ec0b680ff147105b60cc81b705fe0c0c0b681e703ca1d4a1ebc1b705fe079a1bbc37703be0ee600e8a3882bf057c67f4377803a33fc00e8f8f28aa2d9a189c4b50a15057e1bb815e84b319e42a583030865057e6c18b58823f0da40af8030822f0be4178832c806319841668a3720c214ac890401d806200b400e81df04b21e6408f81170646008c08683128647077c08b804b26660c8c0cc818918920e76621886d187d0c8e0ef831283e721b459f411783be0c8c0118099021a077c24d80d5022e036c40d8661059a4ccc0f980e316d2) (ReplayFast.packedGroup 6 0x8e00d801103be005c2cd834900b6005c00d80110b36008c023801d0072077c0198ab5073a012a02dc0170b36004400d81df055600cc55940479632047458e4023802e166c00e801b0072004499981df0ac201c42b8821f01aa126c0118047001a026427284eb09da13ec155803f02820be417f82f1060609041e18057007a03042d4808f2752048c02d82b30cc2017c0718afd161a2a84307884280bf0104548405b9526038c58e4057877a10fa020c63b165640cc83c8ebb1fd61be41458b3e807b4e4497d859c80734ccc0ef8561007100ce00b87990036077c2b0801d0ae2066402780470efa19e4015c02b0226042c08181b7140a0bfc27883b48057160c00981990ac21e3414684ed04ea03ec05e80a90619004600e801b002e077c01980110f26146c877803d2666000c26786792406346c32f8d3123be343a008c033002e00ac01e801b2666158400e8011008219e402b851102aa0c6a02bc1df05ea4ccc15c81bd1891010699981df0ac201c410f80d50936008c40d809909f60034095803f02820f0c020815b02fa449c414820712fa023c5f540419726247c5d2808f08e218ec5958fb0802300ac01e80330036077c00b801d01c60d1c008867905ea3e5c17d84a91f7e1be45b74011868e4ccc0ef856101aa126c011881b001a04ac01f81411b8e04cc1e18b2f122e023a006c0d5237200442a4800d048100ae00e801b03be010488787930056160c0cc803d006605d49998047031202bc6288c5f185a315c0c28c54808f006c2c1801310be066499981df002e007406a849b23720a340e1900305f20404a0e4041803a006c0ef85830332005c00185610f320c2c0fa810b0206346c0db8a0502de04ac01e80330cbe005c00d81df0ac20c2c23387992666000c26782f90cf20aec19c9072807b005c001803d0f2634fa01ec0171a76007400b801b0f3200f400d80e3002e2dca01cc51102aa00e201ed33303be15840cc804f0b0600ac8878365002626fc6c88cc1119e14348df80e88067006c0ef80170006158400e8033007a1e4c28d830b21de044c6d4834d189500f66a0801d0006005c00d8033068e143c015801b01c64ccc0ef8017003a01c45ca8c4b0c160b340bc8395013220a45d391950cad00e640d831a806700cc6de87931b7d00ce0718bb500570d1c0ef856100e206640278365071e20a4893817b0c0204ac0ac81b701f60fd200dc01b0012274400d8793148e00740388033005627ac12682cd141d00ce01581d30ac2007400d8009002a0f3c0688793021e012c5208a490cc200cc4f082e1139d00ce33083248057005c522401b8006292a00bc7950f2e000c00d81dd0a3a1d9468d801d01a617e413f86d7094a015c00b90bf15060e0c0158db900ba2ec2015c5ef0056319c83e8d96805701744fb401b80361e543cb8003002e2de40718d428037000c3cb87950036005c4fb8a810f2a0e9200dc79500063512007cb95174e2e845da82cd024d000e3b78003001e08740ef8561003a1e6418581130216126c33c801b011a051c1af81e10b5216c40f781ed012e0194015401b8036003c001876f0ac2077c1858491093600e433c801d0226119c3cc84cf266600cc1c180410eb6011c01e8fa3083e1a6c61940478eb6092c12d40418006003c3b7856103be0c2c248801b03fa34f2019c01b001e000c3b7856103be0c2c248849b00720074081810b0f32146c391835301160e1433c8fa31d1a3b440198f30807b2ab45578077156500e63b78371017e2dac5b6807716ed003e001879700f2006c25285f90ede1e34999801d08b600e436686d902020b4c084800f070a09ec01e836302464c248368eb920d24064777805b20d500f622d8c49051e0bdc17793fc807301e400d879708b6000c252878d09da13a40ef85f90ede350433e93330ac200742b880410706018499d812104f6011c01e80fb047a08bc33f86c50d8e00e472b83350156048c1428085013e0bbc1314047a4064cec13d845b0ede046c02f8047007e06940a082ff0db600940f4893a80c31dbc00d8041070601e43cb845b000612943c684e503be17e46a0875b0cfa4ccc2b0801d0ae23dbc03080d50502367c03188e31cae38fc10480aa80c7312473582c118dd0186009845b0eb601c408d80db00c208dc73588e31cae38fc055833913b62c1a030c11b00be0044030803f2006050449d83c3011d018608d805f002200fc0a082ff07864cac0f4404180f2006c3cb845b000612943c684ed09d613a40ef85f90ede35043ad867d2666158400e8c1d00824cec09083852406045c3c5804701f608bc1d382e30cfe4c2c3ba8331066a395a023c45b0eb6046c0db80db0326152422e867f0eea23a445e81bf080e3e72020cc1d09da13ac3b78013008200f4066804727220094031876c80831dbc08d805f008206dc0ce80f8808f0bb41a780a300c60e141994011a37215241f380110481010617882f925fd00e63ba87770eb61c74662401b8006077c2b0801d00361dbc01c830b009e040c1588a04805b17e4081806680071dbc0358225008e00b42b8801d0ac214740ee879926e644c41c185ef0e8217e42e98147061e0d7c33c84f109ea13dc0308003036e15240ce808b00821ea4077846528520c9c0d0802a80830a3c995809105b60102045c3010115010605081830082)) (q (ReplayFast.packedGroup 6 0x77c4438581227e19e400c8c4b1876012c00e8c6318be197c1028322803b077c0258c4b227e1604443805d003a07cc00f401d83be012c62593370026226c2768173227e221c2b083f501fe0e7449b830c80330064001801103be44fc33c858109c6350200cc003002200640ef817308ce226c27d9337227e165c2c088870af2008c26b802b003a00ea015cd7501ce354c6b68d7b0aae0452011c003002200640ef8173227e19e444d84fb0b2e16046e180230cd20a4c16a82cd0226419a011c047068e34f407182cd02f1006699b8013113613b40ef8375004500265078009002e006451c401d8102089a00cca490cd2004433c85610006370c0078019233205cc11c86b71482119c52386f9211a0bec83d80b5068e275200cca490006370c00781d30032291c4e889eb11ee007200cc1ab03a6000c6e180110af21cbc522832100d900265078003002e00240078a491472158435b801900ba291a00cc6690ac2164c27d84ed02e6119c35b9199106202dc00c8a4113e6298453983a303320fd4207842b0bed00662b0859309f646644188a410df24f0c46e88d910d6222411a944513de099c5144009801e02dc0098003035a00ac28d80090b1e006412786df03da07c412b88ec805700ac1f28a468057074c4f5401b83fe404200bc00f0022006c2b086b7002e09ac2b086b7149e017453540178006004400b8b6b02e6124400985610b2613b41fa837501fe008c498830c80530b041f7401b83be005a00cc7df114a0bec17690d0801f003c28d8003113600640018dc313a10066001800f0a36158431a858f1496006451c8131149100660018831147205d4007801914921d6c20f8a248033146c001872306a601ec3aa8751014a1b7c180823113f5005e0088a3c801f003c0088003002e3504523913f03be19e467d8fc105ea0a4a00bc5610ae20eec31a81d3033213b428885190db60fd49af801701fe008c49d830c802f06640a18a6b14824b04530400f802e00440018579001e370c00c8887147201b42bf89ea8033000c6e180110af20064999913f03be01fc0c5814900b500660018dc3002215e451c801b00d9003e00b80110006312c524913f266e4ccc2bc80e300a2003c5de40178006005c01480030ae215841dd863503a6066436d84eb09da0fd401580ff003100ae0e9863509da425c1b28a4107a6292a014c011000615c42b0863503a6066462584ed0db6425c1fa935f00460594541402383a618d427683f50776158489f810701fe19e40ec830c802f074c8cc40118006370c00185951472274400880170006146c2c784870c6a08840098a4913d60076479820306ca0edc9c240178006004428d86350b1e121c1108a49009a2912008c9d1002229240018017148a0e1c18e4017893230845208a4713d6283c4788095002b0b0450d40118022000c31a84ed0332074c0e383650a22290427d83bb093200a400a90a71492005c50a834514f1005e1a386f9148a0d140218a0b058e0fba008c0110006005c00d8c21233212640d583791489006e00b8a41148e06445254017805e29fa008c0030776126400886350a22121c23382951491004600186350a22290453e8a79032229ea006c5890b090026390851b000606d417d87548007007400180110046003400b85f9094a044c085801b011a002428e81df028e174c1af8c3b0cf213dc04580648037008c008801d0006003400b85f9094a13ca00bd33303be158400b872f0d721e4c062830b092202e200bd33315ce2ba40ef857904762bcc027858306ca2bac1e080170f2a2bc457a83a91575005e2c18aeb15ee1c4c46a8af104ba03d2008c00d0006158400881df25d2087c06a8233120e13b428d830d00d100460068003002200244e94011803606e40088003001a1e6428d80170026274c85f814702be0e0c078401b801a000c00e802b0012006a015c0151515006e0088003003a1e644f685d100290046001800d093217e4569400d8006006c3c98023001a06e40b6400d801a006c3c9879500464ccc0088003003a00e401581e7044e2e12015c01b0f2a003433c80031876008c0ef8561003a15c40cc804f0efa00aa006c01b0f26008c0ef8003001a06e42a2400d8046035424d933303be206c00e8233001a00fc12084130a8e15841e182f1043e13b427584e500361e4c3ca8011000615c40a082f905fe0c0c02b82df007a16a40e1808f170e0cfc020401b80be1e642678023002215840ef805f06161244233801b000600cc61d944909ae04d202fc01b00464ccc0ef80030af21e5c252867d048e079c02d808119f5016e12180dd170d006e011933303be00440018561003a087c06a881b093608cc27484eb09da13ec28d800d0616044401f82f10786006c0718d7f1aa235cc6b584b10782050417c8439007a334200dc5610022008c0ef849b0616035410f84e90222146c40d933300060434a24801b171500ce2ac8104802f005c3a0402d8ece198467c4023800628e200dc56d170e2dec5c08b7f0a1e1c4c07e8291053212c41e081772501005e2438561034500562b081d3225a0052008ccfd0007004400d81df002e000c2b0801d00461e4c28d821d061643bc089867900b600cc0168ae5217e051c1c185ef03c2092c49f402d805a2b92019cb21138a00ca02dc21d1636270c019c14703c1) (ReplayFast.packedGroup 6 0x33c46798041249d019661d8cfd19f22d9c2aa86610b3e21ec71f876b04561fba031c669108a108a00dc05b009e006c390879100be32dc61d8bdf19de31cc03a81ff057e28e442f80df042233cc722901708de044c811401983a2006200dccfd196e155461d8cf917be25744b0866105960cf41d98cef0a3e28e442f806318e60b5c10886790035018e2b381990aea074406a8497061a079427884f5080211f2030c2f92011017e31582ac80bb4a547189334809f000c67b804f00ba016c02f805700c230ec67a8cfd15a62d9c67c855102b6167c330887910f621fc8668e3f115e00b43b586f10a6e1fbc2cc81bb19de11ec1538c7280af0d3c3958791056e42bc04f924b0e0a1c2401082eb00ad018638585150925017e02d805d009e0d3c183821b00461dbc0dc837d02de137c17982ef047e012c887899718760b64139935f02e207a41a5881d10420dea02ec00319ee016c31686310c0a30ec67e8cf918e633bc2aa86611419016e0058c3a80af003492240518ace1212027c01f19fa2b4c61d800b06ba133c67a804f0de21c14384805112ba1554316879105d64ce41ab83e30eb233bc3b4822911ba33c48858c1925c233ca028c509062e00b2027c5550e420d74223804b19de33e423d86610af621ec43f8e3f115e1dac3ac8c7305864cd4360867f0d0a18143c78cf30ea60dfc276807d1471013642f81990ace46e406a812b02820c34261802b09da13c41d0841504a6075a025c791056d008e001804b0e5e008c622404b8e5e008c6258c3b08fe2cec7338885105e30ec025910f141d012e61886391845012647082f904d1011e0ea81630a2e053c09c84c7053900a60018c448017002c6a080238016008c0148047028e063c3d88b7700de44ac470895306ca26ec1c68829198a2fb42278d0c808f00a4011800b008e141c02481d1221e012c16682c1195e2b144a6894318e200641518347050e3294654838f21c644ea025c00b004600a40238049221e07440cc850715c6331414381530ce204ac2a991b91a3101263398b76808f002c0018d3680870d94019c8cb0ce21544697402980162922011ccfd0017000c005803300460664014814702c6019c00b80db1a6a34b452388e1237201f46858d171a4611d433480b307460ad442a4029804600cc06880470016000c69a8ae11986142419c8be1110a20bc1ff838e8047010c02385550066002c0248023031e2dd45f582c9005244c464084fb06da19c2014cb7512fe25f40f58cc30ce20d5427e8193235634b2011c0490086011c2aa803300160d245ba859f10f638fc011802913b6035468b4049808e00cc18e4047801633ea021c003001634d2019c00b006607445234041a5ce0f42019c00b0066076c523403d800629da019c1ad0006078c014c00b19f600542aa8b7515c2056c2cf887910f6433471f80230ed6276c32c8d170b5a348c08c8c808047181c3f74015800634d2005c015001600cc0118163212e005c0a3819901a20d94014818f11c201f48dc803d008232f463d8be51a0a097c0cb40418a0e1be402093c3045223749f28d02808332ec5f182c907dd00f62938555000603dc28388dd11b2442c444857d25e611ac8d38cca8053008c019801502c6425c1b280d1002e002c2838a3914821be451280291435008e019800b002a051c01e805d0082063c0218023122624440448b6e8047017412485070aaa1be4011857d08ce011c46c8889288a1cd459286050c1a184466088a716b5011e9e1876716d619648dc80d50b5d010e00a8041006600f402e8147001644c4395816706a245849c88521030e2dbc046808300ba141c2aa86f900862374885886b0afa130402391570859011e10b89a31fca2452021d3c31226455c5b54041806604bc01ec0330a8628e2019c015039e002c00a81db00b227aa011c87d11121be4a228b568017005400180230066058c84b814701a20d9400580170076063c47088c50a4a32fc2648d288077000c52140178aca12ca005c163028e000c4c98995002e333400e818f11c204f40a68bf91a9a356c0058d6e8067008c001803b00062e0c03f8a5280470054001884c802b008c019803d008203442628e67110a20bc1ca838f002a0b041b28943157225046348169116a0c1463d404183a2399c442882f002a0d1c4e84015802a0e5201fc5550002003a01ec0330332008c001803d01a2122c56e8c7d12de25cc65f850f058210bc38b815d07de0e3437886f9104a34a440b81550fce171c130831509da012416e81c5025202c49e48a42807b00cc00181d1148500ce011803308fe399c442882f15122d241a384d08067008c0018033007701745b840338046000c0d681af00662dc401cc003010250b456e8c7d1a260d1c0ad82c1072a20ec412852b219a50dc08c86590912347a019c003005f2dc4001942d15ba058469940239472008c0cc910f03a200bc8dc812b02aa2b4c65b929b19e900be51c8023221e007c2aa85691cce21e443e8889224e2b4c65b8cf1213a05fc33486f10a4e04ac00790d70a5e032c67740239472008c00f402ba3460d84012402396ce01642a2401f800633da00ec00314a500660cc856701aa46e4186815123ce039406784150eae030a00bc6f10df245046b740118cc2003e42b8e6680130a6c6414003801e004400180170012))) (q (q (ReplayFast.packedGroup 6 0x73c9e240098a0e0d1c0044007800e006c0088cc10792311c02786e680231d6c00884cf06d630c40168cbc80231d6c2aa836b18620044661401b800a34fc00280070aaa31346638661059a002c572801b1a86133c2e88d310bde0fea00dc987130a155423f8bdb16f2343c9e58a4a8017142419c8009a2e22f82003c0050aaa30ec67f8cb719f219841d788d31cda447c6394005800e000c0028d36800f002c39080050036000c01480070f22133c4b789731a521f8456e8503001200845b88be702b60b241a1802f0b4e50b4011402f80062b745f3834302b632fc02f8369004700c468340098006133c694897312de1f8456e85030f2200a4390800917ce017c683807514861564001897312de037c00c8d1f0046344a004c00312e625bc3c8835d009618b400487df0e0a0c0c17984ed05d6475499c83eb0b0a14f4106802b1485001e00d80050016000c003802f15ba34cc5b88035197e01064269358806b047c014402f800e006c0028029000605d401740078016001400180070ba22b72003c0050006001c8878a42800f00140018c7d0016133c69485590a06006c0148d330cc20b344b8896d197e057419c842f27620e3437a86fb104a209c41488170c3a38fc400876b0eba00d45f382d703fe001c18883191a0e1c7c28f83cd102a22e402084c3263a4c2410983a1078900d600d80050052000c69982cd067210bc1c688270c3a19849d886f10016133c69485590a0625cc4b787210aea0d742238d07148607440268d1308ee0e8c15a40218d12008401a4023874611a41e0840f00c500365e58cab1932329c6508075027500261ae87092521001e30780750489001600d800b0e42133c00280070f22008c62589811a5e2ddc4c1800d09fa1f845f68ae305920d0c0ad8009071620a48938057030100d63c8872106ba18b400690af013d00c61c580752321008e3c884cf0e421554011835f0bf60e7c85786f118221d6403584fd0a0a3412011c03100462aac4818adb120a13f484c800d110a2a6441782c90ce20e541b2833508e5008e0ba850905ce167c442882f004600d424a892517a2248c1a98473178a00de1b28456806b2efc1628c228047008c4a8894f001900c6489891116762dbc3f08a8921322214417800d092a2c9a006c7e10f221c841ae8023009618b46088709249606343c2800c800f001400584cf0036001c6258d3d1a5e0b3427e8551001219c2003c0050016006c2aa84cf000e00dc027803116e634ac27e945b0ce100c62aa8007006e013c267872100a2014c0a3805b006a0d9433884d9006100d60b3803480b7047c2aa8cbd09fa1c34338405395b613f44ac867080a319842aa872116de2a2427e802d2132148c1af86710eb221ec43f83650f1e38fc457867f06b1013e16682c917d22b7c0c78a44806f15542848be110f6221443f8e3f105e22bc01b8671072a0cd4027945b16e5013e1b285550e4219843b587670eb21bc43c7867f0d761af4302847b0ea6147c2138b68806f0b341608c7e800f133c59d8c47188613f4029867106da308a002c00b099e1c8400d85d1000a1e4401b804f18962b8c6978c83198a14241b382c102ba0ce41c58007104e20a430e9127030201445f6805780be01d468640518f221c841ae804b215e1bc468683d90a6900ae0cc81d121d200aa027c555006e1744267804f00a22b1c56d8ab909fa0d9c22b40378f220d4c26f803705e6012a028c50917c2221441785550f220144338839506ca0cd419c8951129e11ca028c2c10592286c6348bc503a2052a027c057125e24ac618837d077d00160028d3d000a312c00d82cd001617442678ae31a5e4264442882f072a0ce4662910f1491001600d800b0ba2133c027910f148a006c00584cf0ba2013c1b9819906fa05bc0e6935f06a6137c17782f301a206b488782d90e4215d402d8a0f00ca00b412b820b0eb219e49108051000a06a202dc00b221e133c520404f809e330402d8397145e0ce48728d2a80b72b7c69583392641013e2aa8721009e016c5638c31197a31a42848661213200b4338887b110a1d641b28e3f105e1e3c3b38395058a19fc378833517a20174223847b1971016e2aa805b09fa4264338888506ce20bc55c83390729016e2aa8adb18f614241fc40579556308c621833908a1013e16382cd1845008e31680568017002c0118c488037013c00d8c3b001625744b087e0809f000c67b8cfd1876016c00d814706be013c67c85550cc22f7c16583b319de498c51c404f8036063c51c402d8aa2198442b90988037000c67b8ad31876002c00d802d009e1e4401b802100d21c24382872b06a642bc267895d19ea33bc5b384730fbe0bac1b284e922f60fac2a3806d252a119c23792e719e501b66398879219a031c51c80e1182e33ca035c55504d901a63c883530e560ba48039390805b30ec005801b009e01945b38cfd15a62f7c4ae896119f215542cf8661059621ec43f83b31c7e22bc677802d0ed6147c37887ef09260d9430287db04a90196005835306fa05bc1b9910f01a2137c4cb82db035a0bbc9af82570812227a01bc373006e398c0ab401b8006006c67b406181ae06da020c0611e35006e569805b0e42013c00d80650f22017c60885470ebe33f45b38cb717be25744b08cef0aaa056c19e8075212203ac51c846708de) (ReplayFast.packedGroup 6 0x4c0a384cf003e32fc4b9936111c638fc4ed8d131486498c24e819a8027000400480030081003e000801c80130024000803a80131d6c00080030012007c018841f197d00363ad8ab115de2b341848b02801300243ad8001000e00140018289006233dc622802f18fa0b040ad83ed004e0e44022867f1a3e20946898573219a1b2a004cc1d099e0d4c3918001000e000c2bb816f03a2217c84b83f5272243a403e83650026006401580250a7206cc005800905e60c04197843525ee0854731851f0e8a168493d81f70dc5002606d875b238200240068d071a3e127c689400b8c5a0b4c047804e80131d6c5858ac11606127c57d4001800a00040048b79001e002c23f8d428017002c00280010012003c2678c4d1a624264442882f1496076c0c7935917de331c2f78392801f00140048cfe801700240028ae5001200140008b790a12155467f8c4d08b23212004c00f0002002459d8e510de20dc4352800b18924504621909318624d640ed8a0e8013003c005875b0002001c00d837109060024172803503260b244ed8a1b028e076c0c791b917c5006e3ad801b16ea309c37886f922822dba00dc1470eb60d7c29184cf16de13f484c806b10f221ec3788e6d1c7e4d844ed8b5716d644c43f18493035a0f52007c00b0eb600045b3800f19f60164613804d22c2149a007c4cf19ea424c65b832b26b1002e005800f141d002e005801b001f00040058555000e1aa40078b3b06e208b472882e5006a0e3c1d785c9155614242cf83431cde21e438c871b078e0aa432082d1101624b4494888a801f0004005875b0aaa001c00280030012003c2848be110f221ec71f83af13b619645a48bfb06e20f1c172867f057a008c3cd84cb1a2d008e0038c7701aa12742b3803e801f002455c400b947230ec000855516ce2b4c2cf887b1c7e0ebc32c866919e203542b387b518e60e646794001800200145258001000a26144c3800b15ca01240cf80471a1e350c69886f9045204f468d400b800215540028509001e31340118cc700160b04642402382de029c01b8c84801f00040028cfe800300040078a0f0037286c004c36f00350006002800102c600b40ea85d10332051c025816b06a249740c39391004500060e8800f0eb61554002800900a2036c9af80ed0a122f8443c887b10a639b471f83af0002308c21e8c4080a324144818007000a002400c8ab901da2b5c1b784ad15b1003e3ad8a39000e00140288cb707021c740e8896112ba06640b481c9001e03b46398cf1025a33ca028c96112ba05bc03e80a718e600646798365095a33c2016c1d50059013e0fd8124809b00141c180030f36057c7d2404b82c60942010c167004100fe32c84430dca03043168441019100d6469813711b9006e16082e4801f05442b38060800f000c0038d37000e00140018d39000e000c69980030036001c0178029001e007c16687af1a69003e00380290cc2006c00180050f3a003c017875b013a007c1b88d290ab204fc3b5403180062b72017c00316e1006e003801b0ba2073c0b1801722560d940018d2907a634d2016c16322c212cc1c0853f21e1006e00380031a66003e001800719ee2b740078d350e260d1c1418c7c801f00a4330800319ee133c6948559075e234c73680f318f9001e00280071a8a003c0038c4b19fa34f41668b77017600461c88825045a4334736852b0a524d2a007c003000a1e7400380111b7e360462582cd00362c840e7800f00a9006e0038005002236046df8c4b059a2714284801b1b820d1c1ca882d221614c484c8201150636a46dd80871b31006e2848007000a00446c08dbf18960b342678dbb0aa212bc3384011800e34f4003801102ea17448958c4b19fa013c6a083650f4d00460028007189633f457182cd0a1200446a084af0f4d00460038cfd099e34bc2a884a10ce1003e0a381cf0332058c00180050f3a001c024807d23720eac3518479094e4222004c1d1140a0ac440c4007800a000c0038009001e1e74008802d006244ac1b2802e8023000c002879d000e003c0048011003600c605f802f8d4a34ea00dc16f1a7600bc35240118eb6155439184cf06a6004405f8cf905ca0514378875109f6147c5f08e6f10f221ec43e84e10e321c6c7368e3f224e1dd41d786410b922b7c5b9897512f234ac684848303820aa44458073032a02b40fc401186a6133c0b7801b002200be1b280a714890046391875b0aaa0b940a286f10ea213ec5f0887910f639b471f8775075e00440e884cd142500460b7801106ea30ac1508f68803715546b88c3b213221ec71f83af278e00460b783750001003e004875b000e0014001879d003600440e5802d005e003c59d847f1891003e3ad85550cc20b34007845b05c900be0e7806726be320401f8c22805b0d441f486f105e605141b2843a8047059c8958365004229041e98a46804343a4111915080371d6c2aa80110396006c2848be110f638fc1d786611845006e2aa8aab0cc200b40078adb099e2b82008c55518761984016800f19ea133c67d4009800a34fc0038555000a000c3ce8cff00121c8c2678353189a34c433082cd09fa0044572816707d20bcc3388365065900462aa909910f6221471f882f0ece081c3788bef0712166430287291a1d00262aa8c4d1a861984166847f17b600245bc8d0f15ca)) (q (ReplayFast.packedGroup 4 0x292400580090002312c00380050006076c006879b095e230a006c18f03b60d7c9ac92390bde0e0c4dd930900222cd45b2833716a9002e00480011896001c0028163039e005c00585d1053e010c895400b839e058c0a3804b06a230740c3925d27220082003c007001200340008c4b000a000c1c284af0016133c3cd8fa51a8201645bb400b8a12320c5bb8d2f0aa21162003c009001a0f240008cc5001200340008c4b000e001428484af001635041e58c82801712bc267803306a605bc3919391183a074442f822321d200ac012854f001626ec338400d80022b8a004ccfd000300240018005000234e2004c00300020014004800d001e34d414483d314861ec40ed891b123202245d4400f800200340038009000a000c00f801500520a2400785650f360e147d2802f035a00e2006c0030eb6000400681632256073c00b836500260f4c8f28c5b136226cc4718e3f13b6344409e8a40802700040048014801f000c01881911a5100360008009000a000c006800f007a11243ad800308062772007c00f001b06640028003001200040e8801f002a1c4c009848b04a2114c14884ed23ca2394444801902aa171c8dc86f10cda003200cc0031a51004e42f800302de3074224822307a634a42b2896f005500263ad8001000e000c004835f0052) (ReplayFast.packedGroup 0 0x600140008d36800b00040028d450002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28231 : (runProg 6 (evenMask 217) (s28231,get4 s28231 0) p28231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h29 h64 h78 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,Z7480,(R u1 Z3 1)⟩,⟨Z957,(R Z4791 u8 8),Z957,Z957⟩,⟨Z1884,(R Z5381 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z6673,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3762,Z7819,(R Z167 u8 8)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4902 u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R Z2074 u8 8),(R (R (R Z5539 u29 29) u87 87) u93 93),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2795,(R Z6917 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z385,Z4074,Z385,Z385⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5030,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 Z2245 43),(R (R Z5717 u29 29) u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2971 u26 26),(R Z7174 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4546 u29 29) u93 93) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z5271 u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5788 u96 96) u126 126),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3244,(R Z7346 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,Z7552,(R u65 Z30 65)⟩,⟨Z992,(R (R Z4823 u8 8) u87 87),Z992,Z992⟩,⟨Z1962,(R (R Z5419 u86 86) u87 87),Z1962,Z1962⟩,⟨Z2661,(R Z6769 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z190,Z3818,Z190,Z190⟩,⟨Z1152,Z4949,Z1152,Z1152⟩,⟨Z2093,(R Z5561 u87 87),Z2093,Z2093⟩,⟨(R Z2836 u87 87),Z6939,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z406,(R Z4260 u87 87),Z406,Z406⟩,⟨Z1394,(R Z5056 u126 126),Z1394,Z1394⟩,⟨(R u107 Z2277 107),(R (R Z5734 u29 29) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3031 107),Z7230,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4618,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,(R Z5290 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z5826 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7372 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,Z7624,(R u65 Z64 65)⟩,⟨Z1008,(R (R (R Z4853 u8 8) u29 29) u93 93),Z1008,Z1008⟩,⟨Z1992,(R (R (R Z5457 u29 29) u86 86) u93 93),Z1992,Z1992⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,(R Z4974 u87 87),Z1203,Z1203⟩,⟨Z2176,(R (R Z5659 u29 29) u93 93),Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z7036 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z4378 u29 29) u87 87) u93 93),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,(R Z5218 u86 86),Z1423,Z1423⟩,⟨(R u109 Z2320 109),(R (R (R Z5750 u29 29) u93 93) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,(R Z7307 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R Z749 u16 16),(R Z4716 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5321 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z5872 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3355,(R (R Z7394 u16 16) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z7674,(R u65 Z116 65)⟩,⟨Z1030,(R Z4873 u8 8),Z1030,Z1030⟩,⟨Z2046,(R Z5498 u86 86),Z2046,Z2046⟩,⟨Z2749,Z6857,Z2749,Z2749⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5009 u29 29) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2224 43),(R Z5691 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,Z7079,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4516 u29 29) u93 93) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1459,Z5254,Z1459,Z1459⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5766 u96 96) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),(R Z7327 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z821,(R Z4748 u8 8),Z821,Z821⟩,⟨Z1859,(R (R Z5364 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z6265 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3436,Z7429,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,Z7502,(R u1 Z14 1)⟩,⟨Z970,(R (R Z4797 u8 8) u126 126),Z970,Z970⟩,⟨Z1888,(R Z5388 u126 126),Z1888,Z1888⟩,⟨Z2642,Z6735,Z2642,Z2642⟩⟩,⟨⟨Z175,Z3767,(R Z7841 u64 64),Z175⟩,⟨Z1099,(R (R Z4926 u29 29) u93 93),Z1099,Z1099⟩,⟨Z2078,(R (R Z5545 u87 87) u96 96),Z2078,Z2078⟩,⟨Z2804,(R Z6921 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z391,Z4107,Z391,Z391⟩,⟨Z1361,(R Z5034 u126 126),Z1361,Z1361⟩,⟨(R u43 Z2249 43),(R (R Z5721 u29 29) u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2987 90),(R Z7178 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z613,(R Z4554 u96 96),Z613,Z613⟩,⟨Z1630,(R (R Z5275 u96 96) u126 126),Z1630,Z1630⟩,⟨Z2479,Z5798,Z2479,Z2479⟩,⟨Z3260,(R Z7350 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7570,(R u1 Z36 1)⟩,⟨Z996,(R Z4840 u8 8),Z996,Z996⟩,⟨Z1968,(R (R Z5426 u86 86) u87 87),Z1968,Z1968⟩,⟨Z2669,(R Z6775 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨Z1158,(R Z4954 u86 86),Z1158,Z1158⟩,⟨Z2097,(R (R Z5570 u87 87) u126 126),Z2097,Z2097⟩,⟨Z2840,Z6963,Z2840,Z2840⟩⟩,⟨⟨Z455,(R (R (R Z4325 u29 29) u86 86) u93 93),Z455,Z455⟩,⟨Z1407,(R Z5198 u96 96),Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R (R Z5738 u29 29) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7294 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4644 u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1755,Z5298,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z5837 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R Z7378 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,Z7636,(R u65 Z68 65)⟩,⟨Z1017,(R (R (R (R Z4857 u8 8) u29 29) u93 93) u126 126),Z1017,Z1017⟩,⟨Z1996,(R (R (R Z5461 u29 29) u86 86) u93 93),Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z6812,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3862,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1212,(R Z4992 u96 96),Z1212,Z1212⟩,⟨Z2201,(R Z5663 u96 96),Z2201,Z2201⟩,⟨Z2873,(R Z7055 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z498 78),(R Z4408 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,(R (R (R Z5224 u29 29) u87 87) u93 93),Z1433,Z1433⟩,⟨(R u109 Z2326 109),(R Z5754 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3096,(R Z7313 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z774,(R Z4734 u8 8),Z774,Z774⟩,⟨(R u107 Z1827 107),(R Z5331 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),Z6077,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7405,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7742,(R u65 Z127 65)⟩,⟨Z1034,(R Z4879 u8 8),Z1034,Z1034⟩,⟨Z2050,(R (R (R Z5521 u29 29) u87 87) u93 93),Z2050,Z2050⟩,⟨Z2754,Z6869,Z2754,Z2754⟩⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,⟨(R u90 Z1284 90),(R Z5013 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2228 107),(R Z5703 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z7099,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4529 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1578,(R (R Z5259 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5770 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7331 u16 16) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4770 u8 8) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R (R Z5369 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2575,(R Z6280 u16 16),Z2575,Z2575⟩,⟨Z3462,Z7447,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7508,(R u65 Z22 65)⟩,⟨(R Z983 u87 87),(R (R Z4805 u8 8) u86 86),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1918 109),Z5403,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,Z6745,Z2648,Z2648⟩⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨Z1107,Z4934,Z1107,Z1107⟩,⟨Z2084,(R (R Z5550 u87 87) u96 96),Z2084,Z2084⟩,⟨Z2815,(R Z6926 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z395,(R (R Z4210 u29 29) u93 93),Z395,Z395⟩,⟨Z1381,Z5043,Z1381,Z1381⟩,⟨(R u107 Z2269 107),(R (R Z5726 u29 29) u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3002 43),(R Z7184 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z617,(R Z4568 u96 96),Z617,Z617⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5281,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2483,Z5811,Z2483,Z2483⟩,⟨Z3295,(R Z7355 u16 16),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7576,(R u1 Z40 1)⟩,⟨Z1000,(R Z4845 u8 8),Z1000,Z1000⟩,⟨Z1976,(R (R (R Z5443 u29 29) u86 86) u93 93),Z1976,Z1976⟩,⟨Z2674,Z6781,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1162,(R Z4961 u86 86),Z1162,Z1162⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5584 u87 87) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z6975,Z2846,Z2846⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4338 u86 86),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,Z5204,Z1411,Z1411⟩,⟨(R u45 Z2308 45),(R (R Z5742 u29 29) u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,(R Z7299 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4674,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1772,Z5302,Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z5852 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,(R Z7383 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3677,Z7647,Z87⟩,⟨Z1021,(R (R Z4861 u8 8) u96 96),Z1021,Z1021⟩,⟨Z2018,(R Z5478 u86 86),Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z6823,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3868,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1224 u8 8),(R Z5000 u126 126),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2205,(R Z5669 u96 96),Z2205,Z2205⟩,⟨Z2877,(R Z7060 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4472 u29 29) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1442 90),(R Z5229 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2330 45),(R Z5758 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3101,(R Z7318 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z805 78),(R (R (R Z4740 u8 8) u29 29) u93 93),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1840,(R (R Z5352 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R Z6234 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,Z7413,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7748,Z141⟩,⟨Z1039,(R Z4883 u8 8),Z1039,Z1039⟩,⟨Z2055,(R (R Z5530 u87 87) u126 126),Z2055,Z2055⟩,⟨Z2772,(R Z6873 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z348,(R (R (R Z4005 u8 8) u29 29) u93 93),Z348,Z348⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5017 u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2234 107),(R (R (R Z5709 u29 29) u93 93) u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7136 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4535 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,(R (R Z5263 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5775 u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7336 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4780 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z5373 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,(R Z7452 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7523,(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R (R Z4814 u8 8) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1939,Z5411,Z1939,Z1939⟩,⟨Z2652,(R Z6765 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z186,Z3800,Z186,Z186⟩,⟨(R Z1116 u30 30),(R (R Z4941 u29 29) u93 93),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2089,(R Z5554 u87 87),Z2089,Z2089⟩,⟨Z2821,Z6933,Z2821,Z2821⟩⟩,⟨⟨Z402,Z4234,Z402,Z402⟩,⟨Z1385,(R Z5052 u126 126),Z1385,Z1385⟩,⟨(R u107 Z2273 107),(R (R (R Z5730 u29 29) u93 93) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3011 43),Z7195,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4578 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5285,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R Z5816 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7360 u16 16),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7612,(R u1 Z44 1)⟩,⟨Z1004,(R (R (R (R Z4849 u8 8) u29 29) u93 93) u96 96),Z1004,Z1004⟩,⟨Z1986,(R Z5451 u86 86),Z1986,Z1986⟩,⟨Z2678,Z6790,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,(R (R (R Z4968 u29 29) u87 87) u93 93),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5654 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),Z6993,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4356 u86 86),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,(R (R Z5208 u86 86) u87 87),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z5746 u29 29) u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3076,(R Z7303 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1779,(R Z5310 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z5861,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R Z7390 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7662,(R u1 Z92 1)⟩,⟨Z1026,(R (R (R Z4866 u8 8) u96 96) u126 126),Z1026,Z1026⟩,⟨Z2032,(R (R Z5492 u86 86) u126 126),Z2032,Z2032⟩,⟨Z2734,Z6842,Z2734,Z2734⟩⟩,⟨⟨(R Z296 u86 86),Z3876,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R Z5005 u29 29) u93 93),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2214 43),Z5679,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2881,Z7072,Z2881,Z2881⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨Z1449,(R Z5248 u96 96),Z1449,Z1449⟩,⟨(R u45 Z2335 45),(R Z5762 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,(R Z7322 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z812,(R Z4744 u8 8),Z812,Z812⟩,⟨Z1850,Z5360,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z6246 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3420,Z7420,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,Z7761,(R Z163 u8 8)⟩,⟨(R Z1068 u29 29),(R Z4898 u8 8),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2063,(R (R (R Z5535 u29 29) u87 87) u93 93),Z2063,Z2063⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z6901 u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4012 u8 8) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5023,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2241 107),(R (R (R Z5713 u29 29) u93 93) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,Z7158,Z2958,Z2958⟩⟩,⟨⟨Z579,(R (R Z4539 u29 29) u93 93),Z579,Z579⟩,⟨Z1592,(R (R Z5267 u29 29) u93 93),Z1592,Z1592⟩,⟨Z2435,(R Z5783 u96 96),Z2435,Z2435⟩,⟨Z3238,(R Z7340 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z908 u26 26),(R Z4787 u8 8),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1879,(R Z5377 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6338,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,Z7465,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7484,(R u1 Z7 1)⟩,⟨Z958,(R Z4793 u8 8),Z958,Z958⟩,⟨Z1885,Z5382,Z1885,Z1885⟩,⟨Z2626,Z6678,Z2626,Z2626⟩⟩,⟨⟨Z172,Z3763,Z7823,Z172⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4903 u8 8) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z2075 u8 8),(R (R (R (R Z5540 u29 29) u87 87) u93 93) u126 126),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2796,(R Z6918 u16 16),Z2796,Z2796⟩⟩,⟨⟨Z386,(R (R Z4078 u29 29) u93 93),Z386,Z386⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5031,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 Z2246 43),(R (R Z5718 u29 29) u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2972 u26 26),(R Z7175 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4548 u29 29) u93 93) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5272 u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5789,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3246,(R Z7347 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7556 u64 64),(R u65 Z32 65)⟩,⟨Z993,(R (R (R Z4824 u8 8) u87 87) u126 126),Z993,Z993⟩,⟨Z1964,(R (R (R (R Z5420 u29 29) u86 86) u87 87) u93 93),Z1964,Z1964⟩,⟨Z2662,(R Z6772 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z191,Z3821,Z191,Z191⟩,⟨Z1154,(R Z4950 u126 126),Z1154,Z1154⟩,⟨Z2094,(R Z5563 u87 87),Z2094,Z2094⟩,⟨(R Z2837 u87 87),Z6942,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4270 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5194 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2278 107),(R (R Z5735 u29 29) u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3035 107),Z7233,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4636,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1742,Z5291,Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z5831,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7373 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,Z7625,(R u65 Z65 65)⟩,⟨Z1009,(R (R (R Z4854 u8 8) u29 29) u93 93),Z1009,Z1009⟩,⟨Z1993,(R (R (R Z5458 u29 29) u86 86) u93 93),Z1993,Z1993⟩,⟨(R u49 Z2688 49),Z6803,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨Z1205,(R Z4976 u87 87),Z1205,Z1205⟩,⟨Z2177,(R (R Z5660 u29 29) u93 93),Z2177,Z2177⟩,⟨Z2867,(R Z7037 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4380 u29 29) u87 87) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,(R Z5219 u86 86),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R (R Z5751 u29 29) u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3089,(R Z7308 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z767,Z4718,Z767,Z767⟩,⟨(R u107 Z1815 107),(R Z5324 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7397 u16 16) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,Z7678,(R u65 Z117 65)⟩,⟨Z1031,(R (R Z4874 u8 8) u126 126),Z1031,Z1031⟩,⟨Z2047,(R Z5503 u86 86),Z2047,Z2047⟩,⟨Z2750,Z6858,Z2750,Z2750⟩⟩,⟨⟨(R Z323 u8 8),Z3882,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1278 u26 26),(R (R (R Z5010 u29 29) u93 93) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2225 43),Z5692,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,Z7083,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4520 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1464 u96 96),Z5255,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 Z2360 109),(R Z5767 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7328 u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z828 u96 96),(R (R Z4749 u8 8) u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1861,(R (R Z5365 u29 29) u93 93),Z1861,Z1861⟩,⟨(R u113 Z2556 113),(R Z6266 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3437,Z7430,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7504,(R u1 Z18 1)⟩,⟨Z971,(R (R (R Z4799 u8 8) u86 86) u87 87),Z971,Z971⟩,⟨Z1889,Z5389,Z1889,Z1889⟩,⟨Z2645,Z6740,Z2645,Z2645⟩⟩,⟨⟨Z176,Z3769,Z7843,Z176⟩,⟨Z1101,(R Z4927 u96 96),Z1101,Z1101⟩,⟨Z2079,(R (R Z5547 u87 87) u96 96),Z2079,Z2079⟩,⟨Z2807,(R Z6922 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z392,Z4110,Z392,Z392⟩,⟨Z1362,Z5037,Z1362,Z1362⟩,⟨(R u43 Z2250 43),(R (R Z5722 u29 29) u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2988 90),(R Z7181 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z614,(R Z4558 u96 96),Z614,Z614⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5276 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2480,(R Z5800 u126 126),Z2480,Z2480⟩,⟨Z3261,(R Z7351 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z7571,(R u1 Z37 1)⟩,⟨Z997,(R Z4841 u8 8),Z997,Z997⟩,⟨Z1969,(R (R Z5427 u86 86) u87 87),Z1969,Z1969⟩,⟨Z2671,(R Z6777 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1159,(R (R (R Z4955 u29 29) u86 86) u93 93),Z1159,Z1159⟩,⟨Z2098,(R Z5572 u87 87),Z2098,Z2098⟩,⟨Z2841,Z6967,Z2841,Z2841⟩⟩,⟨⟨Z459,(R (R (R Z4326 u29 29) u86 86) u93 93),Z459,Z459⟩,⟨Z1408,Z5199,Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R (R Z5739 u29 29) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z7295 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4662,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1756,Z5299,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z5839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,(R Z7379 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z7638,(R u65 Z69 65)⟩,⟨Z1018,(R (R (R Z4858 u8 8) u29 29) u93 93),Z1018,Z1018⟩,⟨Z2006,(R (R (R (R Z5462 u29 29) u86 86) u93 93) u126 126),Z2006,Z2006⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3863,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1214,Z4994,Z1214,Z1214⟩,⟨Z2202,(R Z5664 u96 96),Z2202,Z2202⟩,⟨Z2874,(R Z7056 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u90 Z499 90),(R Z4410 u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1435 u26 26),(R (R Z5225 u87 87) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2327 109),(R Z5755 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3098,(R Z7314 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z775,(R (R Z4736 u8 8) u86 86),Z775,Z775⟩,⟨(R u107 Z1828 107),(R Z5335 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z6110,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,Z7406,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,Z7744,(R u65 Z128 65)⟩,⟨Z1036,(R Z4880 u8 8),Z1036,Z1036⟩,⟨Z2051,(R (R Z5522 u87 87) u96 96),Z2051,Z2051⟩,⟨Z2755,Z6870,Z2755,Z2755⟩⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨(R Z1306 u93 93),(R Z5014 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2229 107),(R Z5705 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),Z7102,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4532 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1579,(R (R Z5260 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5771 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7332 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4773 u8 8) u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R (R Z5370 u29 29) u93 93),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z6286 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,Z7448,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z7509,(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R (R Z4809 u8 8) u86 86),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1924 109),Z5404,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2649,(R Z6748 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨Z1108,(R Z4935 u126 126),Z1108,Z1108⟩,⟨Z2085,(R Z5551 u87 87),Z2085,Z2085⟩,⟨Z2816,(R Z6927 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z398,(R (R Z4212 u29 29) u93 93),Z398,Z398⟩,⟨Z1382,Z5044,Z1382,Z1382⟩,⟨(R u107 Z2270 107),(R (R Z5727 u29 29) u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),(R Z7185 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,(R Z4570 u96 96),Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z5282,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2484,(R Z5812 u126 126),Z2484,Z2484⟩,⟨Z3296,(R Z7356 u16 16),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7592,(R u1 Z41 1)⟩,⟨Z1001,(R Z4846 u8 8),Z1001,Z1001⟩,⟨Z1981,(R Z5446 u86 86),Z1981,Z1981⟩,⟨Z2675,Z6785,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1163,(R Z4962 u86 86),Z1163,Z1163⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5585 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,Z6978,Z2852,Z2852⟩⟩,⟨⟨(R Z481 u14 14),(R Z4340 u86 86),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1412,Z5205,Z1412,Z1412⟩,⟨(R u45 Z2309 45),(R (R Z5743 u29 29) u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),(R Z7300 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4676,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1774,Z5307,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z5855 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R Z7384 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7648,Z88⟩,⟨Z1022,(R (R Z4863 u8 8) u96 96),Z1022,Z1022⟩,⟨Z2020,(R Z5484 u86 86),Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z6824,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3873,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1246,(R (R (R Z5002 u29 29) u93 93) u96 96),Z1246,Z1246⟩,⟨Z2206,(R (R Z5670 u96 96) u126 126),Z2206,Z2206⟩,⟨Z2878,(R Z7066 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z503 78),Z4478,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1443 90),(R Z5232 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2331 45),(R (R Z5759 u96 96) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,(R (R Z7319 u16 16) u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4741 u8 8) u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1841,(R Z5353 u96 96),Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R Z6236 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z7415,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z156,Z3719,Z7755,Z156⟩,⟨Z1041,(R Z4886 u8 8),Z1041,Z1041⟩,⟨Z2057,(R (R (R (R Z5532 u29 29) u87 87) u93 93) u96 96),Z2057,Z2057⟩,⟨(R Z2781 u126 126),Z6874,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4006 u8 8) u29 29) u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5018 u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2238 107),(R (R (R Z5710 u29 29) u93 93) u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,Z7149,Z2947,Z2947⟩⟩,⟨⟨Z559,(R (R Z4536 u29 29) u93 93),Z559,Z559⟩,⟨Z1589,(R (R Z5264 u29 29) u93 93),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5776 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7337 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4781 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R Z5374 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6302,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,Z7462,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,Z7526,(R u65 Z27 65)⟩,⟨Z989,(R (R (R (R Z4815 u8 8) u29 29) u87 87) u93 93),Z989,Z989⟩,⟨Z1943,Z5412,Z1943,Z1943⟩,⟨Z2653,(R Z6766 u16 16),Z2653,Z2653⟩⟩,⟨⟨Z187,Z3811,Z187,Z187⟩,⟨Z1149,(R Z4942 u96 96),Z1149,Z1149⟩,⟨Z2090,(R Z5556 u87 87),Z2090,Z2090⟩,⟨Z2827,Z6934,Z2827,Z2827⟩⟩,⟨⟨Z403,Z4236,Z403,Z403⟩,⟨Z1388,Z5053,Z1388,Z1388⟩,⟨(R u107 Z2274 107),(R (R Z5731 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3016 43),Z7203,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4582 u96 96) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5286,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z5819,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3313 u96 96) u126 126),(R (R Z7361 u16 16) u64 64),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7613,(R u1 Z45 1)⟩,⟨Z1005,(R (R (R Z4850 u8 8) u29 29) u93 93),Z1005,Z1005⟩,⟨Z1988,(R (R (R (R Z5454 u29 29) u86 86) u93 93) u96 96),Z1988,Z1988⟩,⟨Z2679,(R Z6792 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z4969 u87 87) u96 96),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5655 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),Z6996,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4358 u86 86),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(R (R (R Z5211 u29 29) u86 86) u93 93),Z1420,Z1420⟩,⟨(R u109 Z2315 109),(R (R Z5747 u29 29) u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),(R Z7304 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4706,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,Z5311,Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z5862 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,(R (R Z7391 u16 16) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,Z7663,(R u1 Z100 1)⟩,⟨Z1027,(R (R Z4867 u8 8) u96 96),Z1027,Z1027⟩,⟨Z2041,(R Z5494 u86 86),Z2041,Z2041⟩,⟨Z2736,Z6843,Z2736,Z2736⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R Z5006 u29 29) u93 93),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u43 Z2221 43),Z5684,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2883,Z7074,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4513 u29 29) u93 93) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1453 90),Z5249,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2337 45),(R Z5763 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3108 45),(R Z7324 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4745 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1853,(R Z5361 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6248 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,Z7421,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3759,(R Z7765 u64 64),(R Z164 u8 8)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z4899 u8 8) u126 126),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2066,(R (R (R Z5536 u29 29) u87 87) u93 93),Z2066,Z2066⟩,⟨(R (R Z2785 u86 86) u126 126),Z6902,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z380,(R Z4032 u8 8),Z380,Z380⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5024,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2242,(R (R (R Z5714 u29 29) u93 93) u96 96),Z2242,Z2242⟩,⟨Z2963,Z7163,Z2963,Z2963⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4540 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1595 u29 29),(R Z5268 u96 96),(R Z1595 u29 29),(R Z1595 u29 29)⟩,⟨(R Z2456 u64 64),(R (R Z5784 u96 96) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3239,(R Z7341 u16 16),Z3239,Z3239⟩⟩,⟨⟨(R u90 Z923 90),(R (R (R Z4788 u8 8) u29 29) u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1880,(R Z5378 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2613 113),Z6474,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,Z7469,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R Z7488 u64 64),(R u1 Z8 1)⟩,⟨Z959,(R Z4795 u8 8),Z959,Z959⟩,⟨Z1886,Z5384,Z1886,Z1886⟩,⟨Z2628,(R Z6715 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z173,Z3764,(R Z7829 u64 64),Z173⟩,⟨Z1096,(R Z4922 u86 86),Z1096,Z1096⟩,⟨Z2076,(R (R (R Z5541 u29 29) u87 87) u93 93),Z2076,Z2076⟩,⟨Z2797,(R Z6919 u16 16),Z2797,Z2797⟩⟩,⟨⟨Z387,(R (R Z4080 u29 29) u93 93),Z387,Z387⟩,⟨(R u90 Z1357 90),Z5032,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2247 43),(R (R Z5719 u29 29) u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2976 90),(R Z7176 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z599,(R (R Z4550 u29 29) u93 93),Z599,Z599⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z5273 u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨Z2475,Z5792,Z2475,Z2475⟩,⟨Z3252,(R Z7348 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7558,(R u65 Z34 65)⟩,⟨Z994,(R (R (R Z4838 u8 8) u29 29) u93 93),Z994,Z994⟩,⟨Z1965,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1965,Z1965⟩,⟨Z2665,(R Z6773 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z192,Z3823,Z192,Z192⟩,⟨Z1155,Z4951,Z1155,Z1155⟩,⟨Z2095,(R (R Z5564 u87 87) u126 126),Z2095,Z2095⟩,⟨(R Z2838 u87 87),Z6959,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4272 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5196,Z1397,Z1397⟩,⟨Z2294,(R (R (R Z5736 u29 29) u93 93) u126 126),Z2294,Z2294⟩,⟨(R u107 Z3037 107),Z7234,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4638,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1745,Z5295,Z1745,Z1745⟩,⟨(R u113 Z2508 113),(R Z5833 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7376 u16 16) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,Z7628,(R u65 Z66 65)⟩,⟨Z1014,(R (R (R Z4855 u8 8) u29 29) u93 93),Z1014,Z1014⟩,⟨Z1994,(R (R (R Z5459 u29 29) u86 86) u93 93),Z1994,Z1994⟩,⟨(R u49 Z2694 49),(R Z6805 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1206,(R (R Z4977 u87 87) u126 126),Z1206,Z1206⟩,⟨Z2178,(R (R (R Z5661 u29 29) u93 93) u126 126),Z2178,Z2178⟩,⟨Z2868,(R Z7053 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),(R Z4388 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,(R (R Z5220 u86 86) u126 126),Z1431,Z1431⟩,⟨(R u109 Z2324 109),(R (R (R Z5752 u29 29) u93 93) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3090,(R Z7309 u16 16),Z3090,Z3090⟩⟩,⟨⟨Z772,(R Z4730 u126 126),Z772,Z772⟩,⟨(R u107 Z1818 107),(R (R (R Z5329 u29 29) u87 87) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z6007,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,Z7399,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7683,(R u65 Z118 65)⟩,⟨Z1032,(R Z4875 u8 8),Z1032,Z1032⟩,⟨Z2048,(R (R Z5504 u86 86) u126 126),Z2048,Z2048⟩,⟨Z2752,Z6860,Z2752,Z2752⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5011 u29 29) u93 93),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2226 107),Z5695,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,Z7087,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4524 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R Z5256 u126 126),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5768 u96 96),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3179 u64 64),(R Z7329 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4750 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R (R Z5367 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z6268 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3439,Z7432,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7505,(R u65 Z19 65)⟩,⟨Z972,(R (R Z4801 u8 8) u86 86),Z972,Z972⟩,⟨Z1890,Z5393,Z1890,Z1890⟩,⟨Z2646,Z6742,Z2646,Z2646⟩⟩,⟨⟨Z178,Z3773,(R Z7851 u64 64),Z178⟩,⟨Z1102,Z4928,Z1102,Z1102⟩,⟨Z2080,(R (R Z5548 u87 87) u96 96),Z2080,Z2080⟩,⟨Z2809,(R Z6924 u16 16),Z2809,Z2809⟩⟩,⟨⟨Z393,Z4111,Z393,Z393⟩,⟨Z1365,Z5039,Z1365,Z1365⟩,⟨(R u43 Z2251 43),(R (R (R Z5723 u29 29) u93 93) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2992 90),(R Z7182 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z615,(R Z4562 u96 96),Z615,Z615⟩,⟨(R (R Z1647 u30 30) u64 64),Z5277,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2481,Z5802,Z2481,Z2481⟩,⟨Z3262,(R (R Z7352 u16 16) u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7573,(R u1 Z38 1)⟩,⟨Z998,(R Z4842 u8 8),Z998,Z998⟩,⟨Z1973,(R (R Z5428 u86 86) u87 87),Z1973,Z1973⟩,⟨Z2672,(R (R Z6778 u16 16) u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,(R Z4958 u86 86),Z1160,Z1160⟩,⟨Z2100,(R Z5574 u87 87),Z2100,Z2100⟩,⟨Z2843,Z6972,Z2843,Z2843⟩⟩,⟨⟨Z463,(R (R (R Z4327 u29 29) u86 86) u93 93),Z463,Z463⟩,⟨Z1409,Z5200,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R (R Z5740 u29 29) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,(R Z7296 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4666 u126 126),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1768,Z5300,Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z5848 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,(R Z7381 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,Z7639,(R u65 Z70 65)⟩,⟨Z1019,(R (R Z4859 u8 8) u96 96),Z1019,Z1019⟩,⟨Z2015,(R (R (R Z5463 u29 29) u86 86) u93 93),Z2015,Z2015⟩,⟨(R u113 Z2714 113),Z6815,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3864,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1216,Z4997,Z1216,Z1216⟩,⟨Z2203,(R Z5667 u96 96),Z2203,Z2203⟩,⟨Z2875,(R Z7057 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z500,(R (R Z4414 u87 87) u126 126),Z500,Z500⟩,⟨(R Z1437 u26 26),(R Z5226 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2328 109),(R Z5756 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,(R Z7315 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z776,(R (R Z4737 u8 8) u87 87),Z776,Z776⟩,⟨Z1833,(R Z5336 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6170 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3380,Z7408,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,Z7745,(R u65 Z130 65)⟩,⟨Z1037,(R (R Z4881 u8 8) u126 126),Z1037,Z1037⟩,⟨Z2052,(R Z5527 u87 87),Z2052,Z2052⟩,⟨Z2757,Z6871,Z2757,Z2757⟩⟩,⟨⟨Z335,(R (R Z3990 u8 8) u86 86),Z335,Z335⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5015 u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2230 107),(R Z5707 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z7120,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4533 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1580,(R (R Z5261 u29 29) u93 93),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5772 u96 96) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7333 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4774 u8 8) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R (R (R Z5371 u29 29) u93 93) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2577 49),(R Z6288 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3465,Z7449,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,Z7510,(R u65 Z24 65)⟩,⟨(R Z985 u87 87),(R (R Z4810 u8 8) u86 86),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1925 109),Z5405,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,Z6758,Z2650,Z2650⟩⟩,⟨⟨Z184,Z3797,Z184,Z184⟩,⟨Z1111,Z4936,Z1111,Z1111⟩,⟨Z2086,(R Z5552 u87 87),Z2086,Z2086⟩,⟨Z2818,(R Z6928 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z400,Z4220,Z400,Z400⟩,⟨Z1383,(R Z5045 u126 126),Z1383,Z1383⟩,⟨(R u107 Z2271 107),(R (R Z5728 u29 29) u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3007 43),(R Z7186 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4572 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5283 u126 126),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2485,(R Z5814 u126 126),Z2485,Z2485⟩,⟨Z3298,(R Z7357 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7593,(R u1 Z42 1)⟩,⟨Z1002,(R (R Z4847 u8 8) u126 126),Z1002,Z1002⟩,⟨Z1982,(R Z5449 u86 86),Z1982,Z1982⟩,⟨Z2676,Z6787,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R Z4963 u86 86),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5586 u87 87) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z6979,Z2853,Z2853⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4346 u86 86),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1413,(R Z5206 u126 126),Z1413,Z1413⟩,⟨(R u45 Z2310 45),(R (R Z5744 u29 29) u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),(R Z7301 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4680,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1775,(R Z5308 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z5858 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R Z7386 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R Z7651 u64 64),(R u1 Z89 1)⟩,⟨Z1024,(R (R Z4864 u8 8) u96 96),Z1024,Z1024⟩,⟨Z2022,(R Z5485 u86 86),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z6828 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3874,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R Z5003 u29 29) u93 93),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2212 43),Z5677,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,Z7068,Z2879,Z2879⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4480,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1447,(R (R Z5233 u87 87) u126 126),Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R Z5760 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3103,(R Z7320 u16 16),Z3103,Z3103⟩⟩,⟨⟨Z808,(R Z4742 u8 8),Z808,Z808⟩,⟨Z1847,Z5357,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z6242 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z7417,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3722,(R Z7758 u64 64),Z161⟩,⟨(R Z1064 u29 29),(R (R Z4887 u8 8) u126 126),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2060,(R (R (R Z5533 u29 29) u87 87) u93 93),Z2060,Z2060⟩,⟨(R (R Z2782 u86 86) u126 126),Z6875,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4007 u8 8) u29 29) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1342 90),(R (R Z5019 u96 96) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2239 107),(R (R (R Z5711 u29 29) u93 93) u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R Z7151 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z565,(R (R Z4537 u29 29) u93 93),Z565,Z565⟩,⟨Z1590,(R (R Z5265 u29 29) u93 93),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5777 u96 96) u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7338 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4782 u8 8) u126 126),Z883,Z883⟩,⟨Z1877,(R Z5375 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2602 113),Z6325,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,Z7463,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,Z7546,(R u65 Z28 65)⟩,⟨Z990,(R (R Z4818 u8 8) u87 87),Z990,Z990⟩,⟨Z1955,(R Z5413 u126 126),Z1955,Z1955⟩,⟨Z2654,(R Z6767 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,⟨Z1150,Z4943,Z1150,Z1150⟩,⟨Z2091,(R (R Z5557 u87 87) u126 126),Z2091,Z2091⟩,⟨Z2830,Z6936,Z2830,Z2830⟩⟩,⟨⟨Z404,Z4240,Z404,Z404⟩,⟨Z1391,(R Z5054 u126 126),Z1391,Z1391⟩,⟨(R u107 Z2275 107),(R (R Z5732 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),Z7215,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4610,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5288,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z5824,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7370 u16 16),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7618,(R u65 Z62 65)⟩,⟨Z1006,(R (R (R Z4851 u8 8) u29 29) u93 93),Z1006,Z1006⟩,⟨Z1990,(R (R (R Z5455 u29 29) u86 86) u93 93),Z1990,Z1990⟩,⟨Z2680,Z6794,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,(R Z4970 u87 87),Z1201,Z1201⟩,⟨Z2155,(R (R Z5657 u29 29) u93 93),Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z6997,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4364 u86 86) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,(R Z5214 u86 86),Z1421,Z1421⟩,⟨(R u109 Z2316 109),(R (R (R Z5748 u29 29) u93 93) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),(R Z7305 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4708,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R Z5312 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z5869 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R Z7392 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,Z7664,(R u1 Z101 1)⟩,⟨Z1028,(R Z4869 u8 8),Z1028,Z1028⟩,⟨Z2043,(R Z5495 u86 86),Z2043,Z2043⟩,⟨Z2742,Z6845,Z2742,Z2742⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨Z1254,(R (R Z5007 u29 29) u93 93),Z1254,Z1254⟩,⟨(R u43 Z2222 43),(R Z5685 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,Z7076,Z2884,Z2884⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4514 u29 29) u93 93) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1454 90),Z5250,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2356 109),(R Z5764 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3113 45),(R Z7325 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4746 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1856,Z5362,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z6250 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,Z7424,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3760,Z7799,Z165⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4900 u8 8),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2070,(R (R (R Z5537 u29 29) u87 87) u93 93),Z2070,Z2070⟩,⟨(R (R Z2786 u86 86) u126 126),Z6905,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z382,(R Z4040 u8 8),Z382,Z382⟩,⟨(R u90 Z1348 90),Z5026,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2243 43),(R (R (R (R Z5715 u29 29) u93 93) u96 96) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2968 u26 26),Z7165,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4542 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1617,(R Z5269 u96 96),Z1617,Z1617⟩,⟨(R Z2457 u16 16),(R (R Z5786 u96 96) u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3241,(R (R Z7342 u16 16) u64 64),Z3241,Z3241⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4789 u8 8) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1882,(R Z5379 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z6545,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,Z7474,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7489,(R u1 Z9 1)⟩,⟨Z960,(R Z4796 u8 8),Z960,Z960⟩,⟨Z1887,Z5387,Z1887,Z1887⟩,⟨Z2636,Z6725,Z2636,Z2636⟩⟩,⟨⟨Z174,Z3765,Z7833,Z174⟩,⟨Z1098,(R Z4923 u87 87),Z1098,Z1098⟩,⟨Z2077,(R (R Z5542 u87 87) u96 96),Z2077,Z2077⟩,⟨Z2801,(R Z6920 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z389,(R Z4082 u96 96),Z389,Z389⟩,⟨Z1360,Z5033,Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R (R Z5720 u29 29) u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2982 90),(R Z7177 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z612,(R (R Z4552 u29 29) u93 93),Z612,Z612⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5274 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2478,(R Z5794 u126 126),Z2478,Z2478⟩,⟨Z3258,(R Z7349 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7568,Z35⟩,⟨Z995,(R (R Z4839 u8 8) u96 96),Z995,Z995⟩,⟨Z1967,(R (R Z5423 u86 86) u87 87),Z1967,Z1967⟩,⟨Z2668,(R Z6774 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z193,Z3825,Z193,Z193⟩,⟨Z1156,(R (R Z4952 u86 86) u87 87),Z1156,Z1156⟩,⟨Z2096,(R Z5567 u87 87),Z2096,Z2096⟩,⟨(R Z2839 u87 87),Z6961,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4274 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5197 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u45 Z2299 45),(R (R Z5737 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z7293 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4642 u126 126),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1754,(R Z5296 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z5836,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z7377 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R Z7632 u64 64),(R u65 Z67 65)⟩,⟨Z1016,(R (R (R Z4856 u8 8) u29 29) u93 93),Z1016,Z1016⟩,⟨Z1995,(R (R (R Z5460 u29 29) u86 86) u93 93),Z1995,Z1995⟩,⟨(R u113 Z2708 113),Z6810,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3861,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1210,(R (R Z4991 u29 29) u93 93),Z1210,Z1210⟩,⟨Z2195,(R (R Z5662 u29 29) u93 93),Z2195,Z2195⟩,⟨Z2871,(R Z7054 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4392 u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,(R Z5221 u86 86),Z1432,Z1432⟩,⟨(R u109 Z2325 109),(R Z5753 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3091,(R Z7310 u16 16),Z3091,Z3091⟩⟩,⟨⟨Z773,(R Z4732 u126 126),Z773,Z773⟩,⟨(R u107 Z1819 107),(R (R Z5330 u87 87) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z6008,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,Z7401,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R Z7684 u64 64),(R u65 Z126 65)⟩,⟨Z1033,(R Z4878 u8 8),Z1033,Z1033⟩,⟨Z2049,(R Z5507 u86 86),Z2049,Z2049⟩,⟨Z2753,Z6863,Z2753,Z2753⟩⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨(R u90 Z1283 90),(R Z5012 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2227 107),Z5697,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2890,Z7092,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4528 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1577,(R (R (R Z5258 u29 29) u93 93) u96 96),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5769 u96 96),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7330 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4768 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R (R Z5368 u29 29) u93 93),Z1863,Z1863⟩,⟨(R u113 Z2558 113),(R Z6278 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,(R Z7433 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,Z7507,(R u65 Z20 65)⟩,⟨Z982,(R (R (R (R Z4802 u8 8) u29 29) u86 86) u93 93),Z982,Z982⟩,⟨(R u45 Z1892 45),(R Z5395 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z6743,Z2647,Z2647⟩⟩,⟨⟨Z179,Z3774,Z179,Z179⟩,⟨Z1105,Z4933,Z1105,Z1105⟩,⟨Z2083,(R (R (R Z5549 u87 87) u96 96) u126 126),Z2083,Z2083⟩,⟨Z2810,(R Z6925 u16 16),Z2810,Z2810⟩⟩,⟨⟨Z394,(R Z4115 u126 126),Z394,Z394⟩,⟨Z1371,(R Z5040 u126 126),Z1371,Z1371⟩,⟨(R u43 Z2252 43),(R (R Z5724 u29 29) u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2993 u126 126),(R Z7183 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z616,(R Z4566 u96 96),Z616,Z616⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5279,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2482,Z5803,Z2482,Z2482⟩,⟨Z3263,(R Z7354 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7574,(R u1 Z39 1)⟩,⟨Z999,(R Z4844 u8 8),Z999,Z999⟩,⟨Z1975,(R (R Z5430 u86 86) u87 87),Z1975,Z1975⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,(R Z4959 u86 86),Z1161,Z1161⟩,⟨Z2101,(R (R Z5582 u87 87) u126 126),Z2101,Z2101⟩,⟨Z2844,Z6974,Z2844,Z2844⟩⟩,⟨⟨Z474,(R (R (R Z4328 u29 29) u86 86) u93 93),Z474,Z474⟩,⟨Z1410,Z5202,Z1410,Z1410⟩,⟨(R u45 Z2307 45),(R (R (R Z5741 u29 29) u93 93) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3052,(R Z7297 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4670,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1770,(R Z5301 u126 126),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z5850 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R Z7382 u16 16) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7641,(R u65 Z71 65)⟩,⟨Z1020,(R (R Z4860 u8 8) u96 96),Z1020,Z1020⟩,⟨Z2017,(R Z5477 u86 86),Z2017,Z2017⟩,⟨(R u113 Z2718 113),Z6821,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1219,Z4999,Z1219,Z1219⟩,⟨Z2204,(R Z5668 u96 96),Z2204,Z2204⟩,⟨Z2876,(R Z7058 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4470 u29 29) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1441 90),(R Z5228 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2329,(R Z5757 u96 96),Z2329,Z2329⟩,⟨Z3100,(R Z7316 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z804 78),(R Z4739 u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1837,(R (R Z5338 u87 87) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z6172 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,Z7411,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7747 u64 64),Z139⟩,⟨Z1038,(R Z4882 u8 8),Z1038,Z1038⟩,⟨Z2054,(R Z5529 u87 87),Z2054,Z2054⟩,⟨Z2763,Z6872,Z2763,Z2763⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z3996 u8 8) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5016 u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2232 107),(R (R (R Z5708 u29 29) u93 93) u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,Z7129,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4534 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1581,(R (R Z5262 u29 29) u93 93),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5774 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R Z7335 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R (R Z5372 u29 29) u93 93),Z1870,Z1870⟩,⟨(R u49 Z2578 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3467,Z7450,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7511 u64 64),(R u65 Z25 65)⟩,⟨Z986,(R (R (R Z4811 u8 8) u86 86) u126 126),Z986,Z986⟩,⟨(R u109 Z1931 109),(R Z5410 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,(R Z6764 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z185,Z3799,Z185,Z185⟩,⟨Z1114,Z4940,Z1114,Z1114⟩,⟨Z2088,(R Z5553 u87 87),Z2088,Z2088⟩,⟨Z2819,(R Z6930 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z401,Z4230,Z401,Z401⟩,⟨Z1384,Z5051,Z1384,Z1384⟩,⟨(R u107 Z2272 107),(R (R Z5729 u29 29) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3009 43),(R (R Z7187 u16 16) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4576 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5284,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2486,Z5815,Z2486,Z2486⟩,⟨Z3307,(R Z7358 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7608,(R u1 Z43 1)⟩,⟨Z1003,(R Z4848 u8 8),Z1003,Z1003⟩,⟨Z1985,(R Z5450 u86 86),Z1985,Z1985⟩,⟨Z2677,Z6788,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,(R Z4965 u86 86),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5653 u29 29) u93 93) u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,Z6980,Z2856,Z2856⟩⟩,⟨⟨(R Z483 u26 26),(R Z4354 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,Z5207,Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R (R (R Z5745 u29 29) u93 93) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),(R Z7302 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z719 78),Z4690,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1778,Z5309,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z5860 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R Z7388 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z7660,(R u1 Z91 1)⟩,⟨Z1025,(R (R Z4865 u8 8) u96 96),Z1025,Z1025⟩,⟨Z2025,(R Z5491 u86 86),Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z6833,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3875,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R Z5004 u29 29) u93 93),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2213 43),(R Z5678 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,Z7069,Z2880,Z2880⟩⟩,⟨⟨(R u90 Z505 90),Z4498,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1448,(R (R Z5247 u29 29) u93 93),Z1448,Z1448⟩,⟨(R u45 Z2334 45),(R Z5761 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3104,(R Z7321 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z810,(R Z4743 u8 8),Z810,Z810⟩,⟨Z1849,Z5358,Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z6244 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3418,Z7419,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,Z7760,(R Z162 u8 8)⟩,⟨Z1065,(R Z4895 u8 8),Z1065,Z1065⟩,⟨Z2061,(R (R (R Z5534 u29 29) u87 87) u93 93),Z2061,Z2061⟩,⟨(R Z2783 u86 86),Z6876,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4008 u8 8) u29 29) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5020 u96 96),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2240 107),(R (R (R Z5712 u29 29) u93 93) u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2957,Z7153,Z2957,Z2957⟩⟩,⟨⟨Z568,(R (R Z4538 u29 29) u93 93),Z568,Z568⟩,⟨Z1591,(R (R (R Z5266 u29 29) u93 93) u126 126),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5778 u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7339 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4783 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1878,(R Z5376 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2603 113),Z6326,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,Z7464,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,Z7549,(R u65 Z29 65)⟩,⟨Z991,(R (R Z4822 u8 8) u87 87),Z991,Z991⟩,⟨Z1956,(R Z5415 u126 126),Z1956,Z1956⟩,⟨Z2659,(R Z6768 u16 16),Z2659,Z2659⟩⟩,⟨⟨Z189,Z3817,Z189,Z189⟩,⟨Z1151,Z4946,Z1151,Z1151⟩,⟨Z2092,(R Z5558 u87 87),Z2092,Z2092⟩,⟨(R Z2835 u87 87),Z6938,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z405,Z4242,Z405,Z405⟩,⟨Z1393,Z5055,Z1393,Z1393⟩,⟨(R u107 Z2276 107),(R (R Z5733 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3019 43),Z7227,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4614 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5289,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z5825,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7371 u16 16),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,Z7623,(R u65 Z63 65)⟩,⟨Z1007,(R (R (R Z4852 u8 8) u29 29) u93 93),Z1007,Z1007⟩,⟨Z1991,(R (R (R Z5456 u29 29) u86 86) u93 93),Z1991,Z1991⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1202,(R Z4971 u87 87),Z1202,Z1202⟩,⟨Z2175,(R (R Z5658 u29 29) u93 93),Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z7012,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4366 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1422,(R Z5216 u86 86),Z1422,Z1422⟩,⟨(R u109 Z2317 109),(R (R Z5749 u29 29) u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,(R (R Z7306 u16 16) u64 64),Z3080,Z3080⟩⟩,⟨⟨(R Z748 u16 16),Z4710,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,(R (R (R Z5316 u29 29) u86 86) u93 93),Z1782,Z1782⟩,⟨Z2522,(R Z5871 u126 126),Z2522,Z2522⟩,⟨Z3352,(R Z7393 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7665,(R u65 Z115 65)⟩,⟨Z1029,(R Z4872 u8 8),Z1029,Z1029⟩,⟨Z2044,(R Z5496 u86 86),Z2044,Z2044⟩,⟨Z2748,(R Z6847 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z318,Z3880,Z318,Z318⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5008 u29 29) u93 93),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u43 Z2223 43),Z5690,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,Z7077,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4515 u29 29) u93 93) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1455 90),Z5252,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2357 109),(R Z5765 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),(R Z7326 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4747 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1858,(R (R (R Z5363 u29 29) u93 93) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z6252 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3434,Z7426,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3761,Z7809,(R Z166 u8 8)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4901 u8 8) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R Z2072 u8 8),(R (R (R Z5538 u29 29) u87 87) u93 93),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2787,Z6910,Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4068 u87 87),Z383,Z383⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5027 u126 126),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u43 Z2244 43),(R (R (R Z5716 u29 29) u93 93) u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2970 u26 26),(R Z7173 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4544 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5270 u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5787 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3242,(R Z7343 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z941,(R Z4790 u8 8),Z941,Z941⟩,⟨Z1883,(R (R Z5380 u96 96) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,Z7476,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28231 ok28231)
