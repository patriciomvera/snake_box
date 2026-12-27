import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s26089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539303) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 8855256909476329340980) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1071978764957499486) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8191102056431446442020) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 954865381221548043) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 7969885227341442498568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194289) (lf 7674737351848366751806) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 123159530176596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 7969759128750899150860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 810742495758942252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 1053967664244621384) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315872) (lf 8191210135125922136086) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522875))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 954862082686779444) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058123378647646346) (lf 8781325793804024987656) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742797) (lf 7969885242734605287460) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 14630469643) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8486484158687564480566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 10182836931262867980292) (lf 8486322014807327686684) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730988573316399126) (lf 128657491050586) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777877) (lf 8781541968785162420236) (lf 1777877) (lf 1777877)) (lf 3293455)) (node (node (lf 1279039888305635340) (lf 126455380754476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 8265123246295321624660) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 7674566195271317061658) (lf 6913024067) (lf 6913024067)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 8412670159695316156468) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936861435992506508) (lf 7305649318299359805448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 8191210143922015158310) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 17046757502) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623764) (lf 6493947545257412608012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023639)) (node (node (lf 10256777031044682629126) (lf 954848888547246108) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 139653681234026) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 7231844334202947633172) (lf 120410617757850) (lf 120410617757850)) (lf 3440925)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 9371981935014948159574) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604253569890156580) (lf 8191120065332397817882) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490133))) (node (node (node (lf 1122439) (lf 12080021515) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 8412724202890844700724) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 7969759126551875895304) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017742) (lf 7674701312056231444522) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288604689) (lf 1053962166686400523) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011216) (lf 13690830920) (lf 131953275011216) (lf 131953275011216)) (node (lf 103367511432038939215151126) (lf 7674566187574735667212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087)) (node (node (lf 14563942551) (lf 8265105201110486532124) (lf 14563942551) (lf 14563942551)) (node (lf 1532061) (lf 1008923970718318664) (lf 1532061) (lf 1532061)) (node (lf 122610245099679) (lf 6272631657866327261206) (lf 122610245099679) (lf 122610245099679)) (lf 3309867)) (node (node (lf 53328528793629) (lf 8486511174787770613804) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035945575865442438) (lf 9371999957110039068772) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577847527) (lf 7969741125347505913888) (lf 16577847527) (lf 16577847527)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 12080185396) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 6051162634893771505672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 7674611236765148987428) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 42334217805837) (lf 1053944576715079738) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 131953610063926) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595533) (lf 8191327221019652587528) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 8191327250706466537534) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 810733699665920028) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 131955623329876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 120409073901723) (lf 100067101294636) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019321196232862) (lf 1144042956669141064) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025179297) (lf 7674728322658879438870) (lf 123710025179297) (lf 123710025179297)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 1026919677798449204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921869) (lf 7969687068957837836296) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 7010555472807673069606) (lf 7584194605) (lf 7584194605))) (node (node (lf 253963) (lf 15033524320) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 8634103147273783115830) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 6051207673089068548108) (lf 14698586323) (lf 14698586323)) (lf 958565)) (node (node (lf 117110136283283) (lf 10469572636) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 126458870415456) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002698) (lf 7674521155976508391444) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211543)) (node (node (lf 10537361557) (lf 918828887084433452) (lf 10537361557) (lf 10537361557)) (node (lf 8338874188302428700867) (lf 8634103163766457532500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 6494001596149522546714) (lf 15772459235) (lf 15772459235)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 9371900851529957670964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8781388844198808289288) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 7969876236634862157862) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 123151745351691) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 981886979388538938) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 7453178237092054122508) (lf 117112149942421) (lf 117112149942421)) (lf 17114783927)) (node (node (lf 10671546515) (lf 1035913683047874588) (lf 10671546515) (lf 10671546515)) (node (lf 12819325107) (lf 981896874993221704) (lf 12819325107) (lf 12819325107)) (node (lf 69825498701915) (lf 7231862348601457147924) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 6375858207) (lf 7896161321232462676012) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 8634103167064992415834) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 8191147086930162090010) (lf 15369543845) (lf 15369543845)) (lf 3424599))) (node (node (node (lf 1122313) (lf 1080962874132037643) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8486529193584326639668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 7674638242969750470664) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 7674728336952530599984) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805715085) (lf 1144037459110920203) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 15033172040) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748119) (lf 6272631652368769122316) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902398014)) (node (node (lf 14563844233) (lf 8412697168098940895260) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 1144031961552699464) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 6494001593950499291158) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178801)) (node (node (lf 1297089471455674384) (lf 8634103141776224976940) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 40136939708425) (lf 936833392740794394) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7674701306558673305632) (lf 16577781927) (lf 16577781927)) (lf 3309923)))) (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 119858847760436) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 5903624711100845686792) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 7674638258362913259556) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479126669) (lf 589835) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 8412634131997808754742) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 6051198665889813790732) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007699) (lf 7674755370644922777670) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 12148056213) (lf 125358687682646) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332425) (lf 8191210129628363997196) (lf 53332287332425) (lf 53332287332425)) (lf 3260681)) (node (node (lf 8043618172539944263818) (lf 8264979109117012951084) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 9371954907919625748556) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062240) (lf 8191291199919214952470) (lf 123709958062240) (lf 123709958062240)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1144013269854912564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386380) (lf 7231844327605877866504) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 7674638259462424887334) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 15301959780) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 9372026953419035902006) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 7231799293808627335180) (lf 14430134467) (lf 14430134467)) (lf 8523800679)) (node (node (lf 12147925125) (lf 119857237147676) (lf 12147925125) (lf 12147925125)) (node (lf 855784546461073558) (lf 126459138850916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825607806998102042) (lf 7010456383720266088468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326231)) (node (node (lf 10537312397) (lf 1008900880974020652) (lf 10537312397) (lf 10537312397)) (node (lf 55530505183301) (lf 9371981933915436531796) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 7969741122048971030554) (lf 15504007363) (lf 15504007363)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 954848892238331932) (lf 11074183301) (lf 11074183301)) (node (lf 401447) (lf 8486466143189543338036) (lf 401447) (lf 401447)) (node (lf 7449747535) (lf 7231871349203642138632) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 8191246172719034187814) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 1080976070084001868) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 1080966172667084858) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 8781343810401557757964) (lf 117112082825364) (lf 117112082825364)) (lf 2023641)) (node (node (lf 14429708439) (lf 8265060165114212745244) (lf 14429708439) (lf 14429708439)) (node (lf 12550824091) (lf 1053954470104891464) (lf 12550824091) (lf 12550824091)) (node (lf 105785658228184424664121374) (lf 7010510426915794632724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326241)) (node (node (lf 14966595743) (lf 8634031084182186917932) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 9372026973210245202010) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 7969885237237047148570) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 12214951990) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649251) (lf 9371999930721760002100) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 7231979435594699227144) (lf 16040845519) (lf 16040845519)) (node (lf 62129856946225) (lf 8781541988576371720240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879456905) (lf 1080992562758418538) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 16107044936) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 7969732107153134878732) (lf 119311441649815) (lf 119311441649815)) (lf 140203773386943)) (node (node (lf 118757994446996) (lf 8634085118581622439964) (lf 118757994446996) (lf 118757994446996)) (node (lf 11732412989545260630046) (lf 1053962166686400584) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9371954918370892693662) (lf 8191102048734865047574) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424567)) (node (node (lf 123705863938193) (lf 8855491092258906521644) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852101) (lf 936845487368699952) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 7674728328156437577760) (lf 127008828350631) (lf 127008828350631)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 128654940913716) (lf 6778363941) (lf 6778363941)) (node (lf 129207314768067) (lf 7231799291609604079624) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207784521898) (lf 7305793448880598712356) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112711552966797) (lf 14227767307) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234445) (lf 9371900852629469298742) (lf 11611234445) (lf 11611234445)) (node (lf 8855446076609906966672) (lf 7010429357724455305228) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 8781650092559614853200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 4228309031) (lf 139652339056726) (lf 4228309031) (lf 4228309031)) (node (lf 15101272279) (lf 8781532961585907662860) (lf 15101272279) (lf 15101272279)) (lf 3162383)) (node (node (lf 18143888236565) (lf 117659287601196) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 8043744303011894837332) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 6272613645666841002010) (lf 1859683) (lf 1859683)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8633995059783214399540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 6125057697579801018376) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 7231979452087373643814) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 15704342539) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 5903651734897633214476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798647)) (node (node (lf 7822230220957683957892) (lf 128653330300956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 128658296356966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410684874907) (lf 7969687075554907602964) (lf 120410684874907) (lf 120410684874907)) (lf 3293467)) (node (node (lf 2214846487) (lf 1080958476085690412) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 8855419057754612645974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 7305676349792728727578) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (node (lf 3288637449) (lf 8265123228703135580212) (lf 3288637449) (lf 3288637449)) (node (lf 6375989319) (lf 7969741112153366380552) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 8191327237512327004198) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 1080980468130512980) (lf 5435957261) (lf 5435957261)) (node (lf 131953275027628) (lf 9371927876426256826426) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232775721031) (lf 6493974566855176880140) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 10805764245) (lf 8265096193911231774748) (lf 10805764245) (lf 10805764245)) (node (lf 102816351084699) (lf 1008922871206674504) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862875) (lf 8781587009179482718228) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 12819095703) (lf 8412697176895033917484) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 9371981940512506298464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012120989734) (lf 8781650062872800903194) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277151))) (node (node (node (lf 352267) (lf 1026920779659116598) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 112162400469046) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843418185) (lf 7305793433487435923464) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171696) (lf 8781650074967428808752) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14027202705) (lf 94568469331996) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 125358016593996) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 7010528436916257636364) (lf 135804653068487) (lf 135804653068487)) (lf 140203706269886)) (node (node (lf 1269787) (lf 8634112140179386712092) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 1035951066443415624) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018337) (lf 7674638250666331865110) (lf 53332690018337) (lf 53332690018337)) (lf 3391803)) (node (node (lf 2617548835) (lf 7822239241346715402292) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 936857582399258694) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892581) (lf 7231871364596804927524) (lf 1892581) (lf 1892581)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 9371765743541136310324) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7010528450110397169700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 963872580610506763) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 8191246156226359771144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 7969885257028256448574) (lf 16174948529) (lf 16174948529))) (node (node (lf 3422740499) (lf 8633850931400998748188) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 8191120057635816423436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3318163)) (node (node (lf 120407194837147) (lf 7527082324569524437036) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 1080989262411497544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 8781505945485701529622) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162431))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 963869282075738164) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478159274122) (lf 5903651732698609958920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742765) (lf 7969930278730879074340) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 15033171975) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (lf 1859763)) (node (node (lf 10182981046450943836164) (lf 102265050841116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 131956025983066) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843417) (lf 8191291194421656813580) (lf 1843417) (lf 1843417)) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 128654404042796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 8486484175180238897236) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 7969714100451206758426) (lf 6913024035) (lf 6913024035)) (lf 3490121))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8486457135990288580660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968260748) (lf 7674584199774221926408) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332299202606) (lf 8781505954281794551846) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433739) (lf 17046683659) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 7010456379322219577356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023607)) (node (node (lf 10256777044238822162438) (lf 963856087936204828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957909034) (lf 139654083887216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 7305631310497920057364) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473693)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 9372026971011221946454) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 8781415875692177211418) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539285))) (node (node (node (lf 1237127) (lf 981883680853491723) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 8486511179185817124916) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 7231916385199915925512) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017710) (lf 7674701315354766327856) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436088337) (lf 1144034160575987723) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 14227767368) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 7969714092754625363980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 69826438225983)) (node (node (lf 14563860617) (lf 8412679153700431380508) (lf 14563860617) (lf 14563860617)) (node (lf 1482925) (lf 1026938369496236104) (lf 1482925) (lf 1482925)) (node (lf 140202699612367) (lf 6493992586751244533782) (lf 140202699612367) (lf 140202699612367)) (lf 3326251)) (node (node (lf 53328528777233) (lf 8634085127377715462188) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466157489704943750) (lf 9372026982006338224234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 7010528447911373914144) (lf 16040911047) (lf 16040911047)) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 6272523563778688778248) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962059) (lf 7969759141945038684196) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 1080966172666970123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 139650191573046) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132506252353741) (lf 5534689831825006821388) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 7674737355146901635140) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 7896017197248293535772) (lf 14161191059) (lf 14161191059)) (node (lf 12148170917) (lf 139652204838996) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348821) (lf 8191147079233580695564) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 120409073868947) (lf 7822239236948668891180) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019320927797406) (lf 1144046255204073544) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025113761) (lf 8191237156723686408214) (lf 123710025113761) (lf 123710025113761)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 1035926877187407924) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 42336231399437) (lf 6051252706886319079432) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7231916401692590342182) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 15301640199) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 9371972910223507357750) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 10537312389) (lf 112160655638556) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 128657893703776) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002650) (lf 6051225691885624573972) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227927)) (node (node (lf 10537361549) (lf 954857684640268332) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 9371972926716181774420) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 7010510430214329516058) (lf 15369789635) (lf 15369789635)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 810733704162213916) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 8043744285419708792884) (lf 3288653861) (lf 3288653861)) (node (lf 5436465227) (lf 6272640657369000624136) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 8191237165519779430438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 126452897726536) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1026922976333332538) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 7674539165976971395084) (lf 119311307415701) (lf 119311307415701)) (lf 16577781975)) (node (node (lf 12282159251) (lf 1053928081825792028) (lf 12282159251) (lf 12282159251)) (node (lf 12819325099) (lf 1008918473160097864) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701911) (lf 7305649324896429572116) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 10805829787) (lf 8265096202707324796972) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 9371972930014716657754) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909249589412) (lf 7305766421785276301338) (lf 125909249589412) (lf 125909249589412)) (lf 3473751))) (node (node (node (lf 4899086345) (lf 12214255623) (lf 4899086345) (lf 4899086345)) (node (lf 129204361732267) (lf 8634103146174271488052) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 7969876242132420296752) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 15301640264) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 7010501415318493364236) (lf 122610110881991) (lf 122610110881991)) (lf 140204310388959)) (node (node (lf 14563942537) (lf 8634058096983858167836) (lf 14563942537) (lf 14563942537)) (node (lf 69823216705591) (lf 1008926169741606984) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265145767599913156766) (lf 7305658333195195957270) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424565)) (node (node (lf 123705863954589) (lf 8855464070661142249516) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852103) (lf 936836691275677728) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 7969849211738563002400) (lf 15503777959) (lf 15503777959)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 123157382692916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 6051207670890045292552) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139978) (lf 7969786163542802956324) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552868493) (lf 13691314252) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686315) (lf 8486421108292781178934) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069898670284) (lf 6124985642184786214924) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811091) (lf 8191291226307494019142) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 8486313007608072929308) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 126458199326806) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509781) (lf 8781505939988143390732) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 8043618171440365453450) (lf 11543314476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 8634103159368411021388) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 8191327228716233981974) (lf 123709957996704) (lf 123709957996704)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 7822338320538517733428) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12249124496039062568972) (lf 7305631303900850290696) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856929895) (lf 7969786164642314584102) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 15435874311) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 12482838586) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 7453160222693544607756) (lf 14430134419) (lf 14430134419)) (lf 8523800663)) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 128658162139236) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066955) (lf 7231817312605183361044) (lf 122610245066955) (lf 122610245066955)) (lf 3195163)) (node (node (lf 720662262378037388) (lf 1026915279751938092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 8855491114249139077204) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8191102050933888303130) (lf 15504007331) (lf 15504007331)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 1008892087766876188) (lf 13221666949) (lf 13221666949)) (node (lf 3288653833) (lf 8634040095779488186420) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735727) (lf 7969903258232626429990) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574581133446) (lf 963886874261880843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 9371900854828492554298) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761551593620) (lf 6051252709085342334988) (lf 118761551593620) (lf 118761551593620)) (lf 2015448)) (node (node (lf 14429905047) (lf 8412634117704157593628) (lf 14429905047) (lf 14429905047)) (node (lf 12550758555) (lf 1080976068271767624) (lf 12550758555) (lf 12550758555)) (node (lf 105785658228184424395685918) (lf 7674638249566820237332) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211559)) (node (node (lf 10671579287) (lf 9371900847131911159852) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 8486529217773582450784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 8191246166121964421146) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987))) (node (node (node (lf 1138699) (lf 100064618414134) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 7305766411889671651336) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 7969903263730184568880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 1144042956669141003) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 17046683720) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 7010510422517748121612) (lf 122609976631495) (lf 122609976631495)) (lf 140204243271902)) (node (node (lf 118757323341960) (lf 8634103132980131954716) (lf 118757323341960) (lf 118757323341960)) (node (lf 11732696719070564040734) (lf 1080983764853276744) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9371950412022486253726) (lf 8781397859094644441110) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522871)) (node (node (lf 15100813457) (lf 9371999926323713490988) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 936845487771353136) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 7674737335355692335136) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 6778429477) (lf 131953475846196) (lf 6778429477) (lf 6778429477)) (node (lf 8043708269824413548682) (lf 7305586267904576503816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 7674728330355460833316) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6346382602072256233604) (lf 14362402902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686309) (lf 8265105215404137693238) (lf 11879686309) (lf 11879686309)) (node (lf 1080987069898670224) (lf 7231790286609372577804) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023651)) (node (node (lf 46732801122323) (lf 7822239228152575868956) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309015) (lf 123159932829786) (lf 4228309015) (lf 4228309015)) (node (lf 1777879) (lf 7674737324360576057356) (lf 1777879) (lf 1777879)) (lf 3211535)) (node (node (lf 18143888236557) (lf 119858310889516) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7010483408616565243930) (lf 6913040483) (lf 6913040483)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 7896161325630509187124) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713566560397) (lf 6272631650169745866760) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 7305766428382346068006) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 16107044871) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 6051225687487578062860) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 450613) (lf 131956831289446) (lf 450613) (lf 450613)) (node (lf 122060489244874) (lf 6051252713483388846100) (lf 122060489244874) (lf 122060489244874)) (lf 3326235)) (node (node (lf 4228128799) (lf 1144008871808401452) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 8855446079352376918102) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 7453250302382673575962) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 303113) (lf 8412697181293080428596) (lf 303113) (lf 303113)) (node (lf 7449731143) (lf 8191102041038283653128) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 8781623047872106397734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731785) (lf 981902372551442443) (lf 2214731785) (lf 2214731785)) (node (lf 1080961229026328720) (lf 8634103149472806371386) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 7010483400919983849484) (lf 48934106488855) (lf 48934106488855)) (lf 1007675)) (node (node (lf 10134659209) (lf 8412670146501176623132) (lf 10134659209) (lf 10134659209)) (node (lf 855786745484361882) (lf 1026937269984591944) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195679) (lf 7674539171474529533974) (lf 123710025195679) (lf 123710025195679)) (lf 3408169)) (node (node (lf 14966579351) (lf 8486484153190006341676) (lf 14966579351) (lf 14966579351)) (node (lf 963883583311200390) (lf 9372026976508780085344) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911075) (lf 6125057710773940551712) (lf 16040911075) (lf 16040911075)) (lf 3318163))) (node (node (node (lf 614411) (lf 1035927978913873974) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 116560447045686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 7305793463174249873470) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7674638256168252833928) (lf 7527046286976412385308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 139651667968076) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7231889365801174908940) (lf 122609976533143) (lf 122609976533143)) (lf 1148553160883421374)) (node (node (lf 50031738724379) (lf 9371981903129110954012) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866543) (lf 1053965465221333064) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 8781442895090918227990) (lf 53332689952801) (lf 53332689952801)) (lf 3440955)) (node (node (lf 2885984291) (lf 7896026217641687826484) (lf 2885984291) (lf 2885984291)) (node (lf 12101460469257547055112) (lf 936859781019861066) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974503) (lf 7305658340891777351716) (lf 1974503) (lf 1974503)) (lf 3424615))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261609034) (lf 7231889378995314442276) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155085) (lf 981886979388424203) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 126456051843126) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 8191291192222633558024) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124760752) (lf 7969930293024530235454) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 9371720694350722990108) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 126458065109076) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 7010555458514021908492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 120407060603027) (lf 8412526040109193527340) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019321196298414) (lf 1053968763756265544) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401054597152) (lf 7305793441184017317910) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277119))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 981883680853655604) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 6493947543058389352456) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 6494019617145101828134) (lf 7584194661) (lf 7584194661))) (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 9371954895824997842998) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 12147925139) (lf 837755297430192156) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841239) (lf 139652607492186) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 8781623033578455236620) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 88521223397517) (lf 131952938975276) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 106993846205060452603936802) (lf 7453223280784909303834) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 8634031088580233429044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 7969732104954111623176) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192090855) (lf 7305793449980110340134) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 112155286896647) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 918836583665827898) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486509076) (lf 7231817308207136849932) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783975)) (node (node (lf 10256777044239291965446) (lf 1008892084880998428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909018) (lf 954875276826345544) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 7674566191972782178324) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 4228112407) (lf 8633995055385167888428) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 8855446081551400173658) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382180388) (lf 7453277323980437848090) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359063))) (node (node (node (lf 1368199) (lf 1035926879402246196) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8634085131775761973300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 7969849220534656024624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 1053965465221333003) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 14362001480) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 8781370831999322030092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14093884496544902529118)) (node (node (lf 10805747849) (lf 8634040082585348653084) (lf 10805747849) (lf 10805747849)) (node (lf 1482909) (lf 1035945568885194824) (lf 1482909) (lf 1482909)) (node (lf 140202699612319) (lf 7010501420816051503126) (lf 140202699612319) (lf 140202699612319)) (lf 3457325)) (node (node (lf 1297054836638056464) (lf 8855446056262632734764) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120453701) (lf 936831193717538838) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 7674638256163890004000) (lf 16040911015) (lf 16040911015)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 6493884492663606050824) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 7010555471708161441828) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95117487743109) (lf 589831) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 954863182198407222) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556881) (lf 5682263784414951669772) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 8191246189211708604484) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 8043591149838238384156) (lf 10403111059) (lf 10403111059)) (node (lf 12148170901) (lf 119861129461846) (lf 12148170901) (lf 12148170901)) (node (lf 48934106603593) (lf 7305766414088694906892) (lf 48934106603593) (lf 48934106603593)) (lf 3211529)) (node (node (lf 6862900449933387776138) (lf 102266124582956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371806279240076607646) (lf 8265105227498765598796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709622460577) (lf 7674737329858134196246) (lf 123709622460577) (lf 123709622460577)) (lf 3178821))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1053941275965325364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 6125039683181291503624) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 7305703377987562766374) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 15301927012) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 8634112154473037873206) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 6493929530858903093260) (lf 14295916691) (lf 14295916691)) (lf 958517)) (node (node (lf 12147990677) (lf 116558702215196) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322647) (lf 131956428636256) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844702937114) (lf 6125012668180596998164) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277079)) (node (node (lf 88521223348365) (lf 963864884029227052) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692867) (lf 8634112170965712289876) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789603) (lf 7453232287984164061210) (lf 15369789603) (lf 15369789603)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 11074117765) (lf 11074117765)) (node (lf 319525) (lf 8265105214304626065460) (lf 319525) (lf 319525)) (node (lf 5436465223) (lf 6494001586253917896712) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 7674737338654227218470) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 128652189450312) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1035930175722291258) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551708356) (lf 7969687071156861091852) (lf 118761551708356) (lf 118761551708356)) (lf 16577781943)) (node (node (lf 14429642899) (lf 1080949679992668188) (lf 14429642899) (lf 14429642899)) (node (lf 12819325083) (lf 1026932871938015304) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451415) (lf 7674584206371291693076) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 10805829783) (lf 8412670155297269645356) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 9371981937213971415130) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 7674701303260138422298) (lf 1892455) (lf 1892455)) (lf 3490135))) (node (node (node (lf 9740205138888510980100) (lf 12214919222) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 9371972909123995729972) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 8191147077034557440008) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7674737344151785357360) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 1144039658134208523) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 15435874376) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 7305649320498383061004) (lf 122610110881943) (lf 122610110881943)) (lf 140204310388927)) (node (node (lf 87970997764232) (lf 8412724189696705167388) (lf 87970997764232) (lf 87970997764232)) (node (lf 69823216705583) (lf 1026940568519524424) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918371161194654) (lf 7674593214670058078230) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506485)) (node (node (lf 15100813471) (lf 9371972904725949218860) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453641) (lf 792723702625468452) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 8191210140623480274976) (lf 131407143526599) (lf 131407143526599)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 6124994647185017716744) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 8191147092427720228900) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112710479093893) (lf 13690830859) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234469) (lf 7896161326730020814902) (lf 11611234469) (lf 11611234469)) (node (lf 1008921229322190992) (lf 6272559594774731063308) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 8191327255104513048646) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 9371756723147742019612) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 7305793435686459179020) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 8043618172539877081226) (lf 112161729380396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 8855464088253328293964) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 6051252716781923729434) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 7896125296833490157620) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 7674566185375712411656) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 69826572574827) (lf 8191147093527231856678) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (lf 8523800631)) (node (node (lf 14295670933) (lf 125354795368476) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220161174) (lf 131956697071716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245066907) (lf 7305604288900155785236) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 1302559) (lf 1035922479140896812) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9371999948313946046548) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 6494019610548032061466) (lf 15772442819) (lf 15772442819)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1053928081825431563) (lf 13221798021) (lf 13221798021)) (node (lf 319497) (lf 8855401024664405458996) (lf 319497) (lf 319497)) (node (lf 6375989323) (lf 7453232278088559411208) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485287) (lf 7969930279830390702118) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187857) (lf 1035944471588290644) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 8412697184591615311930) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 6125039685380314759180) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 100615985488019) (lf 7896161312436369653788) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276699) (lf 1144026463994478664) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195735) (lf 8781442893991406600212) (lf 123710025195735) (lf 123710025195735)) (lf 3227943)) (node (node (lf 12819095707) (lf 8265105209906579554348) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 8855464099248444571744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 7674755346455666966554) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 8855274924974350483510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 7674701293364533772296) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 7969930285327948841008) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879587985) (lf 1144046255204073483) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 7969741114352389636108) (lf 122609976631447) (lf 122609976631447)) (lf 140204243271870)) (node (node (lf 118757994446984) (lf 8855464061865049227292) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911309487) (lf 1144034160575987784) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 6494019608349008805910) (lf 1843297) (lf 1843297)) (lf 3178809)) (node (node (lf 1008894837821505680) (lf 9372026947921477763116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166948361) (lf 936853183950094398) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 6494001601647080685604) (lf 135805189808295) (lf 135805189808295)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 7674521149379438624776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194667) (lf 8191237164420267802660) (lf 7584194667) (lf 7584194667))) (node (node (lf 7526974222789667537028) (lf 14362001419) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 8486466144289054965814) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 7305577262904345001996) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2023635)) (node (node (lf 46732801187861) (lf 7896026204447548293148) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 125358956118106) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 7969885229540465754124) (lf 15101272277) (lf 15101272277)) (lf 3244303)) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8412679184486756958292) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7231844337501482516506) (lf 7181475939) (lf 7181475939)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 8043735278220454035508) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 7674701309857208188966) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 6125012663782550487052) (lf 48933972254741) (lf 48933972254741)) (lf 2089207)) (node (node (lf 47830836371475) (lf 139648446742556) (lf 47830836371475) (lf 47830836371475)) (node (lf 20938407988) (lf 139653412798566) (lf 20938407988) (lf 20938407988)) (node (lf 122060489244826) (lf 6125039689778361270292) (lf 122060489244826) (lf 122060489244826)) (lf 3375389)) (node (node (lf 6375612447) (lf 7822338316140471222316) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 8486529212276024311894) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426180) (lf 7674611231267590848538) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424597))) (node (node (node (lf 319495) (lf 1080958476085461003) (lf 319495) (lf 319495)) (node (lf 401417) (lf 8634058110177997701172) (lf 401417) (lf 401417)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 7010555475006696325162) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 1008923970718318603) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 9371972912422530613306) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 7231844329804901122060) (lf 52232641372183) (lf 52232641372183)) (lf 1007725)) (node (node (lf 14563860629) (lf 8486457122796149047324) (lf 14563860629) (lf 14563860629)) (node (lf 1532085) (lf 1053958868151468104) (lf 1532085) (lf 1532085)) (node (lf 140202833862871) (lf 7010483406417541988374) (lf 140202833862871) (lf 140202833862871)) (lf 3506473)) (node (node (lf 14966841503) (lf 8634058105779951190060) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 8634112179761805312100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007367) (lf 7305649331493499338784) (lf 15504007367) (lf 15504007367)) (lf 3342687))) (node (node (node (lf 1155211) (lf 12482723851) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 117659958689846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 8191237149027105013768) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527724592) (lf 7674728344649111994430) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 117661971955796) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 7305676342096147333132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 9371999917527620468764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866527) (lf 1144037459110920264) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332287299617) (lf 7305766419586253045782) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 6644080675) (lf 8412535051706494795828) (lf 6644080675) (lf 6644080675)) (node (lf 12101460473106039095304) (lf 999913474338046032) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974501) (lf 7674593222366639472676) (lf 1974501) (lf 1974501)) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 7896044232040197341236) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 5903588682303826657288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609002) (lf 7305676355290286866468) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 42333143965709) (lf 1026922976333217803) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 128655075131446) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 8781587002582412951560) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 8191291221909447508030) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 128657088397396) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 7674638245168773726220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 120409073885339) (lf 8633886968994110799916) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019321196298398) (lf 1144040757645852744) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025179345) (lf 7453367393773962166294) (lf 123710025179345) (lf 123710025179345)) (lf 3309887))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 1008905279020531764) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 7674539163777948139528) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 7674611237864660615206) (lf 7584194637) (lf 7584194637))) (node (node (lf 385041) (lf 15033171979) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8486529194683838267446) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 8781316788803793485836) (lf 14430150867) (lf 14430150867)) (lf 135255098540210)) (node (node (lf 14295408787) (lf 8412553052910864777244) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 125359358771296) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 8781650055176219508748) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 10805813403) (lf 139649520484396) (lf 10805813403) (lf 10805813403)) (node (lf 15235375299) (lf 8486529211176512684116) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 6272640667264605274138) (lf 15504023779) (lf 15504023779)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 8855392017465150701620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968211596) (lf 8191093033839028895752) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735787) (lf 7674728331454972461094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302663) (lf 117656804573256) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 954865381221662778) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 7305604284502109274124) (lf 119311307530437) (lf 119311307530437)) (lf 17114783959)) (node (node (lf 84023517546408279781031942) (lf 1026906483658915868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 963882476215304264) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 7969714097152671875092) (lf 53332690034775) (lf 53332690034775)) (lf 3522845)) (node (node (lf 6375596055) (lf 8855355984270085161004) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 8486529214475047567450) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789605) (lf 7674638252865355120666) (lf 15369789605) (lf 15369789605)) (lf 3408215))) (node (node (node (lf 1630343) (lf 1053941275965161483) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 9371954894725486215220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762365821102) (lf 7305793455477668479024) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731940489) (lf 1080987063388209163) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 14630469704) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 6125057699778824273932) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544902529086)) (node (node (lf 14563942549) (lf 9371909845535072895004) (lf 14563942549) (lf 14563942549)) (node (lf 1417373) (lf 1053959967663112264) (lf 1417373) (lf 1417373)) (node (lf 140202699579551) (lf 7231862349700968775702) (lf 140202699579551) (lf 140202699579551)) (lf 3522861)) (node (node (lf 10625756950164884652048) (lf 9371954890327439704108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 765696606900404250) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 7969786161343779700768) (lf 16577781959) (lf 16577781959)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 5682263782215928414216) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 7305703376888051138596) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112709673787525) (lf 1105992) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 1008906378532159542) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132505178579089) (lf 5903624713299868942348) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007715) (lf 8191291225207982391364) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 7674701295563557027852) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 8043492070650799079562) (lf 837764093523214380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 7674755344256643710998) (lf 123709958062288) (lf 123709958062288)) (lf 3195205))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 1026919682161262724) (lf 1080962874132201524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531386436) (lf 6493974564656153624584) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 7453277330577507614758) (lf 7315497005) (lf 7315497005))) (node (node (lf 385031) (lf 15301640203) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 9371999931821271629878) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 7010438364923710062604) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 14295474325) (lf 117658213859356) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 139653010145376) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388194831515674) (lf 6272586620770541846548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293463)) (node (node (lf 10805813389) (lf 981879282807144492) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 8855473099850629562452) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 7674593216869081333786) (lf 15772475619) (lf 15772475619)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 85771235688476) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 8412679166894570913844) (lf 2617548809) (lf 2617548809)) (node (lf 6376005711) (lf 7010510420318724866056) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 7969885243834116915238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 139646433034251) (lf 1695903) (lf 1695903)) (node (lf 7583703085) (lf 1053944574500208698) (lf 7583703085) (lf 7583703085)) (node (lf 118761551708308) (lf 8191048000041778364428) (lf 118761551708308) (lf 118761551708308)) (lf 16577650871)) (node (node (lf 12282224791) (lf 1144000075715379228) (lf 12282224791) (lf 12282224791)) (node (lf 12550824107) (lf 1035940071326974024) (lf 12550824107) (lf 12550824107)) (node (lf 69825364451359) (lf 8191093040436098662420) (lf 69825364451359) (lf 69825364451359)) (lf 3277089)) (node (node (lf 12819112095) (lf 8486457131592242069548) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839556) (lf 9371999951612480929882) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 7674737332057157451802) (lf 56631493189671) (lf 56631493189671)) (lf 3359067))) (node (node (node (lf 9731907717) (lf 12214255627) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 9371981916323250487348) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 8781442887394336833544) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946257) (lf 7969885249331675054128) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805715081) (lf 1080992560946429963) (lf 10805715081) (lf 10805715081)) (node (lf 12282405043) (lf 15704342600) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 7674584201973245181964) (lf 135804250415303) (lf 135804250415303)) (lf 140204310257855)) (node (node (lf 972865490509791368) (lf 8486511165991677591580) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216705567) (lf 1035947767908483144) (lf 69823216705567) (lf 69823216705567)) (node (lf 9371954918371161129118) (lf 7969741119849947774998) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522869)) (node (node (lf 15100813469) (lf 8634112148975479734316) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 891809491497566256) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 7305793446681575456800) (lf 131407143526567) (lf 131407143526567)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 3557138469) (lf 126455917625396) (lf 3557138469) (lf 3557138469)) (node (lf 129207314800843) (lf 6493929528659879837704) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857655943338) (lf 7969849213937586257956) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112711552835717) (lf 14228185172) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 8486457137089800208438) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 6493920523659648335884) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 679987) (lf 8781623065464292442182) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309043) (lf 131955757547606) (lf 4228309043) (lf 4228309043)) (node (lf 15101272279) (lf 7453367388276404027404) (lf 15101272279) (lf 15101272279)) (lf 3260685)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 8855491109851092566092) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 6125039693076896153626) (lf 123709555343520) (lf 123709555343520)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 6912663591) (lf 8412634130898297126964) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082885) (lf 7969714090555602108424) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 8781442903887011250214) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 117660227125306) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 8781325796003048243212) (lf 14698569875) (lf 14698569875)) (lf 7986798679)) (node (node (lf 117110136283269) (lf 126454307012636) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 139653278580836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 7674539170375017906196) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 2214846491) (lf 1053936877918814252) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 9372026969911710318676) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 7231889373497756303386) (lf 15772442787) (lf 15772442787)) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 1053928084040663068) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401445) (lf 9371909858729212428340) (lf 401445) (lf 401445)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 8191291208715307974694) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 1053958868151468043) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 8634058113476532584506) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106587159) (lf 6272613637970259607564) (lf 48934106587159) (lf 48934106587159)) (lf 1007723)) (node (node (lf 7896026205551422750854) (lf 8043735265026314502172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911211163) (lf 981901273039798344) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 7674755343157132083220) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 14966579355) (lf 8634040091381441675308) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 9371972933313251541088) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400238163494748198) (lf 8191291202118238208026) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490139))) (node (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 12214403126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 7969849198544423469064) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 8781623053369664536624) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14027071633) (lf 6641602571436743295004) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 117661435084876) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 8191102043237306908684) (lf 118211661586583) (lf 118211661586583)) (lf 140204243140798)) (node (node (lf 118757994430600) (lf 9371972895929856196636) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911309471) (lf 1026943867054456904) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7010555464011580047382) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 936857581996605510) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 7010510435711887654948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 918833285130944564) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478226456714) (lf 8191029983444245594120) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742821) (lf 7674737337554715590692) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046280383705464964) (lf 14630838362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611185293) (lf 9371909859828724056118) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (lf 2023603)) (node (node (lf 46732801122309) (lf 8264961085922410414108) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 126458467762266) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 8191246158425383026700) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 18143888187405) (lf 125355869110316) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 8486466160781729382484) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7305631313796454940698) (lf 7181492323) (lf 7181492323)) (lf 3408201))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 8265096207105371308084) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260804) (lf 7231862342004387381256) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438291503) (lf 7969849215037097885734) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 16107044875) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623812) (lf 6272586616372495335436) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023655)) (node (node (lf 10256632915856606773254) (lf 918820090991411228) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 131957099724906) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 7010483405318030360596) (lf 122060489179290) (lf 122060489179290)) (lf 3391773)) (node (node (lf 2080595991) (lf 7896125292435443646508) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 9371972927815693402198) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426148) (lf 7969759136447480545306) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473749))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (node (lf 1333091880531165192) (lf 9371927873127721943092) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 14027448523) (lf 6494019600652427411464) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 7969786166841337839658) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 1144031961552699403) (lf 5435957257) (lf 5435957257)) (node (lf 131953275027600) (lf 9371999934020294885434) (lf 131953275027600) (lf 131953275027600)) (node (lf 103367511432038939215151174) (lf 7305631306099873546252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 208915397509228)) (node (node (lf 10805764233) (lf 8043744272225569259548) (lf 10805764233) (lf 10805764233)) (node (lf 1532077) (lf 981902372551442504) (lf 1532077) (lf 1532077)) (node (lf 140202699612375) (lf 6125057705276382412822) (lf 140202699612375) (lf 140202699612375)) (lf 3195179)) (node (node (lf 1318945) (lf 8412724198492798189612) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 8855491123045232099428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007335) (lf 7010510433512864399392) (lf 15504007335) (lf 15504007335)) (lf 3375457))) (node (node (node (lf 1269899) (lf 102259413696523) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 7674737322161552801800) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 7969876249829001691198) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675923) (lf 8043555121041219354652) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 7453250294686092181516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 98967589650476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 1035953265466703944) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 7969849206241004863510) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491)) (node (node (lf 2886000675) (lf 8486322028001467220020) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039078920) (lf 1071971068376105040) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16108011748) (lf 7969741127546529169444) (lf 16108011748) (lf 16108011748)) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p26089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20643f84701907e1c023fbc83f10051f7641f87f68f131e2440747db8f121f723dbc7890f6d16963ed85a490171f6c40647d990161f623a7c80b0e9d1bfe41686fe8f1f20b43c746df90761b7a418c8390dbd20be41886de904b20bc36f4823906e1b7a40ec8350dbd1a6641286988fd3208c34c4701903a1a622d2c7e90b49004e38080128dff1bfc00946fd8dfa004a7dcc34103820abc1b84f358202016c79a4f6380ca3d8a7b6c6d91ed91ba636a86e89e2f1b0478b4ef381023bca777c0811ddd3bc60408ef0852b020414a4eb580ce3ad2766c0f71d99106e041841a814301f4050409f80fa027a120c06504811076041841c8843020c210424980ca0922122c0650489090e0328242848f0194123427d810209f213ac08104e909de040827684f3020413c4ea981023aa213dc08104f50f7603383dc82af018c0ab409d80fa027204dc07d01353a7e03f8e9e831f01fc0c7418d80fe06320c9c07f03250f7e03383de87c3019c1f043db80ce0f6a76cc39f1db13ede0798f3c9f6b16d4018476590321d927b2cf6503c93ece00f802d07b916362c6849a87c7019c1f14fb18ade15c47d7c4af0a813eb632386f88f0f1f6c3c34c6784a2095463347ab8f121eaa7d5c07f03ae3e6a7d4c02d00320f327d3c0471d813e96100822c9d5702047554fa3858a19aa38fc46d0bed02d638f80b49f4303c47cfc021003601c27cec0f908c2034a7cdc0f91f33118c0694f978ce6120a7cac0791ea93e4e3c9870a9e97016403d8f4b1f093e467b281e89f030e547c04f3781f21e5a3d3c82d0f4d1e5e04082b901a5107e041841e85ab0b54069471d816a3cdc0a04719816a1c6438e882b104e1c2c3cb806d000e0f4a211c08308453af675e84849f1f019415d80d29f17070403b8f8a9f1b15d42424f8b82020c7c7aa4f898c662e227c2c44b00b20e547c24f8780b23e161f683d48e471c8c05a4f8380b205027c0c60308113dfe38c80b4903f20cc40f86989efb1a0c16f4f7b8cda0b7a3c2c80b0f093de634182da8eaf02d43ab81e89eef1cac39a47618fb61d823c8c8270f211e763c4879c9eeb1a0416f471b8e3602d27b9c0eb05ad3dc605d82d69edf1c3c38a4265868209927b6c4a50a8e14aa790c0651e413dae15e83889ed321043bcc8330ef13d9e02c80db0372079409f8f658e561d327a8c07d01d60a747a847058e0a1eda7b1c2bb04813c8615d8f208fa320cc3e847218e4202d27b0c7cd0fce211a3ddc8330f753d7e24586848dd31acc2a586e89ebb0bb41b58344835b03a40d64f5b88ca034a7a6c4710add3cce0738f4c8ebf099c05a8f330ebd140e2c385029eb307fc2e882388eab209c3aa4f578e9a1c3e413870e9eab016c05a8f37028d1dde41f87769d5b1a6436f8ead10393d4e374883d8dbe3ab441e4ed78d323b5c3f54f51809a026a7a7c82d0ebd3d3603e804301353d2e3ce8705816a1c143914f498e3a02d27a3c3911e8b02d41ea871d1e87209c3cb4f41872a13741ec4f3f82023c9279ec0471d7d3cee041845f01a53ce679b80b49e4b3c9405a472b904e1caa79bc72b104e1c72792c71f1dc604fa0d6c07d035a3c92393c82b0e4d3c9e05a8f270e151cde40587369e6b06fc09f4733905a1cca3c9c82b0f253cce416871a9e630384797c1e5016a1d5e7938748832301fc0c8472d8e5a202c3ab4f2d8e4e20ac3854f2b83ca04843a5c74b0e4b20b43924ed7907e2072119c08104651d660418ed68e071c0c3ac4f2990822016419880484670b0c13c422b8456006c119419580fe04340ca4f2790561c62792c04b01353c8e03282c71e4308041204f1f80ca0b1c1008242902f19e4383c707102d3c7600e802f04513c6e0248eb89e3301fc0ca438788da163a1c2c387019a0e123b9c64d0de91c2638487729e2f14543694f15841608343534f138d6e0f4426f4f1183ba0e2406885709e131b7c2c18f0910613c3e36186d29e1b08140184f0b8d6a1ba2784c8330fc13c1e09784ce9e0b1b543744f03891e1a123dec8290f791f3e3e7883f0e793c0635e86f49dff1ee477ec83f0f9d3bee07a82d6904314ac34c87d31052208277cc4df0f721f1641f87c49def3bd4353476b90521daa77ac02b005a16e2779c211058a09da778c2c304e93bbe16082769ddb105421f449d8daa1b9433b883d107e2042249c493017e1272775c6ab0a1a128425f4ee9803200b41e4429584060a5413a4505873e1412773c08308ce0e7c211478390561e0a772c7991dc7202c39645e787ba17742f386a69dc3031406580309dbf189476ec6a90b8a3b6e36f87ef105220d2102c205040e1a9a76cc06708ce0f6a76bc46908453b5623880d29da707442b54ed1805a0e6c1ce8139061e1a9a767c6bd0da53b362c58ecb88c6126a764c2df1d8f03340fa4ec58bfe3b0e35f86d29d83018407880709d7f01840384ebd8f2620ac3d845058106119c20d44ff8a0a1a7427f4eb781060e6475b4ebb88c215b6033839707b915a62b680cf0ad13ae603080f300e13ade21b845f08353ad623083da9d67089c11080309d631b6420186210a523abe36f87cf1d5b20fc4174eab858a09e2754c20904e91fb641987ec9d4f0a2c36f8765103220da752c6d9080614ba751c83f10793a8629186d29d3f04540c74e9d8db2151c25285289d37143c23b83d107f1) (q (ReplayFast.packedGroup 6 0x1fc2ac853ea18b020c03f90c48f871dbc3e150c589521502861c5db0d4d42e601280c1216e055a80fc8230e0e19da7c3c8230fe216f26cdd01f0c0d34fe04180811fb9336e36d8f869987330c85c8d3f033a336a661ccc31b3543062a4852a9997067c0cc8ccaa17f1c1c41150bda06a12fa85dc6470d0934c63f687e70d1e16fa661cd31033e330a85cc19903363262671c19d19c542de360851b0da542d6160820904853cb6796813ea1670aec857409f809e027a7c3c62304c63e1a858c20f04221a9a857c201048542b68298367013942ae2b880bb093142a62c48570a14f17441eb50a582021c72851d0630845115603d84550f49428635886e6a13f03d484ec1cf01a5426e07a81d101a5426623783e0a12f1a0c2308496a12b0ae41489093840609d2848c62520e9423e02a8fcca11b10a42138c9a9f273e4c1e9478981ee03a465045ed89d60e8c37985ed07b91d8e1f683d68e6f1e243b147178be60922045c7370e2e022a845c2bd0705048e3f2883080830104091508981020b0c069508781fe0404646508582263c6238ec05b0e39420e02a8030a10316c436686a6a0ff02fc05e86f10ccd41f606880bf1f3f3e7c121507b83a604340ab507989d641de23683e0a0b7119c82d4f3983723ce40a2468b83aa0d5c161838285c31f5c42387d5100618d4302868b0dc90b6617080bd05b135be18d8d6ea0eb166c2df50738942142c26050718baa41be3ee87eaa0db166c38050678942419a835c58120d31f9442350678a161ba426087bd108541962918590a0c712bc29e5061820e063282fc2c50529417628e904ca0b70e7c1ee50598d3a1b4a1e7c7ef100d0f1e1e3801d079d415e21c8492a0ab208c383867ca0a703b404f5051809e10ec1cc83c8a09f1b04369504d8952133a823cea3208d412e3dd87ed0b7a1a4c25f45318a9a14c2824c4a909a1411e31886e4a08b1b3c28350438d9e0cd2820c8231006182281fc4a7099d40f61778312a07710542a050398782172a81bc4c1206b1f0441850338b52184a818c4150a7540be3dd854b205b1f842bf502b87561332296c5490a5940a614e8446a04f128c3e987bd09814096161838885ab16b42d5803085a70b4c16a41eb83d6164a248c6530ca2034c0f584910b2507c632980d283d707c40f580d2a04704740d15021875610fa80fc803104540761378614a03720941738777068d40661738346886301ec03a847b0861405e2ce8608a02b128c297501380fa03a40695011803208a2807c04f0139403620f84230732111a2c5c0f70b15402e0e880f71f3120ae02d84dd10563b940a350098b5e184a803c2a90e421e1c1b8500580720fa41ea8f939f2601b2801c04301394006257853a9fff074c086818c9d3f14d474f4ffd863604fa7fdc11305e206327fcc0f11fef012475f4ff5895e155429d4ff382ae13b40bb4ff186ca08aa7f7c18d0322045429d4fb58b6e3ed27f6c31f1f713fae36486f29fd30e8c1d086a69fcf11841ee4fe58ca21bca7f1c46f07b93df607c8f7c9edf018c0ec80d2806b00d41f9842d00da3dbc0454fe18cb21bca7efc0171d7d3f7632386169fb7034424a458b8b1607d27ecc68309353f5e0ee838282fb0d040e0817c9fab0af40ee8f9a9dab077476a4fd38b5e18627e8c57d09013f3e32480d2824304140ab403f807e0c1c0904fcd87360f327c3cf8706853f162388fc49f3b11b47ce4fcb872e0f6a196c32d064a1a9a76ac2cb1da93f1e2368fc69f9316a430c4fc789f60f827cec3971f393f163788f809f870c7479a4fc18b8e1a9a7dfc2e706853ef633685fe9f7710b40454f9d89f60f6a7c5c57d03cd3e1e3bb8824840b08141164f8389ba051a7c0c2cb0cd1048e25e81229eff0e0c16586f29ebb0e441ea4f598d8e1bca7a9c6250fcd3d2e0d7809a9e831bc4165838a9e171f343f44ed19dfa14a21cec0e71d7d0e6e1ce839b0d4d1576363855d0de53b2641e86e4907f20c441dc7e50afd0ce607b849486630cc434f833890731b547a945e780ce179a41bc0531da120d62298f4a84cb01e4132483380f63e02417c2b31f1520b602f8f58905711547a0482981ea3b22038c06700e1209e0338f9c903306e47c1480f889a3e1a406c6db1eb9202636a8f0a80db016403646098dae1822303c6d70c0d181636b86048a631b64298452d8db214b2294c6d90a51170635485c08b871aa42e1417d80ee05f2133c07904cd05fe03b817e830301dc0c043d580be0f52203c07b080d0f4e02f83d287b3017c1ec43d780be0f5a11cc05d0471051e02d81468283016c0a0414380b6050a0a2c05b028904fe02d813e880b01ec202408b80ea022a184c6ad0611131635584c489871aac26144c18d561302134c07904d1102603d84088dcb1b5437243438db60d0a297c6d90a5d14ae36c852a868f1b6c1a343458db60d1225fc6ab097d1b9e36a86e68b8b1aa42e245bd8d5216f22dfc6a90b7d1fee41487fa8f9320a43e4477190521dc23f7c8290fdd1f9e419882e8f5b20cc3d6473f90661cfa009c82700251e964158f7e8dfb20ac37e478b90561e923c0c78b0f011dbe3c5876e8ecf1e2c3b347478f161d1a3f2c7e70fc91f5e3f387d68f9b1f9c3e647c18fce1f023d7c7e70f5d1e8e3f387a28e8b1f9c3a24803903220223fec8190ff91e8640c87a08fe3) (ReplayFast.packedGroup 6 0x445607882dea007045488a4f658202066c06b8f6481cf039c80148fb91f624041da88fca2870a442e49141840608b289fc1d720c144e6353839b226f16cc01844058726109c20251338bc63f8a777c2091ddd30d608a85391e3123ae4758253186944ae2f282469ecb06e47b28ffc9fd70e247f583828adf11a429b856e922316d4209861291ef244447b821b1201244610b8219122143460418063065e0c9c78a86a7074e00c2331c1d90715198633080d10cc541c62cd90910c6e41c2867c69b0d423c54852c2bb04854016027809a9fb300741ed4ee58c5616f274cc3e51909396625184be8247048c2c24e578b0e14942b54e518a6e063a14ac34b0529392e0dc80e10e3938d677283d89c3b12e43534ccd833e06646664df18d42185261ac24f1c1d30ce35084d0986330c461a83e5186530761f28c1c9bdf0d840c74d9f87ce31926c9cdef07da37c266fc7991e863b8c7a48009028132262ce861f0b7d31e63d387529847166c2de4c1f983e367c0ce8cde983f067c0cc8cc6982310543094c0f863e0acc79c4c07837e4292602cc051822300c0cd8c0e980b3014603819d184530160cf81991809235610e862d0b89219618385c089ff223c27f886500ce008c00a802111aa148428d88a510da225c44d847d10ee22f42fe85fb079a22b41178c1f116a0ecc1e88e1890e721cc63c48d589fe148444784ff10ca019c0328023002a229444b847d0a3622f444d85fb0bfa22d41e688ad07a208dc89b478f85ca188c868470d807201b41dc878f0e19232e31690ce90f31284789487384aa391227fc4ff10ca019c032806300c221e46448d931cb23a5418e83ed1e1e21ca463c4a1097d21de361913889ff2194033806500c621e427f887711aa39444658d7090ef018c03384ff00c20954641887707d6231a6c5c4db1abd31ee1c89004983f217c10d88ac91d737ec12c8e2c91ab019c032806107d60fdc629487b8496093c635487780ce018c0308c89183e136c641486590ca019c032806300c221e427f887b1912307c62d8c83063a136c78788769197136c463487b90ca21e406580b900ca095412e8e571fb238d243cc0cb018e1b4c82786bd0ae121d611c872d028d219628d886510f2032c063806500c215c443a887b1cae316c341825d1c6921ee43c8865018e032c2b888750bfa173489990cd0d06148463d48758b9a032c06480b900ce019424d86691cae3a4c2e88e9890cb1b4443c80cb0192031c05c806500c6148428d85711b16219424d887506620cdc17b838890cb008c00a80210bf617f443d88cb11aa23ac1e69139076608bc432821b1c39362e06580b900ca018c01180152256126c2fd85fd1196235447583cd0766392c18e8d8aa2570194031912aa27b3c1441dc83b108d208635c8820a2770d741c1513980ca018c177833690f3148428d8878a267018412a8c8490f3032c05c88790936433434185fb0bfa31ec8999134a26f0ecc722513580ca44d412e825b1be944d60328061189a095c61c5133802a0084898c22f06c608b263dc023002a0f340308c7b2262235447583b304a20954631513180c244c42e8825104aa31ba898c06700c20944886c25518c931ee03380611196094412a8c6f0ba2319243cc6bd00ca018c43c8875066e0bbc8868c7a9e171adc7858f12a25f1284896cf130afe1f143ef510d819202e403080150042093412a8c43221a17f41174c7b911e01940308c5700ce3934011801518f521e6033806500c2008c00a88791c9a315c4478c7b87d2391c1e685c904b637f243cc06300c20c7412a8c1c90eb0184011801510e621dc43a912d225e0f4443d85f910f20f3412a83b318f544be033806104aa31fa896c87300ce01940308023002a393462b83d107d221ec72385f9079944ae72b831d1b21433606580b9219944a600d8240a24f1c443cc83ed07a64496003806ca2471a843528212a24309f41af8276a23f0e441f383d28f231e443d44ee19dc20f7288ec5eb215d446e21d8399083544662af838c9e5f06ec79751178d921bd288ac5351e31444e78a8240a2230d8404d510f8a4e0602886c25105be31a2885c1bf0202051a884c05b038e1c82883c1c501fe3ff2882c4b122070e9c3535101855a08e287fc1c5028d43f6235860b074e107287dc823100618123eac8030fa943e68068442a1ef0d9c49d50f580ca090c01380d290431b64176817b104143ce32690f18d8a1bca877c6cf0d4d439e31590e6a1db0ecc875c59d0b7943a6257853b20b6141a873c3b10b791a360e7908885c318742a482e10d261a343028f290dc90b862a4861d05c24372872c6250a220ecc82544bb8d2612ec2e150e3902619f282fc5a91f92417c30950e1882a1112217c59b0c5616f421787af0fe5437e2d4826b0c2943762a48528a1b718cc2cf86049fa7020c0408fd2a1b31fbc40a50d78a421b4a86ac7e70d221302869c6031c6d37de18d8df69b07360c18c8d72a1a31ae42cf8eac8ee71b143b94df99c8e0c746c44d679ace0c746fc50cf84321712720c4790ced32c6041807f0a7d10a62148cb5084e32c2214c429085636226c0cd81063a3902866c67f0935432e23d883ea193048c2c045178a2e413a81fc7c1097d1fa63e087e88a27144c81f4e0d9a76066c6484d05850a0a046824ceb99d60a0c70650c78106))) (q (q (ReplayFast.packedGroup 6 0x1aac3b6840108660d7c4c288251dfa260c52d8a6d094643742948a610a9a122c52785190b1d26164c28983a3ae476421144338dae1aac200842113060d7c8eb843293070d7c4c14a8d8fde41d251cd0ed1471294e8e687f2945b006c7b1498b8a961b92403c6c306651db61af8a2d240218c43b68a53160e471c87984011316265c5828ae315fa188c2cf86b9100d262e200898b152e2a5454686230b3e1adc403c3d10c0a201c3fd85d2a37b06241be853d0d3a1bda3b6c5fd0ed9294e3638ce30f1f0d3437b476d945a0d843b68939240218c41b084010d56215449a476d945a0d7c8ff84010f1e047435590f316661af44d18b390c5a08742cd8a53237a1db23c7c6ab240218c48e390f3224e0d3429e849f0dae21544cf8b310f1e2a0a900c6f90de61a741a6853ca3ff28648fec6ab21e6100435e86f30c622614534c85514d1261630f8623130947ee2cf863d22dd28b62fe8a2ca3f31fdc8f18b04945b28b41af8a0d160e2c0c4cb91f78d5a47924e6c9cd2396273a8bdc7e50f9a1f0435984a10a9645ea8fac6cd066d28b62fe8a2ca3e71f1418d84e09227478c2fd8912a17b1aac85e51ed8b3a187c2fd85bf12de1fac3fb91e2945b0d7c51686ab1666268c3168b410daa20743f785fb229a2ce2529c3090d2e1b4c28484c1232e16fa516c35f14a628b28f3c48b0b25294e36b86ab14a61b5c3558401133e188c41188030c462cdc8f185fb1661294e30f881d0fde429c8f38992945b1aac87691ed130e29ac316881d0fde1ef451683b31dd6294c25786c120c60d4435385990b7947b687691ed142947c6245858ea3df1a941ad51d1a3a228728f6c61f0d5647ae40e87ef214e28228f4c6bd0de529a636b8a690b3e208c35e88030de618c43024bab809a02824e9c9d323ca2eaa881c3a52205479e35591e5843a23828edc61f23b5478630f83b523c1475e017801d23ad476606880bf23b1478e2cf863d0c09260e3118621130547862ce86d723bd28de1da8ee4886728dc4c2808910621ebc21983af1451477e40e87ef1dc947763b78308972711ac06949c5972618b431589c4972727a43178b92a3b7188c31089c0a3b30b5c8b84a398d56261c5358a390c5e0ed404488310f5e10ca8ebc3a7073208a42e551d5809a02728e9c7f30fea1dbc3e091cfa39e0c228e8c63d142d473e34b84c2a39b1f0426251cb8c7a21528b8c45f22e110be23b842ea393117c20e476d8eda1dbc3e086df0d22130a8e3c379238b1b2437b5035a06a13128e1c3b5118d470617b9080a193152c86451bf9d0a3a0c1f28e7ea37b0ecc57750fb964a3a7458c48e18dae167430f88d79db616fa433c2cb0d09215636b859d0c3e43ea3e7c07700ea2384433885511ae1f3c80a51bb80ea01dc6688cc70bf201dc03a88b7216a174465e51b98d8e1a9a8dbc45f093546d635f85f6a3671b2c2fb51b188be163a8d7c0cf071546b60168422a3570e648d4c5210999469e08e8efea34b00ac016827d01a2108a8c9c0cd019e464a8d1c2c3234307541c4502d8fa240b28cfc02b1e314676011919ca02f187c80b519d8196108a8cdc3790d921bea8ccc24d0ba9465e3e087f2a32b1b142fb519384fa00bc21142e1947a0b8452251918a3213f20c7c1d3021a063a77fce9d1dfe41ca8c7c0f7093546361d98b88a317142427e42e185c22922882d105084546262cd86251f0d409e288902721b9461e284904ea30b3abc86e47d58faa43728c1c8130ced460635886370dc90b8652382e1147d2ece86e8b70975b2eb45d9517f81f20b7a5d6c637175945f619d8a889ab319d43388d58975f18d431e8bae973315242a58b98a1bb128c86e517b897e137c1f2857ea2f312cc35351778d7a3f928bac05507994036245900c8f9f1f3c81151738bc23e8a8b8c46b0d0944068808174976318cc5d8516f87a2174a8b6c2e70fd145ae35b8ed6a2d30474839516787663baa8b2c3db0bed458e28486d2a0db1adc8365161878608942e5515f8c6e42828aec3cd088d3ce602d8f38a0831aa4820515b8daa41528acc5110a162b928abc209058209f2893c6bd0ded443e0e581f4a0831b5c30f859d2081406e36d901aa1db1b5436b8a708bdb13bc2f64ff383b63fca682c0df224d33ae6828cea885f0ec421750ab88c642aa415c1c7105520d606f883485c318d417041c38386443a853c61f21d941960f790649f77116c85340d981b23eea84bc0f9212d427e15e909ea15307448544f7981f23de27fec1c51ff914c625285308863189c218403581b200d2132c2af04c920ce2298832905b0ac4416514380aa450a202c44b080915be0eb856e9ca3075c72850db8c3a436a38bc2c90e2d3d060ee8f40a15b03b4856458b83a2162a038c0f100e145562e888b6a007075c80150cf8bbe433a14ac2c305290e76021839c9d3f075c74f4ef38c1a3bca754c2c11d51061e0c3853ea03301dc03c9018a2a711c416280d2a2a311ec2bf514f843a0a328a6c2190c5a41d28a5c2bb048d1c6638c8001001a3e4a8a4c24705920aec3424f4b81d23d2a8a3c201048945163528336a20304840bb4f8988d60b1430786649b4707fc8804ce38abe418a028c05102712e5e6718b970c4e18945c94b9799c62f7c3158b9699c71874310861f172933366668ce31b452e1e8a28f89170d451631b86351709) (ReplayFast.packedGroup 6 0x7442b8516f839e0e225a8c6ab16a114a62a4852897e32fc482a513786d62812876c4b50839362631a849c9b0b0ecc48a4c199b1230641f68d84a1bb416426750d9817a02ec1c550d583de165a860c39707bd18162ce8604a143128c2508b0ca0d718cc8b74be197c2209281fc0bf0ae540be1d988ca89230ed4248502b86f6194c37a449187662d22246c4910de5121e246848701a5409e18d880893b71b5c4ed500d8d961a9c2d8c5b1226d244e48980309ec30eec2684f4b805e08b279fcf6109c114ae34b852a8f1b15143c64f29876a3ca2768ced10fd53ca61d98b4a971b15345c64effa24e3a142b54eaf876a142c52e4ead8f461fca752d06b1e09048e23d812290ab215430e86230c3e27aa5dcc5490a962ee2749c521099d26d62a489b4922b1b5c48a48d5843a235414687670fe93a3e86c867c97931b6436b8bc89d1343948c14e878b3e1ae431982370ba93a167808471224d37b62b1840d0a7d37ae234856a9bd311ac881842297af00bc25c44c38986465c8754a6d97ae29b24e2d1db1389238635488e09a9f465c2e24d4d876a1be26a5c0bf0ae13526067849497c718c42a291e8948b206c2bf4a3d896246e2294d02d0a5128ce167867885c328cc51e8a4508060b825f0cefd0a552f7e288902f1dd52f5e3e987bd1cb12f3e2a5918090371f9440d4bcb88f611dc5784bbf875e42f25d9c7dd10212d462bf87e10f764352590c46908391e3631886f28dfb1bf43c683b894e31a7c37a4a6d894614aa535c01b005e0f22534c4a32181299623e82cf20a92986167828a94bf11a42b84a5d894242f252dc47b08fa287a52bc41f149311a423591e8947328e452f854714ad28e62a58549149527d605f856a93e727cc743857d1bd927ce2bc85771bd127c66f58e850af63a224f6c2fd05fe00c24f4c5ad0425277615c827693b7209477e8ea493b31a9434e89d386f20cd24c2c9850c4618744fa49cd80b63cfa4ddc47f1e5d26d62a58b0c930f11bc1ed44338db210ca4c2cbe30c5227ca4b8c4df0f921f4a42ac8550c5218944f4485597be18b44f8478f8096026a3b5ce8f1d260fa464242e990aa1e3c50c82e90f1e17f4254853d069a449c1af876b0faa2cca3b5c6ad16821b5440e876b0fde12a45998983134608744b84983823225de290904c92e30c2434a85c30a4240aa481c9730c5a240a4b5c4a50a511e3e3c7885585d2296c21183a523551e3e17484a90a7a215435e878e90ab0d7c2fe837d0bf6215248acedb21d5215648a85fd0802285435491d110a924562fd82e90d5a1b5c4118803103a1fbc25485fd122925a62a58b12922b10048d483ab21d62cdc8f18b3092271b34487c5b30d4d243602580eb0135241606891ae8edb2bec04489a689fb187c311890086fb187c53642e985d22c1c2fe84fd06be2984174876d0bf610041be86310d5a2154581437da3b20df435686d7080224144e6862323f22092482c6ad13a513f62fd82e914c21db41af91d91482187c3548401148613f41be863114d113f63548401239629221dbc63d23c63ca485042eb85ee0d6a174c3b705d21db477384010d7a45dc175842309fa0d8450c8b2b16422c548d3893891ff1a7c1ad43b7876e0bae3b682ea8df3146487546e58766429c28cd03f0fe50ede1db876d0dc90ede174876d1dce10041af86bd22ee0d8437984230c6213f48fe86ab10aa24d408e83b689fb0e9427e437d88460e648ce80830df20dec1be80d3091e1a140758446876f2c9c5888eff16390ba63b682e905d70bac1af851885d317f43b683b705d210041af88ff06c21b54355897112d6240c4b990dd0c5a3aba47fc36112f913f628d84fc91ef0ed41d98b508fab18b44d147cf8a220ecc25f43b785d21db41af85fd076e0bac28c43b786c21004482861f0faa1f3c2ce861f0d5623dc8f685bf0fd60edc47f47cf8d561f3a3eac90f122a24343ea8912920b1b5c355896d12ee25a44f6890085d7117c17548ff91fe47944b447cf92ee479448246e586be260a2c9c63d0d621b92219c4a321790c161828eac85d31db41af898305d10ede77e90dc85d7122c20f42e9832e10cc200876d0f9e0d7c3558593023a261436a91d90846107c017802d003a0e64118813905d2122c59989870c5a08744128d491dfa0ecc5d98b7a85d347642118399071e1b5408e8ee70802146459989870d5618b410e881d1a9a352c6a48d4f0ed61ef4227805f076e0c2434b82eb05d2130437f84d90f2a447a4c3c11d13ba278c81389b68a33476428c841e930b1aac5e78be113e61b6410e862d103a1dac3de918d239d164e355840114ba43b45388a6b130e28e431688251dfa43744c28a6488670d7c3b6898314c20d7c219876d137626144da45198b2647642118519201926d608e86ab0802276442a863d23ca10042fd89b513c2409c4ed49d98dae1aac20089d90c4620943fb91e30bf62f1c5e9902716fd27664ec89df204e26ca4f6c623230926ee530835f086604743b689bb13da26168ec898493771aac36b861f103a1fbc47090a7043a26ea4f6c6d70d563b9c2008bcb13da2f5c8ec84a30c463bfc211881d177e0e943de86c123161302074c0e9013529b6311899e94c31db420f8a5b86be4762527c6c10d4d2616211900d0916164c28cc01d1e9510ce36b86ab0866187c8f544338dae)) (q (ReplayFast.packedGroup 6 0x32b2654cca90506358a56bc6d90db62b5a6abc4271aae10ac6504427885a109c64f522f88de48bc2f9802f07c5496e226857d07d61212910c0ff1e49101e2138e0d0c061ecc3d384069fbf014c09c4e0d884e496a6c0c71d19be00441e94d719ae236026cac113031934ee31589a893b7148c28d85688c4318844ed4d39818202dc0fa48898db61b5c4444d3588f61612625cc4b0d424882666cccd1a7134ae1e09222996303146584cd59c1a34aa669ccd31b2a067469d4c1f833a3352605cc1f1a6930266058fdf18120a046064fdf85060a1461e4c5d816e3f7a625c0830102186261dcc4b0c063172265c4cb0799302e6058c3b050e317a180c02f005a0c02619c3c1186640e2487c6c5121d4ace01684b525631504936853a9f9302040418fc8a55f03ac04e52ad8b5a087c81c52ab8a123b3a7acc55f1eb14aa62fb8ed90c254a9e1ce816c94ab0c747c84a2394aa11f451152a58a6e3b4a546ca8d10393b5e76b85bc9f0f166c7c348218b36208248ac61f12294a8e2d78614a54316bc32a8614a53b17dc94e83230d4d4a7e2758ed8a53b0b1c889529b874a14cc211410b821600c294cc4a9099e44fe2a0913f0a754a5678a9294a52f310c1f78e1ea52b0b1c19182409cd70fcc735529387821332914c47124514a4632a91e89d1f189412d825d1d1e17120c3c415030d159e36385670ded4a3e25791ec9e7f268459c8263157d3b963598f3f1e091e4625086b30dd2152c2858f3e87730e4c203879107713b46251859d076a3b942018ed0a51b014c2664ef9918e128477c528b86d60bb41a152898d023e22322c64520114a1e0cf819919794a1659e8abf06d62a12941c2c704814a060dd80e30e4549fe330866508e21bda6cec46107c1351e2c780f70b21337635587e6998b33140ce819919b93316662819f1b3934d669a8c9c9a5b34b46494d39994634e40cd8d469a7b34cc0cd8d409a6b350c0cd8d349a5b34b40cd8d3c919b180c466527d806e01b293dc3ef1c6549e68588274a4ef07541ab8feea4eb17941215273a1623bc2938c6290c4a26ca937c11102ad49b60eb818c997f01e403b8cbe9f2306e47c8813e9abf0c646af4e3b863a38ea935c0f309360e74249845f08893e2e19d8a1293e7038c7c549f193e627c2934c20905820902933c0f124cb0aec16f526388ce0e7c1f14fd187d63f42930c45d08a215fa92fc5590a7946c616482468aaf155c8d8853aa4bb151c2c0525b8896120a92cc6a10a7a15041d38b20a4af11a420d51718d4a1a7c2804649a2e2192430952558ffa2112929c0550731494650e833b15153e5e0728f96a49f3c54122524d8bd615b2925c2010481490e22c911e9f3303cc03081dd1f31486e229839507a5463613c82750422184a866c10d1ca13e0e0e38f829d1303cc2c3918c918316a430a489f8c8e1852439c85f10e60cec4364873911e230427f8ecf0a4215148f4889710e6226a449c47d0c4a3a22439d23f00ca018c19b86a5219a13fc2a288a500ce01842a3889f2436224c60c84dd10e5224e06580c9075e0ecc4499243115949262908ecea48f08dc2ec52458f761e7a90dc0cb0192008c00a83cd243614ec2fc85fd082a1992921ceed0bf217f433252418b5e407291ec2f7066d230646084ff247a229291fc8a509fe1af436088c1247b152c44d523b82f63db291cc2e7068938ee18d8e3a9eaf036c0f28f5700d935c618d83191ae148de08e84c4a46b41bc2eb523389ba2062918c7bb118d48be2f99184a0e31ac4838409981321112302c61f0c0943ae30f90ea95b31b5456c4adf8daa2b7a8fec6c31d41303e02e8c0e9e4b016c79250078376401a66fc05b19bd3e4e0dc91fc9a0b0fcc01c806c903334141f68ee3103200440018f92980f01dc6034f0d808e3c32698c6a91a6148b635e86f30596449a1e4c053079148ae35e8ea083e319440f85229857e426a913c0cd019e199a912c6151d5217da911c07d01061112910c07f01061502658c07f010603047d88cb0a43f052c19b521d8d3a1a7c08b521b802a008c1e45219a2de05b290bc243066148560e781b2a427152c41f519f825e07bc28f85910366400c267508185de42028bcc64b24161a12145c2630515397e2aa906295bf1b6c36b8ade95b31b6436d8ad89c171b2c8bc4d0984c247aa680d19f04e90e66041839899e333c472f8d09050a384a678ccf105020a1c6804cf199e20a0c7054faf9f5e14fc908c4630ae1483e05b80c305ad483615c8278a1df12bc877520581a24812905c2b9057e18526a4c0bb1a913dc60668f70a413472c903c2bd05ad481605f82d681b300f406c5203840609ea900c1d51e314046015901087330e6401851ff828200243d251fd81fe05028fcc60304cd47b61d2841aa07f02ec81f51eb8c6218528f2c2c70485297e52f8540a3c711b41ee51db89ba301a8ebca7f0a922a02736cc691cd20fa47364183830614f28e8c6cd233a1a9a8e7d1af0d4d47367f9816ca39702f405d8388a06b1aac81a46cf8d9e45e28d7c2f305ea00c28cec2f92339469e8d38684a357076c0ba51a7817a02fc335519d85f600c28c6c4630929462e63284dd182d4616164824297372e645cd501b950e18f45424ba18d5a406a5cdcb9b0a9a2e8238cc05f0e31460e55a836b14f51dc63b888428217042408586a6a2ef) (ReplayFast.packedGroup 6 0x6e403082d107ca327c1ea87991dc6051409f84dd210e499c16b8ca503ae11a41695281884e323c0dc805f06364bf4650844d049a324c12b8c971ff203c415d8ebf1936006c1c883e5048617342f283d5194e1e643ce82b71dc64a04004813ea5fb4bbc97dd11f25730aec7be511f84ae325a706c31b1915109e0778e0d193a109c653911f192e3dd615f8f749c1b03bc95c8c931c1a4bb297cd133194d4ae607792b890eb071402d831f00163d247aa8755001e08e2005c009001621d2885c2a305760af46498c9903fe0c7c7c6c2390e5a442a773cca7017a114422d845d08ae328464e8ca5193e4a8c77385550bf63b2a4c3c1b90376322c1948c988f6f03e4650844b089a113c2288c9f193a3294653839f09f6261a389c0f1180603e465080bd04aa324c38992f904851c4e0788c0304aa324c05e8713193a4bec121471381ea323c0788c03037201e402c80f91942035405f80bb07da206426e927d09aa329438587130e1e1e943db90fd056232646538fc50de219b47c68570a5f700bc05f83dca5f3112c226844f193e327465284f924c517be163802b022617bc35386cf0d9609222f7c02b058e17bc12152f781e64ae679e92b8a5eb011c95c51ff8f6a1ec439591fea5e73cf475f8c91003a4bc697692ef849a324a976c5eb20fa0f72972c06101e2034a7abc0770156000464683711eae4b6619f92c3832e0632019c0d5017249f40368255192200cc64982010731420e03480f502da402c0a980f91942035405f878b1f9632747c283ed0f3a1c4c93e806d04aa32440198c930b924b4a3c5c0f9194203d464780d5017e02ec64d908d1a0a0fcc38587130f161edc20284810a4a15d42bd856b19493ee60dd82a90f493bbe1948c990592402c0a5814f00c60c54041846b01a603548418ca302c2323c7dc8eef19293ee60dd8079055e02d47978785032e3ee41b88c8d067e063287ec079055e3d22841c0690a1205dc07a907f84ba325a805c14f00c6112483f8c0321fa4b648058c9d08a6116c8418c9f194e324c04182c901a5402e0a9844907c2018c0a9907f21fa05dc9618ca11806178c653845708ba327c652808304aa402c11f8c92a1fb41fc601815321fa3284226844b08a2327464f8ca724c617cc97450fda0fe300c2248153029e018c9758c9d25ca1164229845b194a327c653858704aa020c2b8856b19261b24299832705921a9c06990fd0c1617bc247927ea5d736741ed86cd1fd20c9c974c255192541fe0b1907e9e6f0a9c1568c971e6e3252973c4650de2161c2b852e582a6053c031844908a6116422d8c9f194a329c04186f11daa15c42c392d8a0ff057c972907f19414b960a992c2a5b3054c96c817701e64b0c65052e39db2327a96cc789258711342258451193a327c65385e324c541fe83f80f302ed41fe83f8176a1071124229845b193e329c04180d3057e094c64b507f82a6053c03184491d6a3274229845b193e329c04180d320f70b2415f8c931fa3094464b4f7b9ca2323275aceb51c1b007475f47698736420a168c05f089601ec0718e0d07ca0fac64d8ca300923fe464b92df1ef61e943a4876903d211f4168825104ae09fc6498c910b923e927bdc1b902c6322a706c0e3072a017c225807b00c2383464b92df25c61ea43da8f49036a06ec0de81b9036e32646528c8b191a3dec92d92ce9ef701fc225866d0ce6329c76a907f0c02102429292c3031d38360718395089601840788ff9211a4b646528e0d037606e40db8c99191632340b1807f19463b547e88ca70f6a3d0c90d83d509aa174483d8329192538367fc8c9b01e2038c1ca805f089601ec97283d51e861ed47a48e0d05463dea972c0f10b9a3cf475f8c91003609348528c92a5b33fe484680e3089615ec24087b51e864b62971c44b072a3d0c1ea92e18b9a095c6488f3d017a42bc89452dd80f60f9464d8ff9192e4b7c9688c8f01c6113402f81bd0f4a4b7296fc2a3054a0a9c1558c951926329c1049274a5bb4b44647857b037a038c96dc74903d14b6690d84dd09b2322c967c16319454b1e22c92c71949447e88f912984a2324a88fc427194e0b242f290af1f2f095c6484427a59e057c64592d9192e0944649816b1946116c0778ff719360f9c88f87991e863b8c3da8427062a0c6c64c82c72251109e0308143028a421c0da81c5038e01fc64c8ca5058e3e640698ca108d2109c7cb52d9a59e116c7fc8c9b02d6328c1f3911f0f321e6c7a18ee30e061ed496c8c93056a174418e8239001e050a96ccff9193603bc96c831514594b66077910b028a32340da80a5038e01fc7c78ca508d2118c9338c9f194219b470652d79f1e4b5695d8c92a59f4b3c0af8c8aa59f136c96752d3840244c2968c3ed07d6300c967c16b19453bbe3078eeea25344a475f4a2d945a3afa39bc2b104ce1cdc32052cd88d24a6a965c14f06694b261498f709ddf3bbc1af9156a58f114c2268c9f1942020c7cc52c5836a06e40db92c4a19b433464652c5991a322c866c537219a4b0e08692c186c23c6295fc25d18054af685a8c94a5773e9c95cc24d19214ade1a583671de1430e2f090c2a56b034c0f88fe508c61a1256bc6d715ad13be541836b1579139e27784e70d4d32b64c4898d06d6269a27cc4f309f23c52654ca8106d62aea142c0db03c90a0665482850502)))) (q (q (ReplayFast.packedGroup 6 0xf947a341cb856247e20dac427191e0b4464f8469010601749708c9701e23e3c3408c930ba2329a0aac0f308c601740aa8c9718ba3e3c97b8c9282ab3edc7cb40b5884e02d41cb839f01c203cc0aa81b502e1038600e8071192e4b7c2138c8f01c20e7c64f807b072e326c1d0802d00ba32842208d570896072c651857d07e2120446287b30f621e9c3d28fb9080a06e40db8c990a4a322c6468fc709f6055c8e09200839741e42f59128836b13ec75a4155888a3a2205ad1e3016a05462f58c92816b11b41ed84fb191613cc26a91e30b9a018402e92f7194202d406f85dd0bc6179c65382b5180e21d46468c9925ea01fc1aa81131d7e474478c80bd223102d697b8ca108a24be2035c7031b4501760da806b19263f6465080df016a1e146018427191e017465281db03ba075c6458c99191a421c159831f00ee3c9423a8f9080bb3f6465087851806109c647857b089e037c0358c9300ba06d40a88c8b03b2074c64c8c8d056601dc3ab41519fb2328422787851806109c64780df039632740358c93019e05440ea8c9905660c7c0aa85cd07c2416c26a8c9f00f63ce20a8c06b19261e146018151054e4aec64b4151991a01dc8438fd91942113c06f806b192606d418e8f24816b3f6465080b50896327c2278ca5039632740a8929f194505460358c931fb2328405a844f194a077464c81db19160c7c0e88c8f03ae421c06f857d1f2102d67ec8ca101be303c64780b51932076464581dd194a15ec0ea908700d6295464940b59fb2328406f81510f0a300c8958c0f191e01ac649805d036a0acc05a874f02aa322c0ed9243994a15ec0f4415580d6324c7ec8ca101be0acc0e58c9d10ea13540aa512b9fb2328406f81cb193a01ac64980cf00f601dc0558c9f191a0e7c0e981d51916326443a84d507b544762788c8a981f01ac6498265884e20ba06fc0df01c6099241ac427191d05462e687851806109c64781cb193a3f64650806b1926033c1ee83e120b60e5c1d084d5193e110403d908d02a2322c6078c9903aa07746468543194a149c5a441cb80d6324c0e5882f84aa300a0e5c1cb1916058c7ec8ca10396322c0e68c8f03b632942bd8ca30b2a0fac26c815116c1072e7ec8ca1089a01ac64981b50396323c071882f09ba32940ee81d71932323484382b3063e20d2417cfd91942072c64780e3089a20bc64c81d5191a301c0358c93054e325c7ec8ca10396323c22680e31032300c03592d4905f3f6465081cb191e11340718819180602ec79e92811921072e7ec8ca1089a01ac6498427039607440e78c03191a329464c80df09ba20ba7ecc78518063edc648806b25dd3e861cf91329f3f094c649478580d64ba2389c0cf0176126a06ec0e101ba09966478427180507de2f5824282ab033c05d8fd91d7d01ae0da80bb019a055464581d903b6073464c8ca5191e01ac0fb824702c6328c8958579194e11743718ff70bd6326c88e8c9c83ef05540a78c8a82ab07dc0aa806a83ef0334120801b01763afc035415582aa17342f285eb194e327405d8ff719360c542138c8f03ee32847db92fb192107de22d839101c60f943c283d519321e640ea81dd1dc6421c7c18ca482ab02ec0668f9e80d70334601806b215e4bfa035cc0300b206d405d80cd0b9a17942f585e9194e327422d806b191607640e981db039a32646468ca5191e0adc371807701b631ec38d872119363d3c40586430cda0554120926903ee3254132827f059e0b6c64b4155818e030411e825b064e05543b48c9080d7179465385eb193a116c6018fa100d632940e887129f43300c066824104024bfa389c713191d01ae64e84dd194e17340da8315028a1cc43ce8fa107b201ac00680111e4a0aac1588c9725923252895c0cd029e44aa88ec4d92486154c3ec87989f4313741eb471398061c4c97f4785836a0adc22d878509ba32940eb8c8d210e20d603b8f248f0b337c79c8079001a32541ec85cd21691c4e60180db019a080488e90af193a17342f28ca708b631ec64d80550b9244c2152c6cf07b504f60ef813b02d900861048c9500f208046488c8b054a0b1c26e8ca503ba07dc2e680690e2600843c28c9f027a328407c879584b2325a3c2c0bf047a082410582c703ba16cc37f890f07151bfe30a929a8043324464584dd194a07dc01380210036034c23184691942327c09e8ebf180504f61ca805f006e3e1441a8795027a1bfa389c5e5041232541008c9109aa00bc013802106e6327426e84db194a328c2388ed50de2077438990a925ce03ea152c209192a080464884d5005e009c01082b1194e0a9476a8ca509ba32742f9837388de0f8a152c2b1194e0a9464b85e50e250dc60ec8156865f0cbc95c8ca0865f3fe464d832f064e433c3538427191e0ca464c8987062a038c1b985eb06e20f9464e437385763e8412143718b9a17ac2f28c9d194e017c2268391056e0f543cc8f430f0a3d241b9837100ee1b8c19f8c8d20063292980d0b325ff096c6484f998036090a71ad28119324bbc16380f3084e323c0dc8c5d1e363afc7cc8c9b003632941c8824309ba173471a52fda50232642138c8f0372093412b8c5d1926325c7fc82c701e228b475f8c9b258e0c5400d8391048617349338ca11f32329426e8e359c6a0512933cff919360e4418a82c7258e03c42138c8f18ba) (q (ReplayFast.packedGroup 6 0x32740538c930ba202bc64581bf01fa017415c82bd192a32640ff910b06820c7c3d884d509b620b42938ca519461d4c06f87331942395c0c045f5800a32740538c930ba202bc64585f5063a17c22fac0af1916029c649831d0a4d17c60028c9d015e322c07e801f004a017406a80df01a63284231845f194a20ac64f40a7805617c405380dd214a325a053c5f5015e322c05382c719320c6c23740a78be2029a367c4630b0e15aa2fac005193a007c012805d0892116c22c844d194e329465082c91f36034c079907f180517c60bc8005193a02bc00f8025005601742f882c70bea090418a82fb022e12dc259846f0892116c22c80d3194e3294378903e8beb17340028c9d015e322c07e801f004a00ac02e80d501be03740698ca1192e118c22f8f63194a327c18a882a8be302bc0bc921d005617c406e8c971ec60bec19a45f19932179465382690a4f001464e845b08df02bc6458077037e119e07e80131e49050e057831d1915001600280af191602c42f5814282a302bc645801f004a01740a84143805a050c1ee41519faa03e464c8f8f063e324a0a1c005062a02bc645802b01a20924058c31d19250016002846d194a02bc6458449038e118465080df01fa004c2338c9f00f63c92002c019000a32840588eb9180502c60588c97005a0f74129815081630014650802d07ba0f6c00f802500ba149c07c88270e9e1e5c7734005805a0f742e683db0026037c0588ca509d6328c05a8c030be2050c1fb8c970e5e3b8c23787030e22324c0368005047117c601683db02863b8c38885ef1f3d02c606f802d07ba17341ed84b309aa02bc645801301fa071c2278f5500ee002c6468c93022602c22f7c0dd1a0a493464d446f8056017429382bb0f4e11ba0a1c0af191603f426a81428a4f02bc64580fd005a149c15d82bd0572324c64c8c9507b60f7426a85cd21fe15de3968da28a4f02bc645801301fa00b400f802500ba034c06a80f5191e06e47928077191a044c08a85e688df329c2f9824284d302bc70641c18e721e1c7f640af815e070483d8ca6838302bc2378c97057a0ae415d8c99192a324c0e0875304d2173418c8da284d307043a980af08de325c15d8c93057a326415c8c9504d2327418c882c84d302bc0688fb28383043464680af08de325c15e8c99057232541a082bb192607fc0e080d1002603f40168f4f0e6609a40c086010c0614942118c9e88df4afc05780bd00323afa0e0c0af01a20434646801f004a06dc0e08c8f1932109c84f82c718063e7c64b4373a5ca20ba159c469193d09961328c8e8563325c157c25318050a9e37586a6854b007c012805d01aa037c0698465194102be05782a3992607e6126825104aa324464b8fa7180502be0a580ae816317c42fa86a6815f00ac12040ab8bbe1a9a009c013015e329a053c02b0485004e0558013054600ac31880a72012090a053c013054600ac12080ab0562325430882ab192e0adc64c81f9193a004c05980b1014e0a8c07e802b062a0bec194832b0d4e322c25b82430b9a0a94601845d24ce3282152cc7b027e326c7718eb722861c446508c9107da49f20fcc0ab002607e464f82a7054a329a153c02d00561c5c2f9860b05f60a9a152c2a3002600ac15285eb04910a960fc8c9f08ce02ac1588c950c2200b417d82a483f302ac009840103f20bec1578c9906520acc65382ab192e433c30942b3805a17cc1b984b30bde045a157c2fb0156004c01682b7055e329c64a85f30c1a0a9e367837283f310040558013054600ac1248717201102ae00980af194e0ac464a9157056e02aa0e1c3ed25ba300a057c013054600ac93a401399260acc1568c99192a0d2c64982a7192e017401282a300264b9460182b31932007c84f8c8f0aee32841568c95056a329c05980a7005a00ac13e860d0706409417d86cf0de2157432a8ca502220dcc64592331939004e64982b319320a8c02e801307120ab464a82b301570d2c64c4013856a329c2358c9f08de32741ca8471194a007c2bb8ca1055a32541538c970566326405980b1015e02ac15180fd00561b8432c827704fa0a4419f8357192232340fc852703861cd439d80130fb600dc2a88c030af620d22bbc2b5194e01742328f368abb1bb430686a68a9f15dc228805907ee2dec2ae8ff5170e2e245b884850a9e1c123d9c60319291ec615a84dd0ba23e323d3c45108b6115c6508c9d193e020c4134007838a016c06f800709ce1c2c38787930e4e051409f84d5001200443c28ca7245e3274226880f21fa173495e44e781be341464d839b00da0fb41fb8c9d1946433c2f584e707bd001e0e2805b01be00040038003006e04fc64887310e5642cc3ce85cd101e32742f98ca70f0b114415b8f4888bb03e475f845d0eaf4bd4649445d80ba018407c8c5d0e9e329c0aa8ca508ba3afc00e8fb7192228b49768315065e327471a8c8a8e9f0afc7ad44d9a1fa3252240c0db00d907261f6845b090207240e381bd1932322c64782bd0e9e173426c474f857a0fb422d874f09b303d406f82df02c219b465184d90aee3af41eb474f8ba2324c194914a8903116c15880790e9e12042e893011925120603c82b108b6017c06f87230f3a1e9438583ed09011d3e02f80df0e461e743d2870b07da1734240d125101d101606f805f084e3fe46478c9b037a) (ReplayFast.packedGroup 6 0xb4464f81c3028e060464b41c3991e01740de81b7219a32920e0c00500ba055c7db8c91223e060619792d482f3109c64780b5194a06f40aa8ca101e63ad20aac147192e03c4979414782a2109c06f8473028e32740b180b5194a16542278427191e07a43a492df114e228c3d24151884e323c2be92ce828f058c8948427191e0b4464f84270106018400282571922080479e8047006202f41d2924b21a205c20a2c427191e0b4464f8163191605147a18147192e055464d92e102a10556030800500920e641008f9682a311341f28f5c828f3e9c97e8c90828b058c6458427191e0b4464f808300be01740a38145192e4b940788fa7145a41f464885cd2502499c64c41458e9a109c6478163191606e4226805f01be001415581e91e9207942bd8077032e3dec6524143a60211b464b814307c6135427d84f9191617bc38587270289051e06f82c705820b2464c8c95194e071403c8784828b09141218315058e05140e28c98828741e465183f701be00bc1c78397073e326c64f844b216a461464a8ca70ce6101a08ac25b1922179485940af9fe63292053c0370902323c12c80f5192d029682d8fe70746184a035c5a90b95007e16485e521e9004e15d8013193a090c2e6805d0bca329c3d38c7b01be3df46504013857607da005c13d191d001602e8025003e00b40028c9d014e323408981150016112422d845908a611346538ca5193e328429b84230836182c35386eb0ade121c16482bf1926325c0aa82ae8017029465381811926002c652801f004a004c647842724520ac2009c06b014a329c0bc800b194a050c0e080af1916004c07e81b90e3902960058ca500d6050c0e080a7191a001464e80af1916004c07e801f004a01740528c971f5632840a38c8f0372206460192e508d2327c03d871c828f01ac0058ca5003e029c64680a5192e3eac65081c10302324c0098005193a17440128427213603d49688c0308d2481416f8fbb049e327c336879b1922202c14887b30c8102960c0912880d707040c08c93000a32740578c8b002601ac0e18ca70ba221d464c82bd1fa101ae06881c10302324c0058ca5000a32740578c8b01fa029406f80dd1942325c0a882bf0572051c6538c950e5e174403541c38382060464980af1916004c07e82cb058a326464a81c5063e3e520e0c1811926002c6528005193a02bc645805d09aa136c65181c301be03740a18ca1192e03442c38151057e0ae42b58ca7192a17446d18c790381070e0578c8b0302324c0e181b904c9070e0578c8b0302324c18e80af1916135400980fd0386071c65381791e49071e0e180af1916004c07e8f25000a32740c08c930ba218c40058ca5014e3234016801f004a017403c807b116e325464f84690a6e108c069903f0c2246520e1c1811926002c65280a7191a001464e802d00ba03440e1807900f6325464f82c50a6e108c65385730c2217448ca88b6838702bc2338c8a8303002c65281c3058232541648ca700f2004c15d8c9701ba02bc645805b058e32640e287230f5607043d2874901a203f402e8181191e1c740e284d50ad615d40f441c1814e32340028c9d0a4a14dc4198c9e8303070c1608c9500f2004c15d8c9701ba02bc645805b058e32640e287230f560b2465380d1001632940538c8d000a32740e084d509b6328c2c481811da6327c29288328383070c15d8c9701ba02bc64582c7193207141608c9500f207020e1c0a7191a04540168019003e009401582410486177c8e8418188d24a920a1c01f004a017406a80df01a6118c650400b8056002c6498143058e060418a82408383004c07e871c8303002c6498143058e02bc64581c7000a327426e80a7191a0454089801301fa00ac7c187310f3a06047aa807900f6003464a8c9f07b20d5c2e691570492184419586a6830300ac0c041438016324c0158c9904d2050c06e8c97057606062f885cd0485050e64c8005193a03f40578c8b04d23e0c398879d0e56002c64981c709ba029c646811300b6004c0158f5521fa003464a83d9058217340bc8249194e0cd482186c90dc6237a005c14304a2325c0028c9d0302329c2e881c1015e322c0e384dd002603f42f8800b1ea907060028c9d015e322c07e82b9057a325464c831f0aee3e0a0c0c251192e02bc64581c7000a327426e801301fa0afc152871d02f3029c646802d005601e403d8c95193e11ac307827d0316108a053c005193a02bc645801300ee0dcc64b80dd014e329422c91da814f140c64c8373192e07040538c93000a32740bc92c7055d05e62938ca70a063264378802506e6325c0e0801f00ba03740e180d3015e322c0df807702f2016c00980fd005a006438d873308de0c541c6833f13da060408b8525096640fa237c373192e0374237450386e6325c0538c93015e322c18f850286e7149c65380a71926009402e82bf054a0dcc0e1c527194e02bc64581bf00ee001464e805b00261124235847108ca1c8c64f8ca519421e741ca84dd03860f4a281c1c101ba029c649846f000a327400f802500ba112422680d3194203cc15741c181ba149c65380a7192602bc0bc921d191606fc0028c9d01fa00b402e80d105960b1464c8c95063e0d040e0846f03021164229844d0a4a329464f8ca10846196c2b98f4d0966140a293c0a719263f442fa80d1000a))) (q (q (ReplayFast.packedGroup 6 0x300c002800103f2324c00183230656097412d8c971922080405780131935000e0198c8b003e035405e800d180609041238f231922096464b80f901ea17ac6508c8f193a008440c40018066322c00f80d5017e00346018059193207140038c9701f232840008c93063e093c0018c908003001c64b8001193200346018f21192200dc00f93010066322c07c8ca1038a035402c8f6324d2082c64a85e921fa1c3c273400780020034601825904a6001c64882011925001e00f80bd001a300c12982411925000664c80a71926001c0008c9b000a01e464a820900f6327c00f80b924a632440068c030f2a00cc00f800d01ea05b2000c0070012000418a80331916071400f80d5001a300c0388c9701f232841f98f2d00d9001e18a80331916071400f80d5001a300c02c87a51e921d2439580070066322c0e2801f01aa00346018059000a0174650878901f2323c64b8f35200e323496c8284800f0034601800720fd02be1008768800f007c06a800d180601640198c8b038a3d243958315000a017407a9301191e1b3479a8007191a0bdc9618f2e800702bc3d28f491e4a1c2c3aa8003001e3414036823919360fb42e6856d193902be00f80f9194200cc64580d5001a300c03c8009192a04fc8a18ee319361c4468240a7806608d41984033814e054c01940a781ba00cc0068c03014e324c98086cb0281029e00f80dd01ea00cc00680df014e1e4c00f80dd01ea323c07c8ca10066135406a800d180600141f6844d1f76486c1eb8ca7193e17349448c95055a1c640de80ae8283029c3c9801f01ba03e4650803309aa02f40068c032602173488984f7193a1edc3b140df82ee13c464e40a781ba00cc0068c0303f2324c98086cb014e328c2748f151ec6007c06e80f9194203d46478033014e328c2768ca50af607e4649874901aa261c0f440a78066007c0068c0301ba07e464993010d961c2c07c8ca101aa02e405b800507ee029c6828c9119363c8410083270ed1037664b91290066054c64b801f017a0034601825924963242019c00d180641fc002805d02ae0034601803319320ca49744033803e03d464780f91942037464e800500ba055c805831501aa00346018059037600cc649824f1922037c2e685d1194e1a040a08c9b0f16341464f870f1f1213620a0c5c90bfd037e00f80d5001a300c1278c9101ea323c0dd805918f6326c8a18141192900ce00f80f5191e06ec06e8c9d001a300c07c8ca107da001402e815720160c5406a80592602173463d90831936327c0198eef0e161c3c65387831eae1e1206ec00500ba055c805801f017e003460180dd02c23f2c06f80fb0f164b8a06fc00500ba055c00f80bf001a4bac60140dd803e00340388c9701ea05da058c5e32131007e00f8071801a4afa00fc00d1806325c00f81f9192617ac980401f803e1a0c0fc92651925007e0588c9d00e20034601805d1942037c1f6844d01ba327c7c28f430f6a007c64a80811f1e324c0a2866d090642348a1824f1921007e13080dd193e32740068c0319420fb4058805d03f2324c867801f1f1e186c4668ca6828b0ae416f4141a1fa03863aa8da281bb02c402e80831f1e0a8a05ac80b0c8502c664e920504fe01c422480d1001a300c7ba8f7d05be329c650866d05260a6c64a8c9103f6072439b8ca50c060aca038c071192617347ba8ca70ba2327482d80b11942425c75d8444816302c415c829305ad02c606f8f75194e01c464985d1193a173482d8c9f08ae01ec15a800d180632540ff86030162326c1cb856d07be478c9028ca504fe185c0e5854f0ec2328c884911c8163180c239845700720fcc6ab83930772101c2dd8fbc80e3173400693011805004678a8242801b051c65080df084e323c0388c8b0372016c0a88c9725be02d4653800d193a178c899905b01c2327c65284550af64b6a006c1471942109c64782d1193e01c4645800500ba003426e8ca5002201dc6468e510a6e4b02008c151192e4b7c0388c8b00b6109c64781b9028e328406f844d1e921cac3d28749001a137465284d5016a329c1688c9f08d601740f485750ad615c429b86f1210e3ff464c400d884e323c0388c8b028e328406f8151192e4b7c22681b919be00346c08e4b1e720f94008831519360f647fb85cd017a091c058400d82a2325c96f80711916051c650844d084e323c0dc80df19be02d465382d1193e11ac03c8009001a32540a083d9058a183c39585cd0cca1d340da9242816b054464b92df028e328406f8427191e01c464581b900b6114433980b5193a0374651925b09b647fa06ecc9d028e32840a29128816b051c650845102a2325c96f80df084e323c0388c8b0372016c05a8ca50af603743a487a500f200241288c951f22324c18a926882a303c47d38ebf192200740a892f11939054603892fd191501c60388ca1028f3edc648845d223d037606e81e880e305e42138c8f00e206f465284fb193a0b449628c9e80e301740a38c9701e231740a88071194a11a496b4151884e323c64f82d102aa3272038c147192e317402e8181194e0544038839f25da1d5a0a8c44f0a8a051c64b8ff91936054406f847302f213542138c9d07ca0e441e987991e861f643da8553090a18dc31d840502c61654464418188d60afc9724179800a01740ab81c11942109c0bc8c9d191e) (ReplayFast.packedGroup 6 0x1e36669819f033232ea398ca390e622962145c76705151e2e91b811d06111e260238ebf017a42bc10085f9226110ae68d8e9108563a2a3c3c07500f633223c2c07713991e0e299846923d9054606081508ef30dac561439187221dc602f845b1e891d8e366875f85de0cd23abc4a515fd1d56353842d896e12d40184429874a420214dc429053632cc2168d8e8e931bd42b9458f8ee20c822c2d17f01a203e207bc6f70b2203dc2c742ad8d5a086c8ee82ac87fb1b0c8b191fd126642dc497874b125a128449483fd126e17ec49d847d0b0a231c5ef87bb127a1f842bf85f90a8a24d49488503127116161d9858487fb1b0c85b892f0e9624b436989290d6e0f441fe893b0bfa24d43a4875387661d3e2cd87bf0e9b1fc43d087fd0b820fec12785d687fb47f449990b7125e1d2c496892907a2128418a847d07f20eac1d983af126a24ac3a6893d07fa1ffc89686b70a8a151c8f489310c6201742e9859f12710ff635b84a10f461f043e687e520e6138c07f83fc8e9b15bc4238bce8e971b0c86b45858bf224d21fec6b7125211f41e8858507fa3d9c2714749925a146c4949167125d1cee6f7835a8e73062c25b81168e6f02048a9435583aa0d546ca47359c1233bc1418e108e67166c10d85c08e63299c2a68a4c8e5b15242a38b688e4f16d42db84268e430c746fb410b80c20114085454f839e0af42a7838305de1b2419b40f981f2126a38ec07900ea33f238dc443200a10fa1fcc50d1dd649141fc47198c4e209238bc59b21cd17de14985f68e23143c25285471e15145619d8a7a815f1454057470f9e3649aa385c0ef1e79021604284448e0b073c134446187120af4433438788c20e1a381c243216a0aec15046fd805a007409c466f9ab2354c3378d548df302cc16384d88beb248c2fa893c8ddb3ba47ef45f586d6245a257c55f19c61b1c37b84af0be91b2e35586ad14191a666ca8ef70319190e05e91cb242d17c62e5806b24b117b630e8b32895f12bc2af8f5919c617c4280853b08d63ffc2f690448c8312bc88781f50ac214f2280c4af0abe338c3638fff0a0117d60ea82688be713143e1837286131f0c18445f1895e157c67186c70dee46e40ea8d948bdf43a42768fff20c513be2778b368bab191c7ac45a3821e0dc22cac36b0dd115f61b588088aef11f423c8b8e884f049c099803081ef03dc21343d78d620f5a2b7c50d22f515b6359898a8aa71044959428b8c460a2a13ec06104f9153e15e916e83a701d465f419583a60652295c0611e19149e30f8d4c8a07187c37c44fb8d7e459227cc62d11a913de316914e89e315948de44e996be2dd42a58b6a81bf14dc06f41c580b6071439044e78a6e1d6226cc69d2289132e1638246871b0e341a344c39d5a3a6a259c49317f9129e2a5913c892f15040d58442890f1aec1e8859b046e175a242c7e708fa1f8480f878d0afd120e2cd85a30df911be1d98ef888cf18b422ecedb2299113e2a5844e88b3158c7f244578c4e432a0e1c6270385084e11e821288ab1aec1e8924688a71aac81b444f86d620e2224c51f1e0d10ee0bd8be0884f119400f44218b36174a203c62914c110166a384970b1d0f8e20883bd088905f67fe8f7702f90f6630f87d487af167c31e85d487a7159429f853b03aa1a7437d43b981a6158c32c853f0a763fbc34e86a123361bec345861a87471954804439f8d521aac5ad43978d824a3c35343938c32184c1628668871b01e43af428780a6132a140c287050232aa1b9c2e706110cbe3f4907286470cd419b82c700210b46163824885830b04168850b230e26b218fc6db05da207a168c9ab05831444287918713910ace03686a120750ac628591c2855f3ed430c42ad8b361adc34c42a98c3e361202ec5a900da01ac8708203009a0a5c02e42a58bca46c2151c7790fa214ac1a24193831a064c0eb853a853710a46c34287810a0a046b082871ae90a4e7f483da85230b1c7eb428580a63f3213fc04f1f9909f6077868c84df1b1437b42699efe1bda132c36b15e501064f9874b008108e60e781f5017a0e0a104c81d0d1e16f20ffc3b5098507ee177908112250276025809c83f33fa41ef41f7896e12d475941e9944629320f2c55b0305072e017827504f60b14488417f882a3f72045c5b700d900f601e80d70336022c0bf41c986ae400a0e3c02b003208b20e1c47b0ced07061d38420836b191c37a41818c963f3a0bcc2ef02620c4a0aac51f026a05da0a8c35d0711051e1ae91ca828b189c5df4143810601941648b928283117c21c841e827f151c5e14115978a2ee45e840df83ae37aa06ec1d71e3102ce34e86a5066902be2539292814f18cc33b409f83ba15c2038c26f0c3101b620a861880bb026c05e80ed1dda09da01bc445006703b404d40218d461a6c199401f85964272009c1d52429003621c9053003a4722005c04f0731001e330866908d61862002c40f2011000e21d809e8003003460192e900020034601800319320aa415b8c97022a329a001c001016600346018003000a4bfa000c01f001a300c000800b000e1e22005c033191600340054007a5d2001c64e800d1806113c2288ca5194e17cc0a140078066322c00f800d089a1e240054005803e02f410082430d9a02e405b800d18060014191876904ba326c0098c968003007c05c80b7001a)) (q (ReplayFast.packedGroup 6 0x204c8f4863108ce070c5bb44678a46119a2aec49f0a75119e2ac80f7080a1a742ab434384ba3142137c2ef052508765718343043a09bc5598ae709fe128c5758a09125217ec08e82e715da42dc1568ae484df08741378343073e119c57385fb15d62bb45748929216e2b9491d87d30fde4534282c3631325119e27f8acb0bf62b341b18467131d09be559826f068608741cf8aeb15ce47f425185fb08ba15145768a77104224a222ec6bd224e1c148f3421d86860e7c27f836506ce1414575845d135e28942fd862d043a2a345b7445d88ba264c316821d0bf60b9c25184ff216e2bb4572859b22d641d222ec4ff130217ec316845d1455141627f8acb131e17ec316845d1599124629190d4886718b430f89b6868b16bc912434395c609bc1cf8ab306860d145788aeb24e2100e27f88230fe20f3e35e8993141208748fb85bf20ea2bbc2cc8aed1d9e0e8c32a92250a363b621a2cae715e20e7c1a18aeb073e0d140bd8625094613fc412843b0eee15148938369247228221a2c36712510d0e1a18ae685170a2c644434395d62bc431284a309fe208c41287f11dfa1ddc1a1817b087640542a2840123d2449c3188369203e0d142398695204216f21a1c365125109be1378ae085170a2c3fa426f95c609bc1cf8aeb06862b9c1da862b079e15742fd8b84874f166c17686b91dad0d0e1da862b0d7a191c20181b523d20da40ee843304c20b0c1c18491074e1fac3f987770f820d0c78786970a1212fa1d3c3b50c5628dc61185c50b32086c30983a7145512465648acd18461fcc3e092ab1cb110ce7ee858d113d100e3b9864d0d8a16bc32285050c364a721d3c2ef0c361a9a137cae1074e0e7c137840316ae124448a8b70880709bc20183cf15c5100e13783a7172e2d7447b84a309fe4aac85e426f874e2e5c219839f16b62e045b6840309462e0c27f87190c423ac43bb87f702f6151486d894704de2dfa219cacf15962b1c56483cf876a100c7688be3079d09be137826306ce26ca1d3c3a70c360e8c219479380562f5a30dc69d23da1e0c7f0460d83b209a22aec4ff1f0d0e9e2ae85051492106c1d3860d086710cc570460d8d7a1a9c32a91b5252a3c022aec55d15c21834219c4ff0f862bac5718721076a4aac219460d8b5e195430d455d84c215741d186bd1e02449c858865b0c1a151413a86a706c642dc1b382e30f262d245628b53169a287c3ca893e8f2713fc3e18721073e1e9c3ec879309fe128c1da879d08762b423cec79d09fe10ec566479d89fe1e723ecc4ff128625044a689490e32128483647a78f4e251a3e1cb6d16ae2dcc5b784910f39157613083690aba1af4939836307461f0c5a48ac516a62d343ca8a1e8f870e7c39087d916da2d5c5b983b50f851f66390839f0f4e1f643c9cac70f2628823ecc3b50f862b443c98a2e8f8713fc412879d0eee2b347df8a2a8f4f1c8456587931451157616187a704ea4634107855c8f4f0da4130839f09fe09b41b192b7124a24fc4a689091f7e1ddc38c47218c4e18ac5c14357802a40ec0c59031082a0d5c15786171daa123c36ec08f08850b7690580eb05b9181e30383572075181e20a806d0c2e16bc7e24187a062061c350880a89ff13fc36a8af289ff1f0c35e91630d7a13fc3d381b489ff1af430384ff0fd215142ac87210fb20d84504827324921b745748ae112522f2c571811d16a109ce00a83611f9216a4139805c8fb3492457187a71e02195427f87d906be1c845048af10d22264c5758aed1252087408e9091232e1302405c41500da49dc29f47e98f4e449a139c06d078609cc1a787548c171564350869b0a76182c3da47d986c213fa3eac0151f691f0e36b8aee81ef00542ac90c701ee1ed23dbc65524811ed62ac86f28f4f13fc1bc8a7706ba0cec504472186ba13fa20bc4170771181e36c8ae68b1b16d492b44ff8db62aca1ddc7ab081109be362826f0de60da431883430d2a181a111c3bb099905561f48e468197167c83540c98e42357c6b240c78942114a05cc25b04aa3802033c3e91be501961278d6880c742b40d940618c56166c8ef40239af639c426d8e76802b005442f833b10da47f485b8872802b223c06388bd0196032405c806700ca018c03082df0446005428d85231136229424d84ff08fa462c1288c56802b088c06480c701720b7c44780cb00ce01940308023002a095412e8e2d226a0fb41f48e311c56126c2c685c902aa0f32111c0c9018e02e416f888f00ce0194111825504ba49ec71642238f4e032406380b905be223c45e806700c21ed42e4822310b20b3c6318d9f18d51ed60309135049a1ece1288c3c8f4f031c762458d819602e42c645078636360a063c0c9018e019c0328063111e141c28b889b0f4e1af435f86c3071622d443683d10f6338ec6be83191ad51e9e7508507911e019c03280630046005491f84ff0da615142fe85fb115a22d42908897079a0ecc3d3886d10ee136428388728f4f019c03282371c8a0f4428d889a814f187405345a198221a8481844838b42120a3d1c25918b11e76354918886b31a9c1ac92788a9f3e9c2a7816c8f37184c30c82c524f11d362cd874c8f3303bc0b58ff709a518163138e40879f43ac1e786048f2f077487883848f1b1e3466a419d8f2e06740cd8d448f2f00040cc8ce08f2b18943c9c17b1741) (ReplayFast.packedGroup 6 0x4fc08a48c98d460ea2462d077213247a245ec7dd0f7122d61d98a53214d22b691384710ae104565dd8bdb0a9a045209fcbb9027e0452451ca450cf90aa635482a890cf0ecc6a791668b7b1aac41187f1076616f434990bc905b11e4333c3af07f1144e1d783d107f1134e16486f4825334ac09a812885570dac8af41c38a260f020dec47b0c4e070c69a91510cfa498415581bd1e6113461698684899f25544ae83d112810f0628f84d307821e6441644ada142199a1e0c51f099e05dc0b984ad03da055a094c3c10252228c43384d0914b086c10c897e8f0f188c30e89a4814f11f40534129a07234ac0948c328dff11a437f45a380ee1e1a192c3250b45228e2558f6091371b5c6cd42098d5208220ffc62b03fd05f6080817c899346ec0e940cb8d6e032a07bc69d01ed0f26353839b09920f2244bd1831615054606181508eaf126c22046678eae2bf224cc4990ccd223e31a856c887712942a6843a85cb0b9453a466788ca199a43bc1890a8121d608e8a1890e734b49438c1f1b2d1ce617f873887b302ec0ab437d87b20df459944fd89fa240a436c6d50dae25f2433c4ad074d217e1ae84ee90b30d741c2483d87024b2a41ac6db0dae2b02419c6a30645194e1bf8653222d20be41e856c905b05dc78d8596825316ac2d68128893302f40688498905742d48c28614904f090c8c290de90431b6c569481da2de0cc240cc9b51651203e0b9870b02e1201622387e9891e122406947d9817e033c0fa47d3823a114a09ec4a10a963b948338ea5023204f22a1c42d0a851f0e017801d04591ed65de8bd320e62e9a322c6db0c891e9e8c686168f3b05c40ba80451d711e5605d8d4a8ee312a43534769a46221023aac161066d1cde0a7833086ef0dfc069413786ea0ddc0694129826e04a2393c57103ae1502390c4430a76023c216427f887e09fc2214719a51a133a382cf6f02e91b1e0ee80d2825304a4018469986c6071a17dc2fb243d1a5e1ca87708cbf197c32e80d28247189c091468d885a07ea322c6d715b50c26250811d0612130230dc4330d4d136625884d88c1737c429e45f789d215242a68b6084cb29dc1328ab28be742c413d45ef8ad609a22ead27f0de902160428ece8b631b1428086a6810b1484042459d8802098c80b451d817a3b1a224c1cf1fd510f616f82a083df147476741e588660cda009c26900261bda07bc6a10d4a17da031d19f089204bc28f81ef09a6165c2c8804f087a400c03140858d7a2bac07b808503ca282410d88e115de06d41bc8559867629da00ac0150e6d149e00a8754885b00542164503802a1c9a213c015084d0abe00a82ae83ef00540fb4501802a16c226cc015201912de00a91ce83f700540fd4181802a0602257c0151e75002e00a800a891b00543b4401f802a007a233c01525690b5600a82d483e300540f84399802a0e6222ec015235d10ce00a919c882f00544f64403802a44e21e9c0150d190f3e00a909a8773005484442d3802a0b4a1d3c0151d65034e00a80d280630054018439f900a1fe207bc0f715c50ac617886bd13a503de042839f09fe2bac578862524562ba407b892906ba282408e88310f8241cc85b8ae4855b16d451e421d8faa40720f5c62d0c4a26e20f2c35d010903de1b0808595c607941e7821d0a022bac55981e5079e08741cf81eb01ee2ba415885fb15ca142c25082ad15de2bb42ce86b70a060eac1d3899304c608648a687eb0fea1fdc3b38609051a100404243a789fe0d8c257916d14110ab625084ff0c3e10cc4a58b8506c62864173811d05590ac61cf821d079e079457581eb01ee2ba41588b4723c22d9a158c50b09422b842938aee81ef005435e84590ab203dc37b922d21e60e9c92f82b1096a122c8f3845d02c2073c809844709b23e641e643a783aa063425b86988563156492f90ed0a7d07ae5758ab303ca0f3c10e839f08ce05fc2fd82b115ca186c1cf84ff03d6142c1b18ae1125228241da811d043617ca158c4ff16c22d2c7948b79094218ac61183a70fe62a3c3e08f0f0a12470a0f2cae306ce0e7c57581e506ca10cc20141e5873e08741e781e515d62ba41b384ff0baa18842fd85ef03d707ac40e87ef0f7a453415841eb8bde13fc4d48eaf1359079600a86bd08b2156486384670dee1234916860b03aa07940f5845d0a7e12d48e4417f802a191c69f841502fe105c31083d304d60b4c78183b88c43191c20a817f1822463434d82c30369186e3158ae0882f005406880bf019e105a2f7c62d1a750ac65a78b7905622d92280c55f21e61b1c2f785008c17005436486f707021232233c6470ab21ed43058fad0d3a1b2444f868b24bd0f3e5718af10c360f3c233821d073e13fc5758ae90c4a1b7c41188310ece1fc43e084af1326189410c840711c216fc1308aef0b3201b2257c92906c62824257811d20e62b921e7caf106ce0e7c27f927115d6208c3f88365079d186e10e85c58d7a148c07b458d9fde14fa233caf10b1a189410e839f09fe119c2a285590fce1f842e28b4516b24aac8a845c589fe0e7c10e84670ab21634312855f103a1ef45708ae922b2470c5724467873e08742c6846709fe18948f486310fce204c57081c315d1163610e839f09fe2d6c5c18b4d0e421f9c3f0858d0a8a15642af8b7716c6142c8a8458d89fe2d343908b830fce))))) (q (q (q (ReplayFast.packedGroup 6 0x152c77c44bb89761a3c34885190b850c1e288830718461a445ac87f2860f1aa481a8307097520be36a8637105d032e5d980ca96cb11dc5ef4b638a2212842a58f12945f15042b54015a0623044036903b0f2a075c00a49bb882a3bb48708a2f003600ca432c1991ed91a4e15b89ba898b1fb43dd84bf098a1a4c4324b618c6210825afc5bb15852d761ce8f3d01e6111a5acc7c10f9d2d5e78f833689a31fa42684b55804e005c1174b5381a20b2c8b2473787021cda059c38901652d4635087d5030a40ea207c0d1081e1e9c2078465087d29a68d68f188ac7158c32e90f0939b105494c43c1826a0f024e0c51f0b2d257e316895e92ab05ec53447ef84a241c20c3cd3f0c8e05fc60886a10d36061c0da42e585ce0b923c2c6d513811c862cd87ef0ff6466483a47118daa28a2317c62f12011bfe2cd8954842716cc10945b58d421bfa255c5b51399088e2558222827b1acc09e454f86ba153a227c6b3089d181e05b872086af1b64388418786ae181c0c341bf837e1e123ccc1650f3106de35984a6807b06dc01e46058c6e18125a7c30122052d364758b47188120ce350883284270be4109415382a605c2485c40120650e4e525817b12150a9e5be8479172109b66ca89c680e310546088071072611c4067858c82271054608806d04da00c421685412062044c1534b4b873a3fe415048f182ee05cc0e681568ba71a7c35285d291b310546088393147a119438d48d1a40a1a120ffc8f111a207fc46c4467891e09fa07dc68101f510f6040807d016e030c21e42d793ea15ac16b80c508cd27d605d89f496934a4429983a2968f23ac629824b18c903ee33f80fb03e1255e09281310061196e1d783d11a29196632d865901a5255635c8237246a45321dac3b512aa12944ab4b458d4207dc2e5495f8432235a1cfd0db073e3a1a1dac4a30942257a030c3b500c12b76314862713292a368ec841c9293071c4a449df951a277a4d7c0bd0935235673689af11a92b6e23e857f103619ea41ec6c910792b561cd85ca95a748b43324ad1a27e107459080cf20c214f2567c6b30d622ef22dfc3d10b7d2b3635486ab16052b2e306912692a326b41fe461988fa11e44a844d38c32184c32d9092873301241cc42d1998a34f4000424984920b442694ac99d5608cc37a47498706175237dc2751de20334068865b0e921bea37bc6150c2e16d420d4191832207540eb86f6830715940c1439b873638721d4c42d07512b1e1d783b312a5106601483cd2445072e3ea81cb00610abe0188419055d2b162d792a893bf2f5431489de95872b0c314862d16692b0e4d28625133d2b066548b2e80cf30c46c983f300cd025e04b8056951f0344124462f8c5e254a546c62d0c4a2792533c7950b190e1e1c383e093e72a3453389f2951b39ec63883ef1cfd29d68d5910094cf0fd41f38c7293db16bc75489ec94c313bc1d98896944b0ec45124a5f91ae24d2257c447088a1c4c07984ae94b31f648c74a55a36e11121f8d1bf07e239f41f58e7a87e30f9c1f88e8094a7055c0b64a4f9aba0c746ef45d38aaa4642258c4b1149d16fe2cd85d320de16fa51bca37175e2eb2522d25522bd232635288c88977208c81a90bd0fe212ea0e5c1cb139928f605e80bf0cd128e658c8a7d06d62ada51bcbb717622ed247bc6d51d91206640c88f6875310641d44a2f8c3225043094a2d80d60e643cd4a2b8c5a28a62cd88d6944b0ecc57a4a2387be478c8b848d78d52235a1eec3dd1fc6416c06887a693e731dc1f48e8293db179430a49eb8db21b6c56a49d38aa632c401849cd882618624e3ca5f0a79270636d8adc937326e431486270c4a27024dcc9b913d618bc5ca49b98c5618b44e3481990322f342a38bc091ef20645ec475780fa020c05b80c50ead233647b88cc936726cc12d82551bf926de602825510e526ce621824d18ad252e5c58b5508f62df2494c94b125124be4978251129524be49789b307ea0fdc73449b398d20fc4631492f925e31aa127c24f1809245602a8914935b302c60283e9198a00044d6819b1a65136670584d9006126be1f983ed1ccd26b66a083e91a851cd6604873507e60fb473382591c311cd66048e6d04b21cd24d5c091093526a61d98bde849f1e34127887287770eec391498f9db24264819498ba4d20a94460413f983204fc60e8c1a930f0554128890318ca39b41f28c629303240c3964577822a15dc23e8b8c929b314c1f38c509297252c62b83f51c8d252e1fb83f118a125268a0887a928f093462d4007800e18524a1cc7d1d32320a4a0c2c504e921ee30a861701061f523d1c7a310f631141298e128f4738cc3d18dfe9273311471183ed1c4124c602983cc925f39ac73a492998b239241f98e549213172448a48f784a2095448448cd919a097447b4925924a315c1f58c52924b0fbc1fb8e4c9247248c128825518d5248e62c825d1c65244e4898c58922f245c18e83191afd245e6b78e3e8bef316472783ed1ca905560aa85f6922b3d2c1e649139c920fa4727460399f6345c3018d189223097412d82551be91cb66208c4307ca30fa2fbc91118ad13a62fb84e90e5a2df2488cc5107ca314a484cc6718de180c62f490384aa05560aa83f307da39120aac1551c9923de71290d31c5d235663183e518c9233661d8c54827f0fcc1f48d8c822b) (q (ReplayFast.packedGroup 6 0x3f4c35381511112127c04281ff090a22a20fdd1fd007a030c06080b700fa009400b802700fe16ec5aa874b04c217ec75f82430f66483c1b3813903ea093c429884f1096214410481fa84c316ec01e8b55087a1d2c8fe88a513bd00f68fe803c80c30864433403d807a0d8c03041878d8617ec369815d02fd060e0428af282ff0bbc5ab875e820318940c140618d861d2c0bf85fb0da642dc284806116022ba41d98101149a298c8b383d10d6e1d3a080c3b316522c3c399919722cd018601e818700c2282485b8ae50d861b4c284821b06be2acc173830904c101860c386c302fe1b4c28490b7007a17ec2dd83b304c60d7c104828b14a2281c36d82a900c2286451a864706ce47a4080854514960e4c536428b8d861b4c28485fb0d1e285a104c35f07661b0c3698509216e086c1458209156d0a2e1d986c30da614242fd868f04122afa131c6c30da6142485b803d0bf607ec50783b322ce1efc3dc87c504c629bc1e886b70e99098e5b18a1683f70ecc36186d30a1242dc2fd821b03f62c4c39987f30f82082491b8ab706c20ff2104c2e70f1609820fdc3b3098a21043f0821b22ce1efc3f887330b8222dc59e88b30d2a152c34889a90dd21e2c2c084510d25061e0bf90b70e9600f457e8ae303f6283432985fb007a0d7c36186a904362c1455a859b09861adc1738af506ae0d9c57f8459030e2c1c30f85bf0c6247a42b284d083f7283485b8afd1616152c36a8ae30bf6086c58284c315ea0d7c2cd86c30da614243548ab511c20b9c5838f0b093e12b41b38b6f1e2240c20bfd0b70e9600f40bf8b2d160218945c1821b149a289c1d991670f7e1ef43f8820882ff07ec8ac817f162e2bc450d91670f7e1fc41d9821b0b821a5418490f682ff45640bf8ae502fe13fc31284a114121f4c130c36707f907ee36186a915fa2b8c2878b090c4a0984585835f03f5098628786a90c4a26aa0c1c6b10c6e1c8440a867904ae1fba0bcc3b321ca05e20bfc3b321ca11f40bcc79f1d1e0ffa080c17f082a0e8c2ff403d830616ec01e8ecf06ba1424177883d010a42dc3a586a9020205e42fd81eb04c22c041d98219097509864e5899116c227920bcd0b70e962e142dd85ff1d9e0d7428480850e960bbc3618215207a04640ae833710663aa444f8219139622d44f14101830616ec01e8ecf06ba1424177883d010a42dc3a583650d861aa408081790bf607ac5ba86a903f72c245ac8ab483d721544dc85af252219540028c110ad505e676785090b76021436186a90bfe194c0bc862d16ea1b0c2dd80851d9e1424329828b02f31aa447081eb076612ec31581fb02f2275c34789ee82f3191c0bc41fb93861a3c4df41eb9392273c4e884c30c8e26f40bcd1e902fe0b5a080c1830b7600f4767835d0a120bbc41e8085216e1d2c1b286c30d52085481e8179024a0a140ae8169066e3aa408085fb254208f42f285eb05b2215434691e915ae1b3c4fa84850f1e1cd44d241018d863b3c28485bb010a08645c3403da16e060c01e874b1e1e2e1408085fb0e9614241ae81fb03d6264c27f826115e107ee35481fb0c5a2df41d9882114ca2c220fdc6a90b76265c1d98ac3097504063a586c30da642dc284835d020207ec27f8b79145626c20fdc6a903f618b45ba882114522e920fdc9e7139627844ea83b30d620f440a3c74f22cd04065c08b5f0c5a1aa45ba8710807b060c3a5836505de1b0c2dd821506ba40f40bc8119024a0a1436990b70a12059c0ae81690ebe0cdc0a39209058e1e3c8d08389019e09bc0fd85fb064647943c985250432095c12d8993181a30bc6318c17184a0ec4080803c83f716ec2ff81fb0bca0d1424f885515be114c10c8996830722943a590b7170a1b0c452874b13be17ec85b83070ca616ec04286d30a1208ac5c3862d05160ecc43388cb141e2c4c3f587f323a61fdc3e0811d0f9e0ff424f84ad06c249e455b8183078e2bdc7028477085e098c70d8401162a19fc3d34183956e060c31087e9162a167424b428b8c5a194c3618b0515fa166c8a684c307a21adc2df87eb15ea18c43ee91e91e02175c1bc838104a22ad416b828b0c422c1a5c3c99713421a3c4cc4307860e2e164ce862d17050c1e5c083070c5a2d7e4cb89a1134e2da44cc43078e220ecc4338a0f060e2c4a388cb0b0e222c124efd0b713bd0986167826093bf16ec5af89df17072ba45808867161d2d7e16c85bb04562d7c5c18b09162e219c5784b8397060b3c5f682618d5223846988ea720aa235c409826108fa166433c91eb15dd2e0e4cb899310ce26625c0c4ff132628ac5764b7f93420f444cc4b7d8d5212ec4108edc96f711f4167915a94ab29542494b778d621acc5cf4b75876612ea5b9ce1504ba311a5b8c0b9188d1ece5b887b29223376c12a8c2a8f6724443d98c3896e3095c126825b1899291652283d696df40ec8188fff03ae365419a4b6d8d6e0c125b5c6d50b792da61d9851880c31aa40304b678d521894417468f87661a3a261c3b109861c5a5b0c6db0b791b96250850d0dc916f631285bc90431b54410481b88fa06da33bc62508fa15fc40d867696b31b6c24249ab88fa1da636a92128d231da42b6468f87a21adc4638ef90f7e15143fe8b610de5032e06580a6881f438420789ab1dd90c162508305018d170e36a8637203d146628886b107a2) (ReplayFast.packedGroup 6 0x1bf41c78215084a00a40f481151b3a23242058141093603541c083fc854725ec151894e870330144d6870d05a107a658b83fd14360c24584411595b212b4330811503d2498c2238297119a2d021abc98f08262322197c5cb0d8607f688182d2822b0cbc08a8af103fa1daa197c26303d22c2c1fe8b3d06ae1f4c1c98a310e6207f20f4c3fd03d22ce450b84c5160907a6131832f03d20d5e30e88750cdd07a61ab882f0fa607a2197c6371732093c1df86751cf10b4e14f844484bf14743ec90a902c2090c334833706620bdc22440978866097a018c22d0b5620cc2e3814b02c6057404b8030845b0ef411683c304bd0aa63c491cb06610a8e4b380cb12f90a2e154898084bf00c40a582fb23ca0cd20fec94307da0fcc746417b8b5a087c2e5411d823600a40fe86c30bf61d2c85b86d315d62c44284817b07020d7c22c811d05a61a0412f411d87022c0c25081fb164e0a2c3228a15157a0b9c598893516661adc08e859f065d0a2e32390bb23d211cc2a2912f166105ee01486c303fa1b4c28490b716221d2c5818aeb0bf62c9c08d8b1d0a8e0e04329835f05161cdc77f8369157a2cc449a887902f60a8c3e3438188fe2c9a0fed0b70d8600a45938b35162217fc575850f03fa49240fd8381075a0fa424286d716650fa62f68b34875b0e8c2d7865516923b6494e8f00870300a492481fb16222c9c28786c307022cd45e485ed09090e061d192910caa29242b5825f87023c020fec029164e2cd4575847d1622143c36185ff0b9a1d2c0fd8b3716061b542a586b3098e06dc250856f17be15fc30e8369108e1d741d687e10fc61f7c2b687bb0f9219c483984e109be441c09d83e90e5e0cc419a823505c61c042d281fd04bd131e58188310ade2baa262c61d0fa502ce37c80b2814f2c540538b0e892f0ebc52e41138b52458408944078a96101a08dd1fd02350e8683b926307be0e8429d442fa4c6367421744838b522362232c5a900d61054269442fa18210fa203c6b30b2649548fd40e9809a03a2182cbf317e10a0e4608a18823f11f42e1411b885e492485b8283010a2ba42fe8af1010a17e41e28ecf0a122b8c5728a09094213fc4c98891111a2bb431482cf0d6e0c1406390bd20aa046c08f847b09050a0e0148407098a101c217828308ca17f450d446580522852141cecf216e1b0c26385fd0bf20b6458b8b3b134a23141e8821708ca42dc76788c50d86094412e82831e3a125c0f28c52898f3b3c28490b7249200a41158b351622267c58185fb0ca6085c4628b310d6e0f441418e0f1ee23bec902868325ca377470f8c410af60fcc77c428384a209746fd8c41216a0e74703828319d912ee2d48c10880f10bc92490b71d9e101c0148b270bf2231433682d90d86284c594899d161e0f44167821708cb383c78e8465092f3c7c85782c91e01119671681e52219101e203866d05b23b3c28485f9118a11f433686c30d9612ec2428465092e283c50b82cf07a22fba25dc47d0cda18a456e83071332265c5bf89a10b520fe489783ab0a8a151c8e391270976266a232c5f9118a11f433686c3090a1b6436d8497059e085c4518bf317da151424985c70b9248b48f491c7224e11943328ab90977103c40544978dae1b6c36c8b7f133626344d18bf904e6124a203cecf0a121b0c014840703f61214115866d05b200a450a899f042e0b3c5f6442f805210bc24b8aeb0bfa2bc224bc4bb0bf210bc3a583c509fe2bcc4c9849715d912ee217802915d510be014842f0976131659385fd165912ee217874b097617f42fc8b4316762c2450d88bf117611d485b8b1688eb144423a44bb8d8600a459a85fb0da642dc2848b1108ff285459b88ab115e2cc458184758a9615bc5b1912f108e1f1c3e4847f08ea15b437487bb0fc618fc8398581023a3cba217c029085e2cbc59385f90e962c0435586d51652267424bc637088318a485f8a32885f42dc3a5842f08fa17e425d84970c52110225dc5110a1e2bf224bc6cb08fa110433682d908fa0ec458c847d07622cf41e880cb059e29945a0898f17dd11064cb8999134e26842a5912e887b152c1df442f8052101c4cf874b03f62dec59b44078cda2b0a1e2c6ab0d5a28821dfc57f20d246021d8c6d50b8625a441f43939062407c3eb86310c6643ec4858b4086af1b542e18819107d0d1631b849c8653080441543078f0e268c3148b3e806b1f9c36f90bd0ece00d20f2c04702c60792170c8d504ae097439642d78f1a093443942a7858e26cc05c857b09d2045423c8577054d0b1e488824d04b630b2154c24d02a90a3e5b9825b04ae31b205ccb710172251a145c2430f260042136c32902c61eca131c6ab0d5a28ec50c8a3f148e290c0658a2084c31a94136423f8d5608fa127cb77146e2e6c47b423f8d5a0b82116c3bd078610ca104c6c3078a131c1df861a83f71aac3568a4081b31b3496980d90665038611f83292431036636681c70f863e9428091f503b22d4c1c4403d9d3e3c5201ac8130eb60b3c203867d051e036401a871501c2097a014c5bb0d8600f40138017018607ec17780290bf61b4c121833702ba07fe898831280531b0c36981fb06c614248fe81fb0e9600f404185bb002e00a41e6807d016e031424d84411d7e030c16f835d05de009c36186a9045a26e481e87b30bfe04640ae85df0ec6))) (q (q (ReplayFast.packedGroup 6 0x1d2c04b8ecf0a12028408c815d23fa0ac40108337064642d40a0849f0f262d141e4808b060e20d42298b0715c62c1457e8b0101962c22050cecf06c617f43a586c305de0d741898221044e17242e381410a4e1a9c17d83370eaa064425c83a523fa058c01b843f175608b204bc031000e025c3a58131024a0b5418886c305de17f48fe812502320d742e586d30d4e0f241cd850902d2057424f8483066a2b7c78880a1130a114c58540a185b20c1c229828f15fa152c5804097a3fa1b0c00382ef00620c4c2e386a7093e0884113852703f21b4c28485c90bfa0d8c1ae874b02fe025c06a813b1ffe058c881905f006e10fc5d580a107fa26b44a5805681432b640504037806e124a050c307014233743e3881301662b9458980a7162d02ce35984e109c620641e884e8814319842b48a37049e2e6c6004031800e0bbc01486c30e9617fc3698363006220f43298085118a02cc098818702d205740b382850ebe008419b90b523ca227c017811301422a3407d8115926a267c57c8b03166602241d78602822720143f4890d05c102ce36185ff000e0d8c01888c5010a194c177883d0da60d7401485090e960c4c0bf87c3215e058c0b08fff22ea02cc5d589ad0c5e249c4b1895312b61b6c24b40b3900a1fa47a88986806347f401486c30da614243a582ef06ba1e14089811902ba0a143af8021066e0c8c1b492091e2208d48f2823b093e02cc3c991a10a7e100459b8acf0062352434286310dce210442187bb0ff61ed426085d9173a0f445ad403193760df4229803082271b0c17786d303f20d743a591fd062605fc3e1814f02c605847ff9175022a044c230838923963f6a08ac2ef06261b0c3a587c322ea1b4c1ae817f1ffe05840b1814f005207e48fe8509022a271c35089bb166e0bbc189817f1ffe053c0148acf02260da478f846108e63ebc00689b712da129c4b1411385de0c4c014833302263e9208ac7c322ea071c25c82050227013407cc935135a2baa049c61d018d00c65d383b71751008634d8832800f47f408d8367023a17f485b811d0bf21b0c369811b023a001c0bd85ad0042082453540218236047400386c3005e0f7c0bd82f9043e16b4015801b255a04e4010835f107a1a9c1cd818d1bda044c01885330126110c78d8ecd093603e40b680bd04da1752049c2f9043e024c14c80d3047627a2018cad323d1008628486c307562b5403886a706be2b7c24f803100422c0459590bd0c3a2cb2018c337066a1be485a916f169605b2010c3ab006214240a78161004100c65788b43162e2c2428c8b3a8043098c3308fff15be00c40108114806310dc7d7402195be11f41d580210c3a286458384bf0f7e1eec3d087e107fe15fc02c85450b1a414402b84c9054625e423a896480430ec485e8b0a800f04742fc90b7023604743a586c30062124c003835f1d9e231428481410e6e0bec0c6814b00420e740b1816b02d220cc19b85cb05c608540918ae915c62b9457883fd0612296c02b412387fa02361688c0b07ca015e0ce81e91b41008608d811d0e9600c4003814b0d86050417d835f0e6e0634462802100a2015c1fe829f136d015e10a86c31d9e142424981df10521d541718987078a2ba427f8ae315ca2bc4091893f0612287a010c11b023a1d2c018800702961b0c0a082fb1d9e172c41982d50042057402b837f011a0b7c3d9414b8d86050417d835f0e6e063476786ed0b92052c1ce816b05ae0ff20f4c19d199634da0a5c6ed0d860bec1af8737031a0ff40a5816d10521eca0a5c6ed1d9e05844db804f255e1eca0a0d1e5230a3c02003c6c3000e1b4a005c2d1199a0f9c605400782360d7c36180d50016046c08e874b000e20cc2e58225012e1bf40b682a91e79001e284800b023604743a580310926052c0b181e9047e097c1128297053a475416a80bd017e001c1f08adf0282098c4c3811484bf0474018800b03d208fc0a785cb00423dac136423f9ffe058c0a78493048602f406882bb23aa0f842b885f103fb0b84274828e83d307a47ff815d02c61b0c06a822c83d33ffc0ae816302961b0c06a85090016046c08e874b0062209c193870315be07e411283fd05aa149c4d6823f022a2bc206ac51d02c20354121923c80171b0c369811b06be1d2c01886ed01aa002c0b686431fed002e06a874b00623ba40b18fff03fa07a4807804f00161e542a141e99ffe3ba4361811b03d21bb4116c9b707f907f67ff816301aa046c08e874b00623ba437684930d86276c1fe81fd201e02f412185c9054d07f64db81e9864e123438140d58a3a0584121881c80631b0c08d811d0e9608b478780d500620d7c8b085cb012e1bf42a981e903fa2d740b641fd8d8614743ec8ed3048647a419b83570cc907a61af85530b96053c77f832d074a0b4a0a0c98715e104565778ae315da2b94504861d0b3e2db206ac11d0d8608b408d874b006245842e580970dfa097c06a816d0f123cf419b833105ee472a06ac6c3023604743a5803122c2025c116835f02c61b0c12f802d22c214244e989db0d86053c08a8fff22c200b44e986fd0b96035457481e9064e07f46ce88c9028225420fed02915d219844c39263088e0a5c4668b2a83d307f42e541158b9612ac1948357204a0cca06acfff22c200b44e985cb065e0c9c06a829d0b0a111a06ac35705c6) (ReplayFast.packedGroup 6 0x1f3422882b72442138206dc55f224d02661d5805d81320172021c043028e38fc11e8253049a3e9c70b404586ba010c0a38045124608f4072824f02b2245c09a80db047f0d8c16c40db9d9e2a2c767904f0bf617f451c82650d66298406d40e5828e010c022823d06ba3b3c09681df124617d40728c5904b637fc7a8817519ea3ffc0cd8db081cb093418c825514e6311484a8c61068230a47ff8174808b01147608043028e056c48b886f1d9e2a2c435835d14e601140b283031d72094c1b6836f04be38cc72a80e504b2112c22684511ca608fc727425f90de21ac18182511bce39d40718259089611342288e731cde08fe7d0823e84b31e943ba833c84a738fc1288e64849f378412a8c36847b38fc12a8c76843b08744a441cf951218dc54240439d9e0e141ae8ecf21b208f4021904f1d7e0064022837102e1010e11e8ecf21b2241413e81cf07160af40218ebe847f396c1288e768087010c02382a119e225fc19d8988847b051c11682bd124508ee82788f0845b3b3c1c58663039e05d20a3c23b045a097412d81471c2508ee761914a845b08b47618245048e006c05e8ebe845b31ac12b8c45028f3b0c8a340dba50a225c2778a3907a214340a3405989ea49ba01cc05907ea036c793803884531c9c2b442258c1e3aaa01cc039090101461878050843f3b3c231921122ee076c3ce41e78ea2079a10bc6bd23d23f5c37a42098c3a226a0fec50d10f107ee2a09123085907e630e86b50a9236220f2c18b055d01fe0f2807e805300a43d141f78a9620ec2b641eb88c61b1a08bc6a10d46045a0f4c6a903f507961fb83ef1d01070649285f6833b40cc50c40d581aa2824003855881ab001c06a8a76830704d486e40d595e213fc0ce808515d6060c35481010d6a2bb41b1899304320b3c0e0863515de16bc06a419d95e214140f485090a42146c5718ae50d561aec0ce85f915d906761678629033a2ba400381e515e61af40f586310c663c048f48aef03ba151481988c111462924161847b0ad60e0c1398ae083d713fc22041e58dc207920f4cecf15e61ad42fc8aed03cb18dc0e0caf3000e06444088ea30dce0d74132419d800e13fc91585170bf22bcc576863706c6264c0c88629102633741e08ae2832318a451941878d7e17fa0a9c51b02a505fe9519269158905ee49c929707ee0fac620415186ce0b620a7cb35059e267a0a5c0ef1fed051620b835a828307dc25b41238a162b0208ec8a5142a085c4cf411586261a8c3528ecf06ba01f41b185fb05b20d943d9922b022a3c048ca91e90f2e0d54236929f09d628ba08ac65d0caa3b3c0b5839d06260bcc17a86a506c617ec2fc836506ba1c3c9248163023a4ac408a8399088d04561ce8ecf0a120c4c04286bd06ba107400e8ebf01763fec41a811480fb0a9403e411d8d7a064476785090bf202140b6851b254e1c3c08a8ad70df64a8208ac11d134a045459a411d85b204744cf8629059e0c1423e8b26823b1aa43128485023716f4580411584321e3449d411386c209e207dce3904aa31c2070c361240503662fe8ff081330d8420a809908c901c603888d881ab18a42208d091d4d0306250850d028902ce05e80bb0705029e20a805d06c2026420740298052029c059824b168e136c60a40b39882136c60940a791d609641298d8a8143073c0e8912681070334041406596120b3c4cb40298052136c6b18065182d024e84582bd010702ec16f407f98e60fac63a407d9e020a448f440378e261b3c1344035817a3f6a014cb471c1d009e26591b11e01009683b90990de50086238871e800f47f40128365000e0bbc06280c3018202dc041807d002e020403f80291a7200843648ecf1d7e22c47e485fd0bf20b7c33290f5066e05744db88cd10ad00860108007018a0304012815105de030c05b90f5100d00968fe8007005200942fe88b0804b001c01488b10bf2001c06280c1016e030c87a874b002e3afc03e802500fe009c1b38d39027208b2010c5f90041009e05b80c50186030487a8017004e0b6c11487b28043001c01488b0800f42dc00385fb0041001e00385f90041001e010800705de00a401a81190262049409a80371d9e16c4284815d13b247d411e89570d1a10a44f583a316222cd45818093166500de0038363000e00d401086cd05de00dc8fa815d0da500de0038035026a47f401082d9024a04c428083650d9a0bbc11e8fa50bd6255c346839b0ad21b4c2148169006e07f201ac00706ca008436685cd05de00a418a835d06260d8c10a81c70f8602849248ecf245620f428481eb031a029c199875503ca0a549508645016601344db895b12c625d448086ab094200d2059c35d05de0c4c36680a71d9e1d541b187c3249245d404281c706ca20f40c682d9226208143c9856304de261c019822c814f0bbc18983630f8649248ba808506ba0d94366802925a63aa42ef89ed0bca013435390f10b6a111408a40a1800e0d8c16c82ef06261f0c1ae836500421b3401491fd0e961b4c8ba80d9009a011c05091f506661d540a78fff23960a541c48a5516a60b2c22385af24b2070446689b712e50286014836505de0c4c1b187c322ea0d7407085eb0ec605847ff80f88043001c1b28020812f2c2c59e8b19127a2bcc3b6865b15f500c66ce83e121322342010c00700620d8c17786c30bfa)) (q (ReplayFast.packedGroup 6 0x9642a586b300522e9c0258bdc805319b42a586b30dc21aa431288f7089e031c51b40058a961acc26a800500521afc03886a90c4a014c47b4071800a00a435f84d504b22bac23e850f03ee014e318800702fd00a612f82590a9600a4420857d00e2062c5e38aeb174e11f42878052831722dc35486250316031c5d1407180e21aa4312818b0e962a82038c74b154d00a612f82590daa1f44116923b178d001612782590cda065c19f86e109aa15d420a800500e21a84818821f0f2a3b2c2388028800b10542d780050d7e005435284a904fe126c3898a6684bf09645b381f515d5012e30e863500950966127866d0a9609641b5800701aa11f40fa850f011607dc2bf86310fc21f4491d85f9154212ec55642598cda09640db847d01a90966336825e849f093c12c425f8a1e035212cc66d01aa152c36a847d0a1e06dc2bf836b0fc208b40038a9084a7143c3b4424f8bf219b406a847d03ea143c0db836b000e2a4a0fac50f03e9061e0c38ea0823f189c08f424388fa0efa116c6a91ea508ae23e862521ca438a114c86524b9021e04381e30341088e0038514843f10541149030842728e44f98ae483f7143434741f588fa10f2014c0290c2d07ae1d78b6483d300443104109800e4942028c10900a101660ed8058800b195c00241e58a1224ba0e8c02f0751062e36c843a80ab01544844189800e45f20c1d0b70303148c8fe85970b2229d475c879d003205ee0ed8156828b17f404241398bfa035209bc65525421edc13582168217001c7c58a8081f31ab4075c629106102ae18082ac811f14840c1408b8c6a07da029c9550a9240b2027c22307be3a542b484a90022005438c8b511399012e35588f6807b4814324402988860a6438d401180220d7c1ae85fd045500462fe8010802f164c92a83d680230d7410f808b007a104417484e7259a005c01482f705d60cac1ba80ab002100a617492cd00521a7c35f84cb06b500a62fd924e802f0d7c00b835d0239005e0038029009e087c045803d06ba0ba420884e7259a10341af8361002e012c245848f086e1fa42c5867f0d060b341a4837b0bce15c436086a70b3217ec78b85b91dea006c75f81390f1a13f443688d701f1012e014821f011600f41ae82e90822139c00b844700963d040a280490d021eca025c029088e087c045803d06ba0ba420884e7009e4b34206835f002e1a147fc804b1eb2014c05e80f5011e1bbc1a486a7045a0a1c2fd8ef514a5023e538835a80a7034c90388ff2055012e342835f00964364903404b8052111c3428ff9009e087c045803d06ba0ba420884e706c2005c1ad814505fe014c02580f52399012e34f84470d0a3fe402586d302da16240fa404b9f3a055c2e981368053013c10f808b007a0d74174841109ce0d7c1b084391e66042c014804b0d0a03ac4869111003205ea025c35f06c23ccc00b8f4106b6051417f808f009605ee0ab8555026f19047f9410b807a10e410f808b06ba0ba420884e7081a005c17b82eb06f204dc127808f01d6084c36685270bb61a12014c35f043e022c1b08f33007a013c1ae82e9005203ac486873902da3ccc20884e703ea162472f88f080530d7c10f808b06c23ccc01e8439009e0d74174841109ce103400b86851e820d6c0a2808f0096034c327816d03ea162472f8a2302f600a4572404f843e022c01e840d06be03342788f71009e1a142fd866a809f087c045803d06ba0ba420884e703ba0bac96680cd06b61a7c88982fd0d460d7c1b080171ee215840e884f10ab615142398439086e013c0f486d30bf61424129811d0f1a042c3d9404f884e412201ec21f002e00f4027848f019a062412f81eb0a7d013e2fd803d0fd2122c1328faf06a20d7c10f803d09161fa4132804f1f5e0d8433f8683069a0b340038245249e006c25480331f9a1112027c69d0a761b04908403d843e0d7c1b084430e3602f40758685009e19340c091490486082c1bc86c9238a00f41ad418186be0d84221871b01d63ccc3d9404f88860d7c10f808b06c21c6c075868504b21794027853b2246181a027c443087e013c10f835f01160d8438d80eb0d0a09642f281fb0316178474f83510805022e20a8c4b0566022c30b81e50312192c0c087e90db9005e00b90c50831097e0c491ef10ed0966221871b049f03ac8d3421f869e093c20a8259259a0d7c2068081043e097c15c89dd0d060f3c7b890b10d7a1b044e0857084bf105420692cd04be1a1421b91a884bf3bcc86186a70d7a3e8a10fc361049e105412c92cd06be104412f80cd0176156c2b08277003642c404d801b079a111c368821e84bf0d3c127841504b24b341af8411081a097c13882b9058a1a14245826304cb1af48154263a4221b0435385fb0b71097e0408277003642c412f86eb22e5097e06987e90d0a03ac8ae425986ba0ba2129c4fd04a621b43f3883f0f8e25644b081fd12dd094e27f883f1289093e1a583530a8212a425a824f088611142458489079a006c129424f86be0d841a9834b049e026c38d801b09161224129c67f0a821a8434e853f18221bd489080cd1f61093e1a9854109521a741a7846680230cac008423d8b521a9434f82f5145906ee0038a7681cb2a1428c8a7c81c727ec4ff8a1901962802063c6b30a96128428586d50d5643240638769106223dc41c81bb01c6) (ReplayFast.packedGroup 6 0x5b434c8ff2818f20a452c8986804f00e4767800700a6022c28d800f02d605a40b1802706ba028479e8fb7008e02dc05e80bb017e02cc10b801d016202d41b1839d2126071c0c684af011a186402f82511bc902d6767851b042e02c400786bd0bf2171c0a081d10e9102860078313022a1a8c2e585fe8073001c767851b0d7a023c00780a102d23fdc024835d017a02ec13480390bf217241b1874906260bcc11e40a1801e08fc047800700a60d8c02a87b2813f178c10b408b800e003c35e8ecf0a360d8c04585f9004a014c544809d8bf20b64578851b013a027c1e88b16813f17e459d409d813a08dc59d409d9c5a095c12e8dfb18a63cf40b180bd017644ec3d8408b86c63b3c0078af10a36023c030cb09162e269456180611669009e1ae802680e30ecc0384087810e094412a8c16810f305412e8d6880fb35cc12a8c2080df1b6c0754069847e1eca029c35d00f900a64c380d4804f003c88a8093057e3c0200ec6bd0bdd004e140829b1329003e35e81451d9e17ec28485fd002611cc014806902d60e740138089003a3e9c0238f3d2176148428d81690176003c462835d04d20d8c1b28b5d040a271424f8e9f011a014c04584bf010e1efc3cf87f1013a0fea00ececf00521af42fd80270112058c1ce816b002611cc2fe8509028a0d7403790bb0a42146c915836502d2231418986a505ea1a14328809f003a00e41e3853d21f100761ce8473088e007204fd26d06aa449a00ec363138a0c4c17a86a506ba0e740348473013e107400e8ebf01763fec04680530116021c3cf83fb0142359c5bf82191269028648c8477123d027e4e292b103262b5c046805301160ed485e409d96fe40bc49a408985de058c19b40279d9e009c3c48169207900a62fe85fb0d7a00a40448027013902263a58088813b0d7403792490052003c3d94029805217ec76786bd0a360092007c5fd001d02261778285211e40f2037c6811e020af410b40298bf6004c2398145000e009c2fe8ecf0a36261c14586811e020d8c0e383710622153a009c0071d9e146c009867f1e0217f4014806f02ba0dc4192802b003207fa014c5fd002619fc7808ecf0a42146c8f481dd0d9e0d942c580290bf6009c2c385450a120514034835d1d1205a47db839d06c607a41898ffb01120b5c27e808b0d560ecc4b68645107d022e4ad84cf12ba246c37f88fc81130ffc168879f09fa1fb4043895b18462572043c7bb2096231c4b1407180e2318c12a8e2a80e309441a1406f802619fc8f483650b1605b42fd80270d06015e18887b280533c6c1ae83c71f52154c1b8893102d9004e2fd81451d9e00a40099079000e009c2fe86bd0dc2146c02b806f00e2076c02c815d02ae006417a831306c60812038c1550cda04fc481898718fe309c3408fc3190e1cbc22d82b50ba202d2037c0571d9e17ec0a28029002641e4003802703ae261c3408f01057a44ea02bd22b1d9e146c29085fb028a00a40098007004e1af40b1816b02d20d7403882f500ae0d9493640579d9e05a40b5839d0366015c0a280290bf6001c0b185210a36009c2fe8363088e01ba038c39d0bfa17ec189836506c63cf40238447040a27d429a805700df01bc0298df880df247448c891b0a26248202fce3d1c4e35b40be8dae8027001c1ae92490d7a05142fd802923d21a040139127016609a405081d50bfa3b3c28d88c5130e05a41ce8f3d00ae004c1b1844700a639a4723824b1c35014e56388fb12b6133c48d86ff12b900a62fe86bd0052449c1ae800704d202840ec805303de479c1e340538bf6001c0138029224e17f476786bd0a420d940298ff706ba02ca029c00700a60d7411c816c80a70a1c41b89b280533b3c2fe922b0a42146c1b280390bf6001c013802880730f1c7fb806f06ba27d42a983cc805326cc007c363122900162a586b30dc21b5426a85750cda0014212862708f600a402986370c7218ec02f845710722094418844f1e12143c1b787770e8a1ebc0f1843100e2124c0cb833f007202240cd8dd71ffe36440e28f250ec2003c0818267068d00e621284351a4600e40738c8480e310940cb833f09aa42ac3ca80710ae211a42368087033610d41d58039072210ac0738c7e810f021c0458fff1baa1a5c6e7408b9b1e1a5c6c6408789b63c946e780fd031901c621281d703b601c46ad805b24423c940d1800f020602241c64071832e06640cd81bf1a52027465a405f800a1094313847b00a618ec31c857509aa1acc2a580290cda1b8403885692156149404381e303c2017c04f857117ea075c0ed836b17d206fc5f2405f88d211b45fd8bf700f6017c1ca83ba810f1354370857500e215a42928005084a19b485586890c4e11ec029863b0c7218dc359854b0052160c5f587e10fc61f7c8bb873f0f5a1f24751846908da10c4782857d17f62fdc1b7805f072a10243d487ab1e861cac39183d5010e143c79a84e080e30014212847b0aea152c33684b280a7152c359849c805319b437086010c6a23dc01490ab115a2ffa014cc0109322ff2002c029000a012e35f90d6800b001402586250d52113c2a586b311ee18d445c80c7160d012e002825915d611f4287808b036e0dac0038aa8805300a412f800504b2152c359804b0d52189447b844f0c6a1d2c556404b95d62f7423e850f011500a612f88b7000a)))) (q (q (ReplayFast.packedGroup 6 0x9ec05e80d1005e084485184fb116e498c02080030092018c2e8800d1979000e13d821100ee01d466888a7000622742e5854b00cd018e119920d1d5201dc02485d11b5e36a46d586730dc61a1447a404984f60844119807700f601d403c8cc71b96000c37185cb00c501066ec8db30ba2374a00fc00906ce01dc03a8611003e333c6ec801d1bae00fc16e8dc90ce622fa00fc00906ce3aa400f804105723de2020c07700ea007465e82511981007622f801c803f000400f8077000e0e14437887d11860dac6e6403f8d0a45e47b9401f801218441b38001114e01dc03a857b003e22fc34291791ee63bec65c401f88f6230c44a854918222282004c07700f2074c6e0801f007e01046de8009114d010621c845f0c161bda004c1d300ee01e4004403f80f201dc6e18001007e23a447286350c7a239c2fd88b6807f01dc03c81d306ce00340048dbc803f01dc03c8dc108d6074c03b8079035e3664453857b1b7a007621c80ed092900262bd81af1b3100061b38197014602b4054807300ee01e4370800f0d7a020c52480010012449c8f4801d03a6370400380b3169e007c6cc803f001a108c6de85250af615443ed81e6807f074c03b80790c8e415c6de857b114d00763078ac88013000404183670d7a00fc0048f01003a01240038040809301e403b800f036a216c45f887d10c218a45d04041801e2d3c318807700f22f9c0e980730082159459080910cbe07c40a188b724c6369c6dc85cf117e082445c401d80123c040008367010600fc0e98a490d7a003c03980db0ace001c00e80419bd20c043ac401d8cb20124048841a801300041b38083007e074c52486bd001e01cc0ee8009003a157c52b91050eb202441bb8300803b01dc03c800106ce020c01f81d3001200346de86f11b8607741b48be714921af400780730ad6010492c809101a6007415e837f1b6a19cc42e88ef10d20b9466d888a808316d4353800700f201dc6e183010522369c27d88b724c617446dc400981060d9c000803f0de201e403b8dc30d7a002430a807700f216bc2db88b724c636e42e88da7000e0922004c03f03a629240cb8009015201cc03b80790abe446c6db81af0c2a1bdc6cc85b7012a10e40e581b11b7a045c697804109da36fa01fca490d7a01dc03a8ea9159218443078f0103ba49cc1dc87830a6602442b58cbd19a213cc8d99155198d000604186bd06ce0004564860f23d23c040e492728003020c0d58a49001e0d9c0cb800900ea01e4044853701be075c801819501ba421453484d5237232ac0158019020e16a41188001034e33a466b8f930e521c9401f4089a24e48b40ea80070705020e1b38083035602241b386bd00ee01ec03c8dbb15920b0c3d3807b00ee01e46dd836701123bc41018da504221af45648083001e191c16e8dc500ee01e442d887d10c20a245d0408986ce020c35e807700f601e478080891b763aa456489411de636b40da820305ba36941258dc481130d9c0d580838d7a01ec03a807919fe168c5648083224e3c048018ef30f35020e03a807b00f233fc2d180070d1501fe37188c280e301d46888d0d195e137446e88df0a92236a034c6e3113a23a42a388e280cf01ec03c806391da4104479405786ce015a02fccf71a4e174468f4059a326469478c405786ca2184291807500f20d84031851710b60164440887f1106143402b85f9110e0ecc27c4059a0ca151403a807920321dec3be87c90eca13dc44e88af112222640fe85f9116d015e1b0887f110601dc03a88b7070e0f4468e81ab1ba101565588a9f154a032c5574053800e27da024c00f015500e62cd895e806f0c6403f4029922625341fa83ef1c89009e1ef83e1005e2a3a012c50f10350086250850d07661d4c25f401d83e2034c37a82bd0d09003e91583630d7a3b3c00e816900420d740078025022a0c4c05085ff05e63fdc02480bd017608f43a440259d9e003c16c86bd003a05a4010805306ba058c1ce8365004e077c045851b011e3cf47db804700aa02dc05e80bb017e02cc10b909304d215ac05880b5010a071c0c684af011a186402f82511af2371c6838f651cc50086044878920790076003802703be1af401b801d00420bd4092816d062601647e0402180420344067913b1d090086767851b0d7a00742fc8025006e014c00780210b9201a2010c36305b21ecc01484930e263b2c07687570ad60f8c1d3401d806e151476780530116146c28486bd011e003c2ff808500ae04640988125003a008403384730b0a0d8c3d98205093e03dc318807115b600e2033c23f130e1ecc1878292804303142808020803b015c0078ecf0bfe00dc02983650a361af40478285078e24c435182f1061e00842a987b30106007202bc00f0bfe00dc01381df01ce045201bc35d006d00e658084c10f7e1c1c33d82cf133900de01b912700a6003c0498056806f449c01381df0d7a0d74306816c804f0d9400780d5000e00e401380371d9e02840b38053058d00de1888ecf0a361af404f85f9004a171c1138221004e00e40038053001e031c1ae8ecf0a36003c35e816d00ce03ac7f990b9006e0bd4293409f804e00e4188809e80e3053c33b8071160103ae767851b001e1af48f4826901621c4c033409f801e17fc00386bd06ba027c0b680e71595027e0038053001e147404f80c681cf) (q (ReplayFast.packedGroup 6 0x17f4544806304464a4c53c840508f2189c2a2834480c72a2c54481cf150a0f4436a850d01823a5c53c8661058a01b2010c00706762a1453b83d11506018c010822280c7001c19d8a851506166c10d887120ba133438c87990232049c1d587330fd61fd43ee876f0bae10841b982550c62406c539821d1881017e003833b0606042c28b8a7d151600f42a68ea10d7e2a1434e852314ee017c2fe8a892302210c42287c90e0e07f43028223252629e202fc00706760c0c085851714fa3a8435f8a8514ee0f44545803d0a9a1abc34d869d0a462a0c02f8223099a0eac39987eb1dfa1f744b58421080218c4309901a80bf143423740598c6a18742a5888f002e21141288816803b1aec2a384a5046e0f4400e8f1308021f2c3fe84550bae18c42cf819c80af1ad42a481f90a5215fc50c84010fbe411c3094041800211d201ec00714fe0cec508800f164a0d7455c80411646015c2fc8b1f055618dc4228707032200f202bc33b142201045918ae7163a061c58d8049011e2bfa020cae7067628442fd8041163e1b042fe8b0d06c62c741e886ff1335012623e851102f10106750833b1422023c57f8b1b001e2c942fd86d3163e17f428d8b1d16d22c3201ec36313350036161808107a61c12004c6bd00121dcc0a285fd036a3b3c35e800f2492146c01e40099e0218c489385451d9e1424007922b2492146c08580d5000e0024006403d807a0cec5078a15142e00fe0fd8a0c807b1af4003801f006b001c1118a7d150e1b94541401f801e27ec4fe89f903f627fa006c00d03122802006c47d0cee2a0c53d8a7d0bf244bc54240098676283450d8a0f112611f450a912f0bf2285a001c3ab1dbd0006000886100060cec4374001800621bc03b800f1186000439e8777101a00fa000c00d00ee01d401e88a7006a000c4378ea10d7e22dc11b869f001e230c004800100ea0d741898385003e451c67980e9030500f600788c3000621bc03c835d10fa007c945878110921ba485b889c80070034004885b00ee01d48fe88a7000606840d181df0232054c44e803d0092003c1ae88c310fa1b5400288bf0bf617f445b8039115d00f6006800900ee01d48fe88a70006068c08c81a103be054c0008521249241340b88177118615a44da818f1e66333a001d1fd114e00343a087bd0006230c007924910c242dc44c91691139000e39e8efd0e86200c3a087bd0e8e47f4453800910b601dc03d86d50a5a00f445088b900062184020874b11321aac3a187650e8a002442d807500f20d7481e887d042a01bc14688bf0c5a015a001c7430eca1d14004885b00ea01e400140578bfa22ba020c11923fa229c039874b05de04c409288990faa41cc877889c803b151c74e84a50d6e0f44287897080130024924807700f6015c39e8efd0eee007480a852f094a42dc469401d8012003c00e88632032010202bc009001e0126000807700ea2134430902311310026461801d114201dc03d835f216e002444e877f0fae14c2020c35f1109007600e835f10f9007600e800100ee01d442688c3001e218480c877f0e8a408c0d18983113100fe1ae887c803b00741b1835f216e000403b8075109a218443e889d20321dfc3c087451092408c2ca88990e9621ba00ec00100ee01d442688a706be0d8c43e886120321dfc3a29023003a226201ac119034500760d1811920b90036000884c801321f480c836310c1000602b83610001000e27b88af0bfa03e445f4001800e000c000807700f621f446188a710de0dac406877f0f021f5c424852d10121654450854520022272001c0770006151400e800710fa21bc4068f690af9000e03c800d0012000c03a81ab1a05003645380010012003445b8035000601d403c80070bf60e1467c81a520ae378c2bd8e60807b01ec03c86230c121a1c36f4035806a0072006d0b7001900d600f800710dd007e1b5887c803b0004461400d8b9a0024001800124c6229c00688df03561c741e888ce8013000c000836700ea3aa411291a30012044c02c80cd030a14e42f986c10d861afc0ab9263116e06ac02f801d00fe33cc2e88d0c803b344c6908cb709ba28e2004c00303560d9c11286110012007400f80751a4e348c45f867305b2342a00fcea900ea17ec8bc803f116e09d402f802f07b90076004861106ce0894754800300ea117c00e801f0bf622dc82d805e803f0d9c020400986ce000c0008009003e00f401a871308be30d402486bf135e49e2024cc350c22468c11284931822065484286a70d8201a49318070806b117c308800123460d9c1128ea900ea03642fe85fb116e1a0c0528063186a012401a8495067209d41ac80f300561b0436186d10352055c0b7404986ce17ec45b85fd000201d46088365210a012435385d10d8201a4686406381b23aa4066827506ca006c75c80490ba22d32024c11d19cd00f6308800306ce089402491790d0a09d4015820f007a3dc477d8f19186a16840d490b1072e1b0c368815702e1012600f800906ce000c16c8001114e468c03a80490af622fc33981a719b1012603a807f1a1d007e0d580028013000c0d58003003e01d41b388a7044a002411280750af2146c69240418936124c38980bd1822340200fc001114e230c006c54b113900260d38ce480070d9c004822506ce0024754800100ee01d400f811301c2) (ReplayFast.packedGroup 6 0x240088003021e0444082800b0626053400c8037143a28145078ea11d260dac0138a1280330064082810f00160c4c086801500060d8416c89070f66057c79982d6803300440018105021e002c189813b001200541af8031021a043c1af8011000604140058313029a0524088801900123a8450989c70ad21cc405c8eb902be058c4f891371439002e088810f003200ac09d800b06be0d8c1178fc1006f00440018009002a00c635786bf1436285c50e8a05046e00b615582ed06d6163a005c111021e00b400a8011038e171c2e486a7001617e436886c107be00a406a400ba022071c2e4836506ba002400a8fb702be3ccc79e80bf020a0434088810f005a001c0b180d50bce002c2fa83f0804f1e445064021837203fc06b819f00763caa00fc00f10b1005601c801f0d82005404785fb001e004400386d1004200c401a803707c241dc8608d9d004e24148f88929144a0c6407d4037802a003c0188035003e1b4400385fd0d3e1b0401f8045026200841b2869b0d3a023c2fd801106c60d741888181070a07b40d6803724d20a941238245229618540178f5f07962b44109809701a20102014c029063227ca018c01f0da2005400385fd0d3e1b0401f8045026200841b285fb001e00441b1835d062200c41c28043006e091c066851d220100de3d98683006e2492021c5fb0022001c75f815b1d7203c48a487b101920fac12682571c6100fe0038313007e203c1b18f3d038e0f62010c039002a17ec27f802115d900fe00383130d3223c201cc5fd15d600442fe85fb166208dc00f86c1162200540478b03000e0f4428680390a46051c1c38e4e8073005400780110bfa2cdc5888007164e152c2b7884710be202200fc015011e17ec00785fd1d421b4c284851b003e2bac5818b11166e2c9c59881eb0a322d8c203854b15f20eac3e387c9166644bc1b287bb0fa21f8c239893520e63bb4114803c803f1b4c28d8509002a023c75085fb001e004400f8b29167a2c4c5828aed0a9615bc35a84a122ce211c3dc91f31011007e369851b003e00540078b190daa00e41b18998803f004435c86d30a123a8400a808f001e007c5858ae31602121c1e8854b0ffe1ff43e68845204e139200fc011002a007c27f80218072141200fc487117a459a00ac5fd0006005450a85fb216e051435e9249142e00fc50740158022000c2fe8007142a282450e86a90bf642dc35a8a17141e08dc2cd83d1090e1bfc3fc880112fe1fb43dd87090e2e282c8b38a0d0a420d7c2178385140a0bb41b5831f0642135c74140118376001c0088575002a1b8400f802113ed0106370803d0ae61534147401f8022145c00a86e1000e3a84291808f0d7e007c54e8a970a1a0d749428042803f004428b8007003e0f4453e401f8022145c0038a7d002200d40478523000e007c0a3850d14f500d6750869f03061c2c0b28312803f004475086bf0a46145c1c380110a46007c12e825b04aa07047168dfb00521a0c2e48186803f00440478523002a1b840038c810a1a0d741c2889718e5005601a8007002a000c5014015a45600460038011000600540208a01140617ec35e8ecf2492146c2fe801e8083005401ac007001e2a2a00ac007150200d40088007002900d6025808f0022001c5448a7b150617ec1d990b701c900460088007000600d4924808f0bf2280c08589ff03ea3c5c4fd4035800e00d4284804f0a220102027c0350a12001c580850f209e2a5201ac04b000e29ec0018035000e29e4007800708f20ebc85b8a8b15022f7c53e404b8006014a008c0071502004402a804b001e42dc027404b8096284a02ac011000e0172020c50d209e2a6a01ad0b7008200d4003805500bb023c4fb4055800e013c5528aa316d62c02027c007009e2a640248aaa809f001c541847d000e1aa4312804904a62a52025c00713f201244fe4041806a001c0208129015e284c50189fb0bf207d44ff4041a16e00d42fc800714fa001c0208b01153207d454b404180960f44020404b800e2a12020c007150219b4003847d03ea0fe489780550756151c053803c806b19b4003800f1d9e284c28485210a3611f44fc89fb009227f42fc89ff01c644bc1e8854707f2026401e4003800e0cec0018ecf0a12004409c85f90bfa2a1454485210a3648ac1118a7d15020f44065847d105a2a1c1fc912f14f20eac2a3805d0079004619d80071506000c0428ecf0d7a0cec003821b0a42146c1118a7d10ce07ec01a862d150a04dc4c4400380420cec0038a8b14ee00445418003151204040248a850096088a001c007067600842ba8a8b000629dc0088a8323ae21ac43885fb150a42dc53e850f07a2010420384c304462a1c53c8521009d004619d80210aea001c545800323ae004400ac5fd15110046003833b14ee00442fc8a8480230cec003824300be1444111400380420cec0038a8b0daa29dc0318a8304360044544804904461484254800309990046003833b14ee0084545806315061b5443885750d5a17ec85b8a8514fa101c2cd84c30a96143c5438a79002229cc1738f0b093e128400a82230a0625da031c007067629dc2fe85f915122a140fa90b714f9017e0fa8a7d0d5a02bc08f8a7880430cec1818007021621c454585231d42145c34e869b0d5e1afc53e8a8514ee017c2ab8183074207cc0f680d30042))) (q (q (ReplayFast.packedGroup 6 0x2c42c8201001e0d8c015801b06ca49a41ae8235002a269c4d2898d11f242dc4cc8005133a3a8415285e910f63cfc52289a2802f000c1b1813506ca0024003800b10b20034934801102ca05a4799815b028e005c140831b19d6003a00bc183006d003e0068007001649a472e82571c0500360018015047d000e001800f1426003400580070a42051c8278a0f0a1e2822007c00d000600240058015000e147c28b8ea10306286c50e8a0f054a070c34e85e903da04840b284cd2296451c50b90c10c6e008c12b825d1891003600a86cb001a035400786bf1d4217e4016400f800600540088a1b0012287435a86d5000e002c11a8a17020228544c58a191d0e29142cf839f002e1fe418b84010a8a157440f400d801200440018a1d002a286c003800b24d208d400684cb048e46c41228a17019a00ac105820d0c2a1cec50c8a0506d62912006c003002a004450d80d5141a00f42518009143a1afc7508a13005a144423e85a700ad002600580070012132c941802b005e082c48792491d9e146c25c8003001e1714509800b000e002426586c52506082c2d98771002a035450d8a0d0bf2012450a400b8016001c00f80150032003400180150022286c0058369000e285c11b801d1d9e436450e8ff70202291450a8a191e7a01aa00ec0110006285c00a8a1b00160da4284851b0a42148c2ff80d5141e283450983d1003a032c0128026801b000c00a80111436002c1b48021142e0034284851b0a42148c2ff8a0f01aa283450983d1003a032c09e802788fa199c01e8a1902120fe404c8a0a801b00440018021142e08dc00a8a1b00160da40038ecf120a436450e800d1f02040452282831429008600a80198d7e17e475080d521ae00b2005c015000600840188019006a0594013800b142e1afc2fc8ea101aa00b409788288017008400c803502ca009c07a8f75001200440018031143a005450d800b0051006600a80310da2148429180d5005a17e400c4035801200440018031143a005450d8021001605cc07780351eea3b0c01d8a16806b3b0c010814b001200440018031143a005450d800b142e08dc0808637142a1c2c064806b04ae198471b403186c600d40108039001600fc0b9814b011e0d740088917002a0b6401b80310082094418e8d7680830b647148d511c7212f403240318016002400a801106320c6c01882cf1ad100d601c800b007e00d40b94039804200540b28038807f0054010816b007308fc0134021802a002c004801100060084290808f02e205d450d8a1d02663afc01c85f9142e28f401dc2370c6e141c72140398a423b12010c01501aa002c0088021030e00b401c8b09165a144448b851b06c6018201cc01501aa00840c38009005a17fc01c803b16162c044968ec30a362bf4002835d156900ee00a80d50042061c00485ff0d7e00ec59786d50da62c9c284811a8077005406a8021030e00240168039001600440248511166e24d448b851b162200141ae8abc805b00540018a1b141a28540248a128043005406a800b0022000c2fc8021141a006436886c1122e143450740218bf2005406a800b00120044003823f004e00d41b18021165a2d0c5848511122e146c58b809d0a9641e46b84021801217e41b1801100422cf411b803a8043005400485f9047e009c06a800b0022008409885f902d200d475f891701e228f41b18037059e00b411b86371c6d00b658285111651008601c800b02da05c41ae839d006a146c0108937157e2ca40028b1280430d7400886b5002a03540058003046e00fc1b5802d149e35440108cf2807f2aec0fa8ab68077002c004801500220b644d382cf1ad20c6c7144039802a00e40a880268073005406a800900160044001803f02e200ec28d85210a4600e479e80c906ca095c50d8a0d142a08ac509403f825e04b40958169141a3ae448b84910a22284a01dc009001600442fc8015000605c428d852300723cf47fb836500d6286c50e8a0f142e284c02c8a1880731e546b88365143a283c2a58a12805308dc31b807d0636390a013c00b0022021c18e831b0051002e0138363001500c63bc8b428053313c12e8e288017002c014815d002a3b12005c01500522b0c16c80270016001c1ae8039217208543e180310d421664351869b040e08141b2852b091a01347ff85ff0da617742d7816101aa26b441a8a5e806300a4013801505b200e43e1808f0016001c018803b0a36148c0ab80d5122a033c38983db130d00ee003823a806f0b044ce40318052009c00a82d900721f0c003835d2172002c0af81631f6e011c82c845d1fe21a9c7ff8f330d8206040bd80368053005416c8027005200e42e3803080730c4c3d9869f02c61b4a018c007004e005416c90b90bf2002c2e48227074e0c2c01840378012004401b8cc313e224ca01bc007063221cc2fa4031800e005406a83650962055c05d80cf039a3cf404d83e1030229544c34029802a03542fc8027011e002c008800702b604c40ae812d008a1ecc02885c90b8e088401481e51dc212c46ce4027804e002c09d8009002a0044001800701aa1b0435f803102ae283c50b835f05b225fc50d80cf07a208dc16783e11c59009e00a80d500063a845098a1b003217e450a804921ae283200cc009000628747508a13002a035450d8a1703ea42dc507400b8276) (ReplayFast.packedGroup 3 0x1c1c009808d00b624cc0de892a800b000c1b1800f0016001c0028245002a09042fc81c70f120c440668365216e061c28e8a52801f002c00380050482034405e80c3048a000c1898131024a005c28084d900060c4c09a800d002a17e435f80d5030e126c149828505c100160018363000e002c934800906ba0034008801b005e08041898135002e001418d8897195a42dc51c800f050205740ac81470306048a007c003026a0d8c1b2800b000e0062002c00b0402005c0018363026a00bc00d83650012001c42c800d001e001467580198f1e00cc05e80bf048e003400a90b70bf20f3406a83db05c100160018009000e)) (q (ReplayFast.packedGroup 1 0xc2c9279113017a033406882c91ff64a8c56f8307011e42dc2fc86d31d422b340ab826101aa126c2f585090a3a4a9c87c841f00c220c441183c70fca) (ReplayFast.packedGroup 0 0x4003800b24d2000c004835d001a00541b28363000a1a9434f82f5061a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26089 : (runProg 6 (evenMask 217) (s26089,get4 s26089 0) p26089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h46 h64 h76 h94 h96 h100 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s26089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5324,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6705,Z1871,Z1871⟩,⟨Z2719,Z7498,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4383,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5436 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2052,Z6865,Z2052,Z2052⟩,⟨(R u116 Z2911 116),Z7777,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,(R (R Z5610 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2238,Z6978,Z2238,Z2238⟩,Z3321⟩,⟨⟨Z625,(R Z5196 u100 100),Z625,Z625⟩,⟨Z1598,(R Z5694 u100 100),Z1598,Z1598⟩,⟨(R (R Z2477 u46 46) u64 64),Z7262,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z5353 u100 100),Z899,Z899⟩,⟨Z1922,Z6763,Z1922,Z1922⟩,⟨(R u62 Z2780 62),Z7548,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z298,(R (R Z4439 u32 32) u96 96),Z298,Z298⟩,⟨(R Z1125 u118 118),Z5483,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),Z6896,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z461 u12 12),Z4961,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1367,(R (R Z5628 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u124 (R u76 Z2284 76) 124),Z7021,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3388⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5242 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z7302,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z5376,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1973 u118 118),Z6799,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,Z7602,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4466 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u46 46),Z6921,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R Z515 u12 12),(R Z4992 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R (R Z5649 u32 32) u96 96),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z7074,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3454⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨(R Z2584 u52 52),Z7340,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4263 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5397,Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z6825,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2872,Z7655,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z342 7),Z4635,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2212,Z6941,Z2212,Z2212⟩,Z3211⟩,⟨⟨(R u76 Z579 76),Z5022,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5673 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2440,Z7203,Z2440,Z2440⟩,Z3524⟩,⟨⟨Z762,Z5293,Z762,Z762⟩,⟨(R Z1816 u100 100),Z5859,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2644 116),Z7419,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6717,Z1897,Z1897⟩,⟨Z2744,Z7507,Z2744,Z2744⟩⟩,⟨⟨Z267,Z4408,Z267,Z267⟩,⟨Z1089,(R (R Z5440 u32 32) u96 96),Z1089,Z1089⟩,⟨Z2059,Z6878,Z2059,Z2059⟩,⟨(R u57 Z2936 57),Z7791,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4940 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1313 u30 30),(R (R Z5614 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,Z3339⟩,⟨⟨Z641,(R (R Z5209 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1603 u96 96),(R Z5704 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2487,Z7267,Z2487,Z2487⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z911 u84 84),(R Z5357 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1928,Z6775,Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z7579,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4444 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z5495,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6903,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z476,(R (R (R Z4979 u32 32) u96 96) u100 100),Z476,Z476⟩,⟨Z1384,(R (R Z5633 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2316 u46 46),Z7048,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3424⟩,⟨⟨(R u94 Z684 94),(R Z5247 u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1706,Z5775,Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z7321,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z5381,Z969,Z969⟩,⟨Z1977,Z6805,Z1977,Z1977⟩,⟨Z2854,Z7608,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R Z4487 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5524 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z6926,Z2171,Z2171⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z520 76),(R Z4997 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u94 Z1474 94),(R Z5655 u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2404,Z7087,Z2404,Z2404⟩,Z3469⟩,⟨⟨(R u7 Z725 7),Z5268,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z5824,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2602 116),Z7350,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3719⟩⟩,⟨⟨⟨Z141,Z4303,Z141,Z141⟩,⟨Z1049,Z5403,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6834,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2876,Z7707,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z362 71),Z4671,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2219,Z6947,Z2219,Z2219⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z587 76),Z5030,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R Z5679 u100 100),Z1553,Z1553⟩,⟨Z2448,Z7216,Z2448,Z2448⟩,Z3545⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5299,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1822,Z6273,Z1822,Z1822⟩,⟨(R u116 Z2648 116),Z7456,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5344 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6733,Z1902,Z1902⟩,⟨Z2764,Z7517,Z2764,Z2764⟩⟩,⟨⟨Z288,(R (R (R Z4423 u32 32) u96 96) u100 100),Z288,Z288⟩,⟨Z1103,Z5458,Z1103,Z1103⟩,⟨Z2076,Z6887,Z2076,Z2076⟩,⟨(R u57 Z2943 57),Z7818,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1331 94),(R (R Z5619 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2253,Z7006,Z2253,Z2253⟩,Z3355⟩,⟨⟨Z649,Z5228,Z649,Z649⟩,⟨(R u1 Z1663 1),Z5737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7284,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R Z5362 u100 100),Z915,Z915⟩,⟨(R Z1948 u46 46),Z6785,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2825,Z7583,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4448 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z5507,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6909,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 Z480 76),(R (R Z4983 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1388 u92 92),(R (R Z5638 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2321,Z7059,Z2321,Z2321⟩,Z3430⟩,⟨⟨(R u94 Z695 94),(R Z5251 u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1724,Z5782,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z7328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5385,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u7 Z1987 7),Z6810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2859,Z7615,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),Z4544,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u32 32),(R Z5529 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6931,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨(R u76 Z526 76),Z5005,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u94 Z1479 94),(R Z5659 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2425,Z7098,Z2425,Z2425⟩,Z3475⟩,⟨⟨(R u71 Z740 71),Z5273,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,Z5836,Z1773,Z1773⟩,⟨Z2632,Z7379,Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4320 u32 32) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1060,Z5414,Z1060,Z1060⟩,⟨(R u71 Z2023 71),Z6848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2882,Z7717,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z366 71),Z4712,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6955,Z2224,Z2224⟩,Z3257⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5038,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1574 u32 32),(R Z5683 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2452,Z7224,Z2452,Z2452⟩,Z3575⟩,⟨⟨Z799,Z5307,Z799,Z799⟩,⟨Z1829,Z6513,Z1829,Z1829⟩,⟨Z2655,Z7463,Z2655,Z2655⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R (R Z5348 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1914,Z6756,Z1914,Z1914⟩,⟨(R (R Z2770 u118 118) u125 125),Z7539,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z293,(R (R Z4431 u32 32) u96 96),Z293,Z293⟩,⟨(R u94 Z1110 94),Z5472,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2080,Z6892,Z2080,Z2080⟩,⟨(R u57 Z2948 57),Z7847,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4955,Z440,Z440⟩,⟨(R u28 Z1346 28),(R (R Z5624 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2275 76),Z7015,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3382⟩,⟨⟨Z653,(R (R Z5238 u32 32) u96 96),Z653,Z653⟩,⟨(R u65 Z1692 65),Z5753,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7295,Z2507,Z2507⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5369,Z943,Z943⟩,⟨Z1954,Z6793,Z1954,Z1954⟩,⟨Z2833,Z7597,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4455 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5513 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6917,Z2131,Z2131⟩,(R u57 Z3033 57)⟩,⟨⟨Z491,(R (R Z4987 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1392 u92 92),(R (R Z5643 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2339,Z7064,Z2339,Z2339⟩,Z3447⟩,⟨⟨(R u7 Z710 7),(R Z5255 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5793,Z1735,Z1735⟩,⟨Z2556,Z7336,Z2556,Z2556⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z982 20),Z5390,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1995 7),Z6814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,Z7627,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),Z4580,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5565,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2194,Z6935,Z2194,Z2194⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z573 76),Z5014,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1490,(R Z5665 u100 100),Z1490,Z1490⟩,⟨Z2430,Z7166,Z2430,Z2430⟩,Z3505⟩,⟨⟨(R u71 Z748 71),Z5286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z5846,Z1791,Z1791⟩,⟨(R Z2638 u52 52),Z7396,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4346,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R (R Z5432 u32 32) u96 96),Z1073,Z1073⟩,⟨Z2042,Z6856,Z2042,Z2042⟩,⟨(R (R Z2900 u52 52) u64 64),Z7731,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4924 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z6973,Z2232,Z2232⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z599,Z5047,Z599,Z599⟩,⟨Z1592,(R Z5688 u100 100),Z1592,Z1592⟩,⟨Z2461,Z7243,Z2461,Z2461⟩,Z3591⟩,⟨⟨(R u1 Z814 1),Z5317,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z6635,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z7493,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5326,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨Z2735,Z7503,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4387,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z5437 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2053,Z6866,Z2053,Z2053⟩,⟨(R u116 Z2923 116),Z7778,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4933,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1288,(R (R Z5611 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2239,Z6979,Z2239,Z2239⟩,Z3326⟩,⟨⟨Z629,Z5197,Z629,Z629⟩,⟨(R Z1600 u96 96),(R Z5695 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7264,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z5354 u100 100),Z908,Z908⟩,⟨Z1923,Z6764,Z1923,Z1923⟩,⟨(R u62 Z2781 62),Z7557,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4441 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6897,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z4966 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R (R Z5629 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7028,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5243 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5763,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z7303,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5377,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6801,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2850,Z7604,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4467 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),Z6923,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R Z517 u12 12),(R Z4993 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5651 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z7075,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3455⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5815,Z1757,Z1757⟩,⟨Z2585,Z7342,Z2585,Z2585⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4283,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5398,Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z6831,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2873,Z7700,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z343 7),Z4647,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2213,Z6942,Z2213,Z2213⟩,Z3231⟩,⟨⟨(R u76 Z581 76),Z5023,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5674 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2441,Z7204,Z2441,Z2441⟩,Z3525⟩,⟨⟨Z773,Z5294,Z773,Z773⟩,⟨Z1817,Z5870,Z1817,Z1817⟩,⟨(R u116 Z2645 116),Z7425,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5341 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z6719,Z1898,Z1898⟩,⟨Z2757,Z7508,Z2757,Z2757⟩⟩,⟨⟨Z269,Z4411,Z269,Z269⟩,⟨(R Z1098 u30 30),(R (R Z5442 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2070,Z6884,Z2070,Z2070⟩,⟨(R u57 Z2939 57),Z7798,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4943,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1319 94),(R (R Z5616 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2243,Z6989,Z2243,Z2243⟩,Z3351⟩,⟨⟨Z644,Z5212,Z644,Z644⟩,⟨(R Z1604 u96 96),(R Z5706 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2489,Z7269,Z2489,Z2489⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z912 u84 84),(R Z5358 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1931,Z6779,Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z7580,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4445 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5498,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u76 Z477 76),(R (R Z4980 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1385,(R (R Z5634 u32 32) u96 96),Z1385,Z1385⟩,⟨(R Z2318 u46 46),Z7054,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3425⟩,⟨⟨(R u94 Z686 94),(R Z5248 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z7323,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z971 20),Z5382,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1981 7),Z6806,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,Z7609,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R Z4494 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5526 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6927,Z2177,Z2177⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z522 76),(R Z4998 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u94 Z1475 94),(R Z5656 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2407,Z7088,Z2407,Z2407⟩,Z3470⟩,⟨⟨(R u71 Z733 71),Z5270,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),Z5827,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7363,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3721⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4317 u32 32) u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1053,Z5404,Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2877,Z7708,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z363 71),Z4674,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2220,Z6950,Z2220,Z2220⟩,Z3254⟩,⟨⟨(R u76 Z590 76),Z5032,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1566,(R Z5680 u100 100),Z1566,Z1566⟩,⟨Z2449,Z7220,Z2449,Z2449⟩,Z3566⟩,⟨⟨Z788,Z5300,Z788,Z788⟩,⟨Z1823,Z6329,Z1823,Z1823⟩,⟨(R u116 Z2649 116),Z7457,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5345 u32 32) u96 96),Z859,Z859⟩,⟨Z1903,Z6750,Z1903,Z1903⟩,⟨(R (R Z2766 u118 118) u125 125),Z7518,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4426 u32 32) u96 96),Z289,Z289⟩,⟨(R u94 Z1104 94),Z5459,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2077 u100 100),Z6888,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2945 57),Z7824,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5620 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2269,Z7008,Z2269,Z2269⟩,Z3359⟩,⟨⟨Z650,(R (R (R Z5235 u32 32) u96 96) u100 100),Z650,Z650⟩,⟨(R u1 Z1666 1),Z5739,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7287,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R Z916 u84 84),Z5363,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1949 u46 46),Z6786,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2826,Z7584,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4449 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6911,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z481 76),(R (R Z4984 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1389 u92 92),(R (R Z5639 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2332,Z7060,Z2332,Z2332⟩,Z3443⟩,⟨⟨(R Z700 u110 110),(R Z5252 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1726,Z5783,Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z7329,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),Z5386,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2860,Z7619,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z333 71),Z4555,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z5550,Z1212,Z1212⟩,⟨(R (R Z2188 u110 110) u122 122),Z6932,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u76 Z529 76),Z5006,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u94 Z1481 94),(R Z5660 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2426,Z7123,Z2426,Z2426⟩,Z3500⟩,⟨⟨(R u71 Z742 71),Z5276,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5838,Z1787,Z1787⟩,⟨(R Z2634 u52 52),Z7380,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨Z194,(R Z4322 u100 100),Z194,Z194⟩,⟨Z1067,(R (R Z5418 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2030,Z6849,Z2030,Z2030⟩,⟨Z2888,Z7719,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),Z4719,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z6962,Z2226,Z2226⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5043,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1578 u32 32),(R Z5684 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2453,Z7226,Z2453,Z2453⟩,Z3579⟩,⟨⟨(R u76 Z802 76),Z5309,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1831,Z6515,Z1831,Z1831⟩,⟨Z2658,Z7469,Z2658,Z2658⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z879 20),(R (R Z5349 u32 32) u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1919,Z6757,Z1919,Z1919⟩,⟨(R Z2771 u125 125),Z7541,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z294,(R (R Z4434 u32 32) u96 96),Z294,Z294⟩,⟨(R u94 Z1113 94),Z5474,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2081 u100 100),Z6893,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z450,Z4956,Z450,Z450⟩,⟨(R u28 Z1347 28),(R (R Z5625 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z7017,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,Z3384⟩,⟨⟨Z654,(R (R Z5239 u32 32) u96 96),Z654,Z654⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7298,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z5373,Z954,Z954⟩,⟨Z1957,Z6794,Z1957,Z1957⟩,⟨Z2834,Z7598,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4457 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z6918,Z2145,Z2145⟩,(R u57 Z3034 57)⟩,⟨⟨Z493,(R (R Z4988 u32 32) u96 96),Z493,Z493⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z5644 u32 32) u96 96),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7068,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z713 7),(R Z5257 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z5799,Z1743,Z1743⟩,⟨Z2560,Z7337,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5391,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1996 7),Z6815,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,Z7629,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z339 7),Z4591,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1231 u84 84),Z5573,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z6937,Z2198,Z2198⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z574 76),Z5015,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1499 u125 125),(R Z5666 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2431,Z7183,Z2431,Z2431⟩,Z3509⟩,⟨⟨(R u71 Z749 71),Z5287,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u100 100),Z5851,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2640 116),Z7398,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4350,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R (R Z5433 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2044,Z6858,Z2044,Z2044⟩,⟨(R (R Z2903 u52 52) u64 64),Z7769,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z386,Z4926,Z386,Z386⟩,⟨(R u121 Z1277 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6974,Z2233,Z2233⟩,(R Z3263 u125 125)⟩,⟨⟨Z609,Z5050,Z609,Z609⟩,⟨Z1594,(R Z5689 u100 100),Z1594,Z1594⟩,⟨Z2463,Z7247,Z2463,Z2463⟩,Z3593⟩,⟨⟨(R u1 Z817 1),Z5318,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u52 52),Z6653,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7494,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5327 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨Z2740,Z7504,Z2740,Z2740⟩⟩,⟨⟨Z247,Z4391,Z247,Z247⟩,⟨Z1082,(R (R Z5438 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2055,Z6875,Z2055,Z2055⟩,⟨(R (R Z2928 u118 118) u128 128),Z7787,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4936,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1291 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z6983,Z2240,Z2240⟩,Z3328⟩,⟨⟨Z632,Z5202,Z632,Z632⟩,⟨(R Z1601 u96 96),(R Z5698 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7265,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5355 u100 100),Z909,Z909⟩,⟨Z1924,Z6768,Z1924,Z1924⟩,⟨(R u62 Z2783 62),Z7567,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4442 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5493,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z469 76),(R Z4967 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1379,(R (R Z5631 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2295,Z7033,Z2295,Z2295⟩,Z3413⟩,⟨⟨Z680,(R (R Z5244 u32 32) u96 96),Z680,Z680⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2530,Z7314,Z2530,Z2530⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z5378,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6802,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2852,Z7605,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R Z4469 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5521 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u46 46),Z6924,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z518 u12 12),(R Z4995 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5653 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u7 Z722 7),Z5264,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z5820,Z1758,Z1758⟩,⟨(R Z2586 u52 52),Z7347,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4294,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5399,Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2874,Z7701,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),Z4659,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z6945,Z2214,Z2214⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z583 76),Z5025,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5675 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2443,Z7206,Z2443,Z2443⟩,Z3531⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5295,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1819,Z6213,Z1819,Z1819⟩,⟨(R u116 Z2646 116),Z7439,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z5342 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6720,Z1899,Z1899⟩,⟨Z2758,Z7513,Z2758,Z2758⟩⟩,⟨⟨Z285,(R (R (R Z4421 u32 32) u96 96) u100 100),Z285,Z285⟩,⟨(R Z1101 u30 30),(R Z5444 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2071,Z6885,Z2071,Z2071⟩,⟨(R u57 Z2940 57),Z7800,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4944,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1320 94),(R (R Z5617 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2244,Z7002,Z2244,Z2244⟩,Z3352⟩,⟨⟨Z646,(R (R Z5222 u32 32) u96 96),Z646,Z646⟩,⟨Z1605,Z5718,Z1605,Z1605⟩,⟨Z2498,Z7273,Z2498,Z2498⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z5359 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z6780,Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z7581,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4446 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5499,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6906,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u76 Z478 76),(R (R Z4981 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1386,(R (R Z5635 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2319 u46 46),Z7055,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3427⟩,⟨⟨Z689,(R Z5249 u100 100),Z689,Z689⟩,⟨Z1714,Z5779,Z1714,Z1714⟩,⟨(R u121 Z2542 121),Z7326,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4071 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5383,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u7 Z1984 7),Z6807,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2856,Z7613,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5527 u100 100),Z1177,Z1177⟩,⟨(R (R Z2183 u110 110) u122 122),Z6928,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z523 76),(R Z4999 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u94 Z1476 94),(R Z5657 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2413,Z7090,Z2413,Z2413⟩,Z3471⟩,⟨⟨(R u71 Z736 71),Z5271,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z5831,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,Z7365,Z2613,Z2613⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4318 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1056,Z5407,Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z6836,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z7713,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),Z4691,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6952,Z2222,Z2222⟩,Z3255⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5036,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1568,(R Z5681 u100 100),Z1568,Z1568⟩,⟨Z2450,Z7222,Z2450,Z2450⟩,Z3569⟩,⟨⟨(R u76 Z791 76),Z5302,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1825,Z6359,Z1825,Z1825⟩,⟨Z2651,Z7458,Z2651,Z2651⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5346 u32 32) u96 96),Z864,Z864⟩,⟨Z1905,Z6751,Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),Z7519,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z291,(R (R Z4427 u32 32) u96 96),Z291,Z291⟩,⟨(R u94 Z1107 94),Z5464,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2078 u100 100),Z6889,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2946 57),Z7827,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4951,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5621 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u124 Z2271 124),Z7009,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3375⟩,⟨⟨Z651,(R (R Z5236 u32 32) u96 96),Z651,Z651⟩,⟨(R u1 Z1672 1),Z5740,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),Z7293,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5364,Z917,Z917⟩,⟨(R Z1950 u46 46),Z6788,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2827,Z7585,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4450 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5511 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z482 76),(R (R Z4985 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1390 u92 92),(R (R Z5640 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2334,Z7061,Z2334,Z2334⟩,Z3445⟩,⟨⟨Z705,(R Z5253 u100 100),Z705,Z705⟩,⟨Z1729,Z5785,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z7332,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5387,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u7 Z1992 7),Z6812,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2862,Z7623,Z2862,Z2862⟩⟩,⟨⟨Z334,Z4570,Z334,Z334⟩,⟨Z1224,Z5560,Z1224,Z1224⟩,⟨Z2189,Z6933,Z2189,Z2189⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z531,Z5012,Z531,Z531⟩,⟨Z1485,(R Z5662 u100 100),Z1485,Z1485⟩,⟨Z2428,Z7127,Z2428,Z2428⟩,Z3501⟩,⟨⟨(R u71 Z745 71),Z5278,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5840,Z1788,Z1788⟩,⟨(R Z2635 u52 52),Z7383,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z5428,Z1070,Z1070⟩,⟨Z2035,Z6851,Z2035,Z2035⟩,⟨Z2894,Z7723,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z368 71),Z4727,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R (R Z5598 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z6967,Z2228,Z2228⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5044,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1590,(R Z5686 u100 100),Z1590,Z1590⟩,⟨Z2454,Z7227,Z2454,Z2454⟩,Z3581⟩,⟨⟨(R Z808 u96 96),Z5311,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1833,Z6581,Z1833,Z1833⟩,⟨Z2659,Z7490,Z2659,Z2659⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R Z5351 u32 32) u96 96),Z882,Z882⟩,⟨Z1920,Z6759,Z1920,Z1920⟩,⟨(R u62 Z2774 62),Z7543,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z295,(R (R Z4435 u32 32) u96 96),Z295,Z295⟩,⟨Z1114,Z5476,Z1114,Z1114⟩,⟨(R Z2082 u100 100),Z6894,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z459,Z4957,Z459,Z459⟩,⟨(R u28 Z1349 28),(R (R Z5626 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u124 Z2280 124),Z7018,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3385⟩,⟨⟨Z657,(R (R Z5240 u32 32) u96 96),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7299,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5374,Z958,Z958⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,⟨Z2836,Z7600,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4458 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6919,Z2151,Z2151⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨Z506,(R (R Z4990 u32 32) u96 96),Z506,Z506⟩,⟨(R (R (R u28 (R Z1417 u12 12) 28) u32 32) u60 60),(R (R Z5646 u32 32) u96 96),(R (R (R u28 (R Z1417 u12 12) 28) u32 32) u60 60),(R (R (R u28 (R Z1417 u12 12) 28) u32 32) u60 60)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7069,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z714 7),Z5258,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z5802,Z1744,Z1744⟩,⟨(R Z2581 u52 52),Z7338,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4243,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5393,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,Z7634,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z340 7),Z4595,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u96 96),Z5576,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2207,Z6938,Z2207,Z2207⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z576 76),Z5016,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5668 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2433,Z7193,Z2433,Z2433⟩,Z3514⟩,⟨⟨(R u71 Z751 71),Z5288,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),Z5853,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2642 116),Z7404,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4371 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R (R Z5434 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2047,Z6860,Z2047,Z2047⟩,⟨(R (R Z2904 u52 52) u64 64),Z7771,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6975,Z2236,Z2236⟩,Z3317⟩,⟨⟨Z620,Z5053,Z620,Z620⟩,⟨Z1595,(R Z5692 u100 100),Z1595,Z1595⟩,⟨Z2472,Z7258,Z2472,Z2472⟩,Z3594⟩,⟨⟨(R u1 Z821 1),Z5321,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1843 u52 52),Z6677,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7496,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5331,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6716,Z1894,Z1894⟩,⟨Z2741,Z7505,Z2741,Z2741⟩⟩,⟨⟨Z262,Z4399,Z262,Z262⟩,⟨Z1088,(R (R Z5439 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2058,Z6877,Z2058,Z2058⟩,⟨(R u57 Z2935 57),Z7788,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),(R (R Z5613 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2241,Z6987,Z2241,Z2241⟩,Z3335⟩,⟨⟨Z635,Z5204,Z635,Z635⟩,⟨(R Z1602 u96 96),(R Z5701 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2485,Z7266,Z2485,Z2485⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,(R Z5356 u100 100),Z910,Z910⟩,⟨Z1925,Z6774,Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z7573,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4443 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5494,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6900,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u76 Z470 76),Z4973,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,(R (R Z5632 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2310,Z7035,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u94 Z681 94),(R (R Z5246 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1704 65),Z5774,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z7320,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),Z5379,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6803,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2853,Z7607,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5522 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6925,Z2164,Z2164⟩,(R u121 Z3056 121)⟩,⟨⟨Z519,(R Z4996 u100 100),Z519,Z519⟩,⟨(R Z1472 u30 30),(R Z5654 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,Z7078,Z2402,Z2402⟩,Z3458⟩,⟨⟨(R u7 Z723 7),Z5265,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),Z5823,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2590 116),Z7348,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4299,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5402,Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2875,Z7705,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z361 71),Z4663,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z6946,Z2217,Z2217⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z585 76),Z5028,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5676 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2446,Z7207,Z2446,Z2446⟩,Z3534⟩,⟨⟨(R Z780 u12 12),Z5297,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1820,Z6245,Z1820,Z1820⟩,⟨(R u116 Z2647 116),Z7440,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5343 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,Z6732,Z1900,Z1900⟩,⟨Z2761,Z7515,Z2761,Z2761⟩⟩,⟨⟨Z286,(R (R (R Z4422 u32 32) u96 96) u100 100),Z286,Z286⟩,⟨(R Z1102 u30 30),(R Z5447 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2072,Z6886,Z2072,Z2072⟩,⟨(R u57 Z2942 57),Z7809,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4945,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R (R Z5618 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2247,Z7004,Z2247,Z2247⟩,Z3353⟩,⟨⟨Z647,(R Z5223 u100 100),Z647,Z647⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨(R (R Z2501 u110 110) u128 128),Z7278,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z914 u84 84),(R Z5360 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1945 u46 46),Z6782,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2792 62),Z7582,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4447 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5505,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6908,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3018⟩,⟨⟨(R u76 Z479 76),(R (R Z4982 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1387,(R (R Z5637 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2320 u46 46),Z7056,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3428⟩,⟨⟨(R u94 Z692 94),(R Z5250 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1723,Z5780,Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z7327,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),Z5384,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1986 7),Z6809,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,Z7614,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R Z4511 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1195 20),(R Z5528 u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6929,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z525 76),(R Z5001 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u94 Z1478 94),(R Z5658 u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2417,Z7092,Z2417,Z2417⟩,Z3472⟩,⟨⟨(R u71 Z739 71),Z5272,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1764 u100 100),Z5834,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z7378,Z2629,Z2629⟩,Z3733⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4319 u32 32) u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1058,Z5411,Z1058,Z1058⟩,⟨(R u71 Z2022 71),Z6838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2881,Z7714,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z365 71),Z4711,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2223,Z6954,Z2223,Z2223⟩,Z3256⟩,⟨⟨(R u76 Z594 76),Z5037,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1569,(R Z5682 u100 100),Z1569,Z1569⟩,⟨Z2451,Z7223,Z2451,Z2451⟩,Z3570⟩,⟨⟨(R u76 Z797 76),Z5303,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1827,Z6507,Z1827,Z1827⟩,⟨Z2652,Z7461,Z2652,Z2652⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z875 20),(R (R Z5347 u32 32) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1911,Z6753,Z1911,Z1911⟩,⟨(R (R Z2769 u118 118) u125 125),Z7535,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4430 u32 32) u96 96),Z292,Z292⟩,⟨Z1108,Z5468,Z1108,Z1108⟩,⟨(R Z2079 u100 100),Z6890,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2947 57),Z7829,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R Z4953 u32 32) u96 96),Z436,Z436⟩,⟨(R u28 Z1342 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u124 Z2274 124),Z7010,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3376⟩,⟨⟨Z652,(R (R Z5237 u32 32) u96 96),Z652,Z652⟩,⟨(R u65 Z1689 65),Z5747,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7294,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z926 20),Z5367,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1951,Z6789,Z1951,Z1951⟩,⟨Z2830,Z7587,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4451 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5512 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6916,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z486,(R (R Z4986 u32 32) u96 96),Z486,Z486⟩,⟨(R Z1391 u92 92),(R (R Z5642 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2336,Z7063,Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u7 Z707 7),(R Z5254 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,Z5787,Z1732,Z1732⟩,⟨(R u121 Z2551 121),Z7335,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,⟨(R u28 (R u20 Z981 20) 28),Z5389,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z7624,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),Z4575,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5562,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2193,Z6934,Z2193,Z2193⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z545,Z5013,Z545,Z545⟩,⟨Z1487,(R Z5664 u100 100),Z1487,Z1487⟩,⟨Z2429,Z7158,Z2429,Z2429⟩,Z3503⟩,⟨⟨(R u71 Z746 71),Z5281,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z5842,Z1790,Z1790⟩,⟨(R Z2637 u52 52),Z7389,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1072,Z1072⟩,⟨Z2041,Z6852,Z2041,Z2041⟩,⟨(R (R Z2899 u52 52) u64 64),Z7729,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4921,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z6968,Z2230,Z2230⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5046,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1591,(R Z5687 u100 100),Z1591,Z1591⟩,⟨Z2459,Z7239,Z2459,Z2459⟩,Z3589⟩,⟨⟨Z811,(R (R Z5314 u32 32) u96 96),Z811,Z811⟩,⟨Z1836,Z6633,Z1836,Z1836⟩,⟨Z2665,Z7492,Z2665,Z2665⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z5352 u100 100),Z897,Z897⟩,⟨Z1921,Z6761,Z1921,Z1921⟩,⟨(R u62 Z2777 62),Z7547,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z296,(R (R Z4438 u32 32) u96 96),Z296,Z296⟩,⟨(R u94 Z1119 94),Z5480,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,(R u121 Z2957 121)⟩,⟨⟨Z460,Z4959,Z460,Z460⟩,⟨Z1358,(R (R Z5627 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u76 Z2281 76),Z7019,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3386⟩,⟨⟨Z663,(R (R Z5241 u32 32) u96 96),Z663,Z663⟩,⟨(R u65 Z1698 65),Z5756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z7300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z5375,Z961,Z961⟩,⟨(R (R Z1971 u110 110) u118 118),Z6798,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2843,Z7601,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4459 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u46 46),Z6920,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R Z514 u12 12),(R Z4991 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,(R (R Z5647 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z7073,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3452⟩,⟨⟨(R u7 Z716 7),Z5259,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z5806,Z1746,Z1746⟩,⟨(R Z2582 u52 52),Z7339,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4262 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z993 20) u52 52),Z5396,(R (R u20 Z993 20) u52 52),(R (R u20 Z993 20) u52 52)⟩,⟨(R u71 Z2007 71),Z6818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,Z7639,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z341 7),Z4619,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5583,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2210,Z6939,Z2210,Z2210⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u76 Z577 76),Z5021,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5672 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2439,Z7202,Z2439,Z2439⟩,Z3519⟩,⟨⟨Z758,Z5292,Z758,Z758⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2643 116),Z7414,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4375 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5435 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2048,Z6864,Z2048,Z2048⟩,⟨(R u116 Z2910 116),Z7772,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4929,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6976,Z2237,Z2237⟩,Z3319⟩,⟨⟨Z621,(R (R Z5195 u32 32) u96 96),Z621,Z621⟩,⟨Z1597,(R Z5693 u100 100),Z1597,Z1597⟩,⟨(R (R Z2475 u46 46) u64 64),Z7261,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R u1 Z823 1),Z5322,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u52 52),Z6685,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7497,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26089 ok26089)
