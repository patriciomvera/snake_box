import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s41623 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 87971467575436) (lf 774702703623634968) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155389082) (lf 1053954470105055308) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 8781587032269226901566) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 756688309476966532) (lf 3178845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436579) (lf 837755300651417628) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 6493929528659879837704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 107598678076771388835266596)) (node (node (lf 9731940489) (lf 83569326358539) (lf 9731940489) (lf 9731940489)) (node (lf 1044931881915957384) (lf 7896017206044386557996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 8559964867118130970636) (lf 114912724082885) (lf 114912724082885)) (lf 1925227)) (node (node (lf 7895918115861830975622) (lf 116557292929096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 6241820755) (lf 8560226083593100328986) (lf 6241820755) (lf 6241820755)) (lf 135255098540210))) (node (node (node (lf 1138823) (lf 3309873) (lf 1138823) (lf 1138823)) (node (lf 12819112095) (lf 981868287690866712) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 1053958868151566420) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 8781587038866296668234) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412526040113757855876) (lf 8634058096983858167836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729796874311) (lf 7231871349203642138632) (lf 57729796874311) (lf 57729796874311)) (lf 13208364209916567371846)) (node (node (lf 10403094675) (lf 85769960259595) (lf 10403094675) (lf 10403094675)) (node (lf 6862972516324592599178) (lf 8412634126500250615852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8560181039900245147660) (lf 6375989323) (lf 6375989323)) (lf 130857655943338)) (node (node (lf 270361) (lf 1026932874555457612) (lf 270361) (lf 270361)) (node (lf 12148170915) (lf 8412670162993851039802) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 7010510435711887654948) (lf 122609976631495) (lf 122609976631495)) (lf 25636356158))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 981868288093667352) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235326147) (lf 1026940568519573594) (lf 15235326147) (lf 15235326147)) (lf 122609909481630)) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 8412526037910170271784) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7305793433487435923464) (lf 1663051) (lf 1663051)) (lf 135805726941351)) (node (node (lf 46732801187861) (lf 981879286095626284) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238057828838834188) (lf 1035922480349102124) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 6125012669280108625942) (lf 1712209) (lf 1712209)) (lf 7449960495)) (node (node (lf 50031738724379) (lf 119856096346202) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148048020) (lf 116554675683400) (lf 12148048020) (lf 12148048020)) (node (lf 6510272585) (lf 8560081975002093977638) (lf 6510272585) (lf 6510272585)) (lf 3326217))) (node (node (node (lf 581639) (lf 3391821) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 6641602571436743295004) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 765696606900404250) (lf 125907840311491) (lf 125907840311491)) (lf 7181459491)) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (node (lf 57727649128457) (lf 954855486422417448) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768067) (lf 6051198665889813790732) (lf 129207314768067) (lf 129207314768067)) (lf 7047274537)) (node (node (lf 117110136348821) (lf 98962489376779) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 8043699249423435006004) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8560172038198548529174) (lf 6107603027) (lf 6107603027)) (lf 7047094321)) (node (node (lf 8043618171440365453450) (lf 1053968765970890854) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405189057927249944) (lf 1053967664244621384) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 12691900401952093700120) (lf 8560172049193664806954) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3326231)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 2214846491) (lf 810731500642664472) (lf 2214846491) (lf 2214846491)) (node (lf 4094124077) (lf 8634112166567665778764) (lf 4094124077) (lf 4094124077)) (node (lf 122060489179290) (lf 7674755369545411149892) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 221195) (lf 3342687) (lf 221195) (lf 221195)) (node (lf 99517145063557) (lf 85768350007324) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044291) (lf 8559964864919107715080) (lf 127008023044291) (lf 127008023044291)) (lf 128108474179749)) (node (node (lf 10805715081) (lf 1053925885017407512) (lf 10805715081) (lf 10805715081)) (node (lf 90067113590792198824411146) (lf 7822257251347178405932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968260804) (lf 7010483400919983849484) (lf 114362968260804) (lf 114362968260804)) (lf 61030076604459)) (node (node (lf 1677910037) (lf 9060483144) (lf 1677910037) (lf 1677910037)) (node (lf 11879702701) (lf 1035926877187604532) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 8560027928508030550048) (lf 117112149942421) (lf 117112149942421)) (lf 958517))) (node (node (node (lf 1204363) (lf 3473717) (lf 1204363) (lf 1204363)) (node (lf 14966579355) (lf 1053925882802536472) (lf 14966579355) (lf 14966579355)) (node (lf 1564833) (lf 8634112170965712289876) (lf 1564833) (lf 1564833)) (node (lf 6510338139) (lf 8781695128555888640080) (lf 6510338139) (lf 6510338139))) (node (node (lf 112711552868493) (lf 3441003) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218610196643) (lf 1035913684256079900) (lf 96218610196643) (lf 96218610196643)) (node (lf 57729259986953) (lf 8560036922513145774088) (lf 57729259986953) (lf 57729259986953)) (lf 128108608643271)) (node (node (lf 12013723795) (lf 918826692289069096) (lf 12013723795) (lf 12013723795)) (node (lf 8633913991695749628042) (lf 954857685445673004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 8781695091172493295628) (lf 7449862223) (lf 7449862223)) (lf 7315742821)) (node (node (lf 88520954929289) (lf 963886877550231636) (lf 88520954929289) (lf 88520954929289)) (node (lf 837768498751226002) (lf 1026922976333529146) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976533143) (lf 8560081973902582349860) (lf 122609976533143) (lf 122609976533143)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 725166411895472272) (lf 1053925882802733080) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161633475) (lf 1053962167626055770) (lf 14161633475) (lf 14161633475)) (lf 6510338081)) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 57727649128487) (lf 918826688061177896) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 7674737322161552801800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9076870068535266394278)) (node (node (lf 117108257235091) (lf 1053936880133685292) (lf 117108257235091) (lf 117108257235091)) (node (lf 95119232770189) (lf 837768493180338228) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 8560009908611962896406) (lf 6510223437) (lf 6510223437)) (lf 7449960551)) (node (node (lf 85232590957989897410068490) (lf 119856096542810) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 319511) (lf 116556286296136) (lf 319511) (lf 319511)) (node (lf 5839069209) (lf 7674728331454972461094) (lf 5839069209) (lf 5839069209)) (lf 3326221))) (node (node (node (lf 1630343) (lf 3244369) (lf 1630343) (lf 1630343)) (node (lf 55528894275619) (lf 774704905868115996) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 1044949470611832912) (lf 125907840311429) (lf 125907840311429)) (lf 15369789603)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 8486484150990983086120) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058123378647646346) (lf 7010429357724455305228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66527500738633)) (node (node (lf 7822230218758660702340) (lf 98964099989511) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 8560226081394077073430) (lf 6107586579) (lf 6107586579)) (lf 1657384043480219696)) (node (node (lf 18143888236557) (lf 128650914381831) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 128650914381896) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189259) (lf 8560226092389193351210) (lf 52233044189259) (lf 52233044189259)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 2080595991) (lf 8633886957998994522136) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 8412679184486756958292) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 8781695121958818873412) (lf 6241869909) (lf 6241869909))) (node (node (lf 1269899) (lf 3375461) (lf 1269899) (lf 1269899)) (node (lf 125906229502117) (lf 7822338307344378200092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 8191075019440519381000) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 125909249589412)) (node (node (lf 14027071633) (lf 83572212826136) (lf 14027071633) (lf 14027071633)) (node (lf 102816082665643) (lf 918828887084433452) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713499443340) (lf 8560036924712169029644) (lf 112713499443340) (lf 112713499443340)) (lf 13355938164705535279146)) (node (node (lf 1677910025) (lf 126450682888203) (lf 1677910025) (lf 1677910025)) (node (lf 11879686289) (lf 1026919679140855860) (lf 11879686289) (lf 11879686289)) (node (lf 117112082825364) (lf 7674728328156437577760) (lf 117112082825364) (lf 117112082825364)) (lf 958557))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104918) (lf 918817894920978456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 8412697199984778100822) (lf 4765294659) (lf 4765294659)) (lf 6376087639)) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 783718705347707014) (lf 7527046293573482151976) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 7231916385199915925512) (lf 7047028805) (lf 7047028805)) (lf 131407277777063)) (node (node (lf 7748434236364146507923) (lf 1053934681110429736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131661) (lf 963864886311043116) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 8560027921910960783380) (lf 16040730831) (lf 16040730831)) (lf 893005)) (node (node (lf 87971199107220) (lf 116557561462868) (lf 87971199107220) (lf 87971199107220)) (node (lf 4094074901) (lf 1053944575440011322) (lf 4094074901) (lf 4094074901)) (node (lf 999917328870719638) (lf 7674755351953225105444) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 2886000675) (lf 1053925883742339096) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 126451891093600) (lf 55530236715075) (lf 55530236715075)) (lf 12986944728738600452128)) (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 3288670245) (lf 1035920280117641256) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 8560199052099731406856) (lf 120410416455883) (lf 120410416455883)) (lf 9076870067985174806694)) (node (node (lf 86321931657349) (lf 94567329103916) (lf 86321931657349) (lf 86321931657349)) (node (lf 96768634470540) (lf 963869282075738164) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027440332) (lf 6494001593950499291158) (lf 14027440332) (lf 14027440332)) (lf 131407344877742)) (node (node (lf 120407060603027) (lf 128652189450336) (lf 120407060603027) (lf 120407060603027)) (node (lf 434201) (lf 117655797940296) (lf 434201) (lf 434201)) (node (lf 6510256153) (lf 8191291208715307974694) (lf 6510256153) (lf 6510256153)) (lf 3260687))) (node (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 7822230220953321111580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 7453115184498247565320) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15772442819)) (node (node (lf 2214731789) (lf 756688309610414104) (lf 2214731789) (lf 2214731789)) (node (lf 97318121808009) (lf 92367030583336) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 7674512144379207122956) (lf 44535388921869) (lf 44535388921869)) (lf 7047028777)) (node (node (lf 2080579607) (lf 102263910105146) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 8634031088580233429044) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 8560036932408750424090) (lf 14295916691) (lf 14295916691)) (lf 679987)) (node (node (lf 85837127663781805736280084) (lf 702645111196188696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584825526706189451290) (lf 8634031101774372962380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 7674737344151785357360) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 1138821) (lf 1138821)) (node (lf 6375596055) (lf 837753101628162072) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 8634058127770183745620) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 8560289158177139441734) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143965709) (lf 3506533) (lf 42333143965709) (lf 42333143965709)) (node (lf 8412526040113757855906) (lf 954848890963263516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528773) (lf 8781388844198808289288) (lf 4899528773) (lf 4899528773)) (lf 61029942616103)) (node (node (lf 1543675923) (lf 954848892238331932) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 1035922479140896812) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 8781442889593360089100) (lf 5436465223) (lf 5436465223)) (lf 131407411765419)) (node (node (lf 1677893641) (lf 9060679752) (lf 1677893641) (lf 1677893641)) (node (lf 434227) (lf 102261024423994) (lf 434227) (lf 434227)) (node (lf 6376054807) (lf 8560226086891635212320) (lf 6376054807) (lf 6376054807)) (lf 1711431637323710524))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884619280) (lf 8634031073187070640152) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6644359235) (lf 117655798022230) (lf 6644359235) (lf 6644359235)) (lf 122610177982670)) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1035923583015338118) (lf 774711502937882664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416009) (lf 8781442887394336833544) (lf 5436416009) (lf 5436416009)) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 810742500255236140) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538393350181) (lf 1053936877919010860) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972615) (lf 7674755343157132083220) (lf 14966972615) (lf 14966972615)) (lf 7315497005)) (node (node (lf 1269787) (lf 116556286296075) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 1053954470104891464) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 8781695104366632828964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 7527028272577902870556) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715013) (lf 1053968764695822438) (lf 55530236715013) (lf 55530236715013)) (lf 6778806339)) (node (node (lf 1302667) (lf 3506557) (lf 1302667) (lf 1302667)) (node (lf 7046766629) (lf 918826689403387944) (lf 7046766629) (lf 7046766629)) (node (lf 129207314784459) (lf 8781695088973470040072) (lf 129207314784459) (lf 129207314784459)) (lf 57731273498697)) (node (node (lf 117108257235077) (lf 963869285364187188) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288719403) (lf 1035926877187407924) (lf 3288719403) (lf 3288719403)) (node (lf 14027440272) (lf 8560081966206000955414) (lf 14027440272) (lf 14027440272)) (lf 1076488969238724782)) (node (node (lf 120409073868947) (lf 9329115232) (lf 120409073868947) (lf 120409073868947)) (node (lf 991257) (lf 126450683084872) (lf 991257) (lf 991257)) (node (lf 8120967241) (lf 8781695105466144456742) (lf 8120967241) (lf 8120967241)) (lf 3227925))) (node (node (node (lf 92919001391241) (lf 3440987) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517145063587) (lf 810733702887145500) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151028807) (lf 5903624711100845686792) (lf 56630151028807) (lf 56630151028807)) (lf 55531981545509)) (node (node (lf 5435957257) (lf 83572212432920) (lf 5435957257) (lf 5435957257)) (node (lf 792726454291169416) (lf 1053934679835361320) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114947140) (lf 5682272791614206427148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108541542568)) (node (node (lf 87421443301523) (lf 102262634921995) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 8412679166894570913844) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8191210137324945391642) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 88521223397525) (lf 756688305114120216) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 981896875395989580) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287955624935450) (lf 7674728344649111994430) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277089))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 86321998758028) (lf 7527046284777389129752) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816283967642) (lf 112158239883340) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 8781650082664010203198) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 756688309946753158) (lf 3244383) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 99517413531813) (lf 918820090991411228) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848774) (lf 7010438362724686807048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 107598678076773038304034852)) (node (node (lf 10805715085) (lf 83572212629528) (lf 10805715085) (lf 10805715085)) (node (lf 1044931881915941000) (lf 810742497369554988) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 6272586616372495335436) (lf 114912724082829) (lf 114912724082829)) (lf 59930565173291)) (node (node (lf 963857191877664902) (lf 116557561364552) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3288703017) (lf 8634058110177997701172) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 8781587012478017601562) (lf 46734814781461) (lf 46734814781461)) (lf 991349))) (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 14966595743) (lf 83569326751768) (lf 14966595743) (lf 14966595743)) (node (lf 105015844126878) (lf 116556286394452) (lf 105015844126878) (lf 105015844126878)) (node (lf 105180088500219139439820828) (lf 8781650089261079969866) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 95117487743109) (lf 3457383) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368103) (lf 981870488727535644) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 7305658325498614562824) (lf 44535120453641) (lf 44535120453641)) (lf 13208364209916567371814)) (node (node (lf 12013707411) (lf 85771236081692) (lf 12013707411) (lf 12013707411)) (node (lf 8633859947400709554314) (lf 8633995055385167888428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 7674755338759085572108) (lf 7449731147) (lf 7449731147)) (lf 129207784521898)) (node (node (lf 204809) (lf 1053954472319729740) (lf 204809) (lf 204809)) (node (lf 12148170899) (lf 954865383637680186) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 8560036937906308562980) (lf 122609976631447) (lf 122609976631447)) (lf 210014103650366))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 10805813401) (lf 981868289704280088) (lf 10805813401) (lf 10805813401)) (node (lf 13624729795) (lf 119854821277786) (lf 13624729795) (lf 13624729795)) (lf 1004422578034032798)) (node (node (lf 385035) (lf 3424627) (lf 385035) (lf 385035)) (node (lf 57727112241189) (lf 810740299956912168) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 7453367386077380771848) (lf 50033081294923) (lf 50033081294923)) (lf 131407143297191)) (node (node (lf 83417800140907063963435012) (lf 94567060471852) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 90673421238059478307602444) (lf 1053936878858616876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465225) (lf 6493947550754970746902) (lf 5436465225) (lf 5436465225)) (lf 909415)) (node (node (lf 50031738740763) (lf 1026940571136852058) (lf 50031738740763) (lf 50031738740763)) (node (lf 516147) (lf 1026937269984591944) (lf 516147) (lf 516147)) (node (lf 8120967255) (lf 7674701309857208188966) (lf 8120967255) (lf 8120967255)) (lf 3195149))) (node (node (node (lf 1122439) (lf 3457357) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 774704902646890524) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 936839989810561062) (lf 125908377182403) (lf 125908377182403)) (lf 15504023779)) (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (node (lf 7046766601) (lf 8412670153098246389800) (lf 7046766601) (lf 7046766601)) (node (lf 8043708269824413548682) (lf 6124985642184786214924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121032805)) (node (node (lf 117110136283269) (lf 98965375418420) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243499) (lf 918833286473154612) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 8560181045397803286550) (lf 5704933443) (lf 5704933443)) (lf 1657385143260479568)) (node (node (lf 8043618172539877081226) (lf 126451891093511) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 125352379449416) (lf 1531963) (lf 1531963)) (node (lf 12691900407449786056728) (lf 7674737340853250474026) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3162395)))) (node (node (node (node (lf 286731) (lf 3326247) (lf 286731) (lf 286731)) (node (lf 2214846487) (lf 7896017195049270280216) (lf 2214846487) (lf 2214846487)) (node (lf 4094124061) (lf 1035940072535146572) (lf 4094124061) (lf 4094124061)) (node (lf 120410617757850) (lf 8560199085085080240196) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 352267) (lf 3408225) (lf 352267) (lf 352267)) (node (lf 125906229469349) (lf 1035913683047874588) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 7010456377123196321800) (lf 127008023109831) (lf 127008023109831)) (lf 127558718603460)) (node (node (lf 11879456905) (lf 83570936971271) (lf 11879456905) (lf 11879456905)) (node (lf 90068884478223274941366282) (lf 837764095133827116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 7305631306099873546252) (lf 936861435992506508) (lf 936861435992506508)) (lf 58830516477995)) (node (node (lf 18143619768329) (lf 6443040779) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 1053941275965521972) (lf 11879702697) (lf 11879702697)) (node (lf 14295908548) (lf 8560036935707285307424) (lf 14295908548) (lf 14295908548)) (lf 16577781975))) (node (node (node (lf 1335435) (lf 3522869) (lf 1335435) (lf 1335435)) (node (lf 12819095703) (lf 83570937364504) (lf 12819095703) (lf 12819095703)) (node (lf 1450145) (lf 1035944470581657684) (lf 1450145) (lf 1450145)) (lf 6510338135)) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 127004935774371) (lf 1053928082765594652) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416069) (lf 8781397851398063046664) (lf 5436416069) (lf 5436416069)) (lf 128108608643239)) (node (node (lf 14161207443) (lf 92368037216296) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 5903633724897170210836) (lf 14027448523) (lf 14027448523)) (lf 7315742797)) (node (node (lf 88520954912905) (lf 963886877818667092) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 102262635233338) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 8781442902787499622436) (lf 135804653068439) (lf 135804653068439)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 83570937561112) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1053967664244621408) (lf 15235375299) (lf 15235375299)) (lf 53332689952801)) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 2751782921) (lf 954855485617012776) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385855918090) (lf 8560181037701221892104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8781695141208057757862)) (node (node (lf 99516339626131) (lf 94566053412871) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390243469) (lf 837768494790950964) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 6125057705276382412822) (lf 6510223433) (lf 6510223433)) (lf 131407411994831)) (node (node (lf 102815008792731) (lf 125353386082400) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228177943) (lf 117654187327560) (lf 4228177943) (lf 4228177943)) (node (lf 8120885273) (lf 7674737338654227218470) (lf 8120885273) (lf 8120885273)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 6862999529118679597084) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 1071971068376105040) (lf 125908377182341) (lf 125908377182341)) (lf 15772475619)) (node (node (lf 7600842271574581133446) (lf 9060286475) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318121824393) (lf 8634058103580927934504) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478159274122) (lf 7231790286609372577804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 57731139051561)) (node (node (lf 7822230220957683957892) (lf 98965107179572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 8043735278220454035508) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8781587010278994346006) (lf 14430150867) (lf 14430150867)) (lf 958563)) (node (node (lf 15944730714125) (lf 128650914381835) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834534455804051498) (lf 7896161338824648720460) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52233044189211) (lf 8781650071668893925418) (lf 52233044189211) (lf 52233044189211)) (lf 3326235)))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 4228112411) (lf 810731503863889944) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 963886876543598676) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 8560199086184591867974) (lf 6241869901) (lf 6241869901))) (node (node (lf 1400971) (lf 3391845) (lf 1400971) (lf 1400971)) (node (lf 125905692565637) (lf 918820092333621276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575865442438) (lf 8560009900915381501960) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 127558718357668)) (node (node (lf 14027202705) (lf 774704907143184412) (lf 14027202705) (lf 14027202705)) (node (lf 129204361732267) (lf 954857684640268332) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968211596) (lf 8560054939110678544396) (lf 114362968211596) (lf 114362968211596)) (lf 13355929156955920744490)) (node (node (lf 204823) (lf 126453166161992) (lf 204823) (lf 204823)) (node (lf 11879653521) (lf 1035926878395613236) (lf 11879653521) (lf 11879653521)) (node (lf 14295793812) (lf 8560172043696106668064) (lf 14295793812) (lf 14295793812)) (lf 893021))) (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (node (lf 1318945) (lf 8043735262827291246616) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 981902374564741206) (lf 5033730115) (lf 5033730115)) (lf 105784551419033653416149022)) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486285992611741450374) (lf 774711501327269928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899512329) (lf 7305703361494888349704) (lf 4899512329) (lf 4899512329)) (lf 135805324288199)) (node (node (lf 1220629) (lf 92367030124551) (lf 1220629) (lf 1220629)) (node (lf 33538124898341) (lf 981879283209945132) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198023) (lf 8560036929110215540756) (lf 13893198023) (lf 13893198023)) (lf 892973)) (node (node (lf 84122707067016) (lf 1026937272601968724) (lf 84122707067016) (lf 84122707067016)) (node (lf 3557072917) (lf 954875276826345544) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568553951382) (lf 8560226089090658467876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 6346436651858344083484) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 128650914381920) (lf 46734412161093) (lf 46734412161093)) (lf 1859683)) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 1053934678895558696) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 8560226073697495678984) (lf 129206509478091) (lf 129206509478091)) (lf 1908841)) (node (node (lf 99516339658901) (lf 98965106786356) (lf 99516339658901) (lf 99516339658901)) (node (lf 95119165653132) (lf 981883680853655604) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912791199888) (lf 7674593214670058078230) (lf 114912791199888) (lf 114912791199888)) (lf 1076488969238724782)) (node (node (lf 120409073885339) (lf 8053850119) (lf 120409073885339) (lf 120409073885339)) (node (lf 991285) (lf 119853210615880) (lf 991285) (lf 991285)) (node (lf 8120868937) (lf 8560226090190170095654) (lf 8120868937) (lf 8120868937)) (lf 3293455))) (node (node (node (lf 79791760605869319544422404) (lf 3277145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 55528894275589) (lf 8043591149838238384156) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276495052932) (lf 7674476113383164837896) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15772442787)) (node (node (lf 3288473613) (lf 774702708119928856) (lf 3288473613) (lf 3288473613)) (node (lf 128104984289445) (lf 8486529186987256873000) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 8191020978444014092300) (lf 42336231399437) (lf 42336231399437)) (lf 128108608659625)) (node (node (lf 5838675991) (lf 981886982677020730) (lf 5838675991) (lf 5838675991)) (node (lf 16040468655) (lf 954862085102796852) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 7010528444612839030810) (lf 14698602707) (lf 14698602707)) (lf 1666395640378834994)) (node (node (lf 85837127663781805736280076) (lf 702645112806801432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584834533905444192282) (lf 954875279242330188) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 50033349713947) (lf 8560181059691454447664) (lf 50033349713947) (lf 50033349713947)) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 6375858207) (lf 918817891968155672) (lf 6375858207) (lf 6375858207)) (node (lf 516143) (lf 981901275053113428) (lf 516143) (lf 516143)) (node (lf 6510321693) (lf 8781695123058330501190) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217707533) (lf 3539301) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412490009117514285188) (lf 963856088607408156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 6272640657369000624136) (lf 57729259987013) (lf 57729259987013)) (lf 57731273252903)) (node (node (lf 1812111379) (lf 85770967449628) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 94566053642284) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 7674701295563557027852) (lf 6376005711) (lf 6376005711)) (lf 129207851638955)) (node (node (lf 204821) (lf 8053653515) (lf 204821) (lf 204821)) (node (lf 3959857203) (lf 102262635036730) (lf 3959857203) (lf 3959857203)) (node (lf 5839052823) (lf 8781587015776552484896) (lf 5839052823) (lf 5839052823)) (lf 7449862207))) (node (node (node (lf 1409359877) (lf 3473723) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 954846691940007960) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277955) (lf 1026938370838528086) (lf 13356277955) (lf 13356277955)) (lf 1004422578034032798)) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1384489) (lf 810740296735686696) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 7305766411889671651336) (lf 57729796874249) (lf 57729796874249)) (lf 131407143526567)) (node (node (lf 46731190542357) (lf 94567328710700) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055082509) (lf 94566053838892) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 8560226080294565445652) (lf 16040714439) (lf 16040714439)) (lf 1957999)) (node (node (lf 32437673631771) (lf 116557561659476) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148162724) (lf 112158239719496) (lf 12148162724) (lf 12148162724)) (node (lf 6510272597) (lf 8560054953404329705510) (lf 6510272597) (lf 6510272597)) (lf 3227913))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 756690505747988508) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 666609718516678668) (lf 55531042086981) (lf 55531042086981)) (lf 6778806307)) (node (node (lf 1433739) (lf 3539325) (lf 1433739) (lf 1433739)) (node (lf 57727112224777) (lf 8412634124301227360296) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439491) (lf 5534689831825006821388) (lf 120410416439491) (lf 120410416439491)) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 981883684142137396) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 1053941275965325364) (lf 3288719399) (lf 3288719399)) (node (lf 14027423888) (lf 8560145016600784257046) (lf 14027423888) (lf 14027423888)) (lf 7449944145)) (node (node (lf 6862900449933387776138) (lf 1053967666459263076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3557105689) (lf 128649974775880) (lf 3557105689) (lf 3557105689)) (node (lf 6510157849) (lf 8560081977201117233194) (lf 6510157849) (lf 6510157849)) (lf 3162391))) (node (node (node (lf 6198790635083801870468) (lf 3473755) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905424130211) (lf 837755297430192156) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 8559955857719852957704) (lf 56630687899719) (lf 56630687899719)) (lf 57731139018789)) (node (node (lf 3288604689) (lf 954846693215076376) (lf 3288604689) (lf 3288604689)) (node (lf 1044931881915957412) (lf 6862999537914772619308) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 7231799293808627335180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 128108541542568)) (node (node (lf 118207768879251) (lf 102263910498362) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 8634040095779488186420) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8781505947684724785178) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 88521223397517) (lf 756688306724732952) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 8634058123372137234508) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765561280206010400794) (lf 7674737351848366751806) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293473))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 87971467526284) (lf 774702705234247704) (lf 87971467526284) (lf 87971467526284)) (node (lf 855786745484361882) (lf 8486529206778466173004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 7674737355146901635140) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1138699) (lf 3277151) (lf 1138699) (lf 1138699)) (node (lf 95119098552453) (lf 954848888547246108) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108474425541)) (node (node (lf 11879456909) (lf 1026904287253135384) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 810742498980167724) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7010456379322219577356) (lf 112713566560397) (lf 112713566560397)) (lf 59930564976683)) (node (node (lf 963857191810515078) (lf 117656804573256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11215841098488869093392) (lf 981883682867068980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 8781650062872800903194) (lf 51132995510293) (lf 51132995510293)) (lf 958565))) (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 10671579287) (lf 1026904284635660312) (lf 10671579287) (lf 10671579287)) (node (lf 12819243169) (lf 8634103163766457532500) (lf 12819243169) (lf 12819243169)) (node (lf 1826911) (lf 8560289163674697580624) (lf 1826911) (lf 1826911))) (node (node (lf 95118293082253) (lf 3359083) (lf 95118293082253) (lf 95118293082253)) (node (lf 6912548903) (lf 85769960816668) (lf 6912548903) (lf 6912548903)) (node (lf 7047028807) (lf 7453232278088559411208) (lf 7047028807) (lf 7047028807)) (lf 13208364209916567142438)) (node (node (lf 14161191059) (lf 810740301231980584) (lf 14161191059) (lf 14161191059)) (node (lf 8633913991695816810634) (lf 918828890037256236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 8560226075896518934540) (lf 6375989319) (lf 6375989319)) (lf 1071985919098699946)) (node (node (lf 88520954929301) (lf 112158239719435) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 963872582892437562) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 8781397866791225835556) (lf 118211661586583) (lf 118211661586583)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 10805813393) (lf 1026904284635856920) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 1026940569861783642) (lf 14161600707) (lf 14161600707)) (lf 6510338141)) (node (node (lf 385031) (lf 3473779) (lf 385031) (lf 385031)) (node (lf 3288670247) (lf 8633913988392851816488) (lf 3288670247) (lf 3288670247)) (node (lf 58829979623499) (lf 7674728314962298044424) (lf 58829979623499) (lf 58829979623499)) (lf 135805189808295)) (node (node (lf 86321931657363) (lf 94567328907308) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390292645) (lf 837768491569725492) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 7674566193072293806102) (lf 53331750395977) (lf 53331750395977)) (lf 909391)) (node (node (lf 85231410240267290920763402) (lf 119855828107354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516135) (lf 1035944469373550664) (lf 516135) (lf 516135)) (node (lf 6510272537) (lf 8560145025396877279270) (lf 6510272537) (lf 6510272537)) (lf 3244301))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 8338730055520019054755) (lf 774704904257503260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1071953476190060592) (lf 125908377247941) (lf 125908377247941)) (lf 15772459235)) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 954855488033030184) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 6272559594774731063308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7047258185)) (node (node (lf 6641530511650192507012) (lf 1026919680415924276) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 8412634130898297126964) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 7674755344256643710998) (lf 6107619411) (lf 6107619411)) (lf 1657385143260479536)) (node (node (lf 1286173) (lf 126451891093515) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 1053968763756265544) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 8560181056392919564330) (lf 1794139) (lf 1794139)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 4228128799) (lf 810731502253277208) (lf 4228128799) (lf 4228128799)) (node (lf 4094074925) (lf 1053954471044661324) (lf 4094074925) (lf 4094074925)) (node (lf 999919527894007962) (lf 8191291225207982391364) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 614411) (lf 3490145) (lf 614411) (lf 614411)) (node (lf 125905424130181) (lf 1053928081825792028) (lf 125905424130181) (lf 125905424130181)) (node (lf 963883583311200390) (lf 8559982879317617229832) (lf 963883583311200390) (lf 963883583311200390)) (lf 127558718603428)) (node (node (lf 14026940553) (lf 83571944390680) (lf 14026940553) (lf 14026940553)) (node (lf 90068884532267570048622602) (lf 8633913990591875072044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 7674566187574735667212) (lf 936861435992506508) (lf 936861435992506508)) (lf 13355938164705535475786)) (node (node (lf 2214797335) (lf 9328918600) (lf 2214797335) (lf 2214797335)) (node (lf 11879686313) (lf 98964100350004) (lf 11879686313) (lf 11879686313)) (node (lf 14295908500) (lf 8560081971703559094304) (lf 14295908500) (lf 14295908500)) (lf 16577773782))) (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 14966579351) (lf 918817893310365720) (lf 14966579351) (lf 14966579351)) (node (lf 12752126112) (lf 1053958869091172436) (lf 12752126112) (lf 12752126112)) (lf 6510338127)) (node (node (lf 112710479093893) (lf 3506539) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338443943) (lf 6641602578033813061672) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 7674611221371986198536) (lf 57729796874309) (lf 57729796874309)) (lf 135805726957799)) (node (node (lf 12013756563) (lf 1026913083346157608) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131685) (lf 8634031084182186917932) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 7010456383720266088468) (lf 14027448519) (lf 14027448519)) (lf 7315742765)) (node (node (lf 720660063086346376) (lf 981901276328181844) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187605) (lf 1026922977675739194) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 7674701308757696561188) (lf 135804116066455) (lf 135804116066455)) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 1026904285978066968) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 125352379449440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6510321745)) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046766631) (lf 92365419773992) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385788735498) (lf 8781541966586139164680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9076843046387410583718)) (node (node (lf 117108525670547) (lf 94567060668460) (lf 117108525670547) (lf 117108525670547)) (node (lf 792728653582860428) (lf 918833285130944564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436416017) (lf 7010501420816051503126) (lf 5436416017) (lf 5436416017)) (lf 131407411994799)) (node (node (lf 120407194837147) (lf 126452897726560) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149972701069334) (lf 1026938369496236104) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 6510256201) (lf 8560181054193896308774) (lf 6510256201) (lf 6510256201)) (lf 3211535))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528357437477) (lf 810733699665920028) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839618) (lf 5460866824533992112136) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15504007363)) (node (node (lf 1187857) (lf 702645114081869848) (lf 1187857) (lf 1187857)) (node (lf 128104984289447) (lf 981877085797302312) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 7305577262904345001996) (lf 1679437) (lf 1679437)) (lf 8121032777)) (node (node (lf 7822230220957885309060) (lf 98964099989515) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 954862083492184116) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 8781695096670051434518) (lf 14698586323) (lf 14698586323)) (lf 811091)) (node (node (lf 33537051025421) (lf 128652189565034) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584834534455804051482) (lf 8043735291414593568844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 51133398278219) (lf 8560145030894435418160) (lf 51133398278219) (lf 51133398278219)) (lf 3375389)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 837753098406936600) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 981901273442500692) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 8560226107782356140102) (lf 6241869853) (lf 6241869853))) (node (node (lf 1663115) (lf 3424613) (lf 1663115) (lf 1663115)) (node (lf 125906229436549) (lf 918820093944234012) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 6125057697579801018376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 810733704162213916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102815948431523) (lf 94564443029548) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (lf 131407411962059)) (node (node (lf 2214797333) (lf 128652189450312) (lf 2214797333) (lf 2214797333)) (node (lf 797232803100295312) (lf 1053941276905127988) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 8560181050895361425440) (lf 1761367) (lf 1761367)) (lf 892989))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53328528777233) (lf 954846690329395224) (lf 53328528777233) (lf 53328528777233)) (node (lf 6644342851) (lf 1026938369496318038) (lf 6644342851) (lf 6644342851)) (lf 122610245099727)) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035920284480454790) (lf 8412490009113151242280) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 7674638242969750470664) (lf 57729259970569) (lf 57729259970569)) (lf 135805324288167)) (node (node (lf 29139004465171) (lf 92368037412904) (lf 29139004465171) (lf 29139004465171)) (node (lf 24741897609229) (lf 981879284820557868) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8560081965106489327636) (lf 14966972619) (lf 14966972619)) (lf 7315693645)) (node (node (lf 87971199107208) (lf 1053958870366240852) (lf 87971199107208) (lf 87971199107208)) (node (lf 33538661720085) (lf 112156629106760) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 8781587017975575740452) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 6641584557038233780252) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1035953266674679908) (lf 55530505183301) (lf 55530505183301)) (lf 6913040483)) (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (node (lf 57727649128485) (lf 92367030386728) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 8781587002582412951560) (lf 120410282221763) (lf 120410282221763)) (lf 7047274597)) (node (node (lf 117108525703317) (lf 98965375221812) (lf 117108525703317) (lf 117108525703317)) (node (lf 96768634421388) (lf 98962489540660) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791199888) (lf 8560036930209727168534) (lf 114912791199888) (lf 114912791199888)) (lf 131407344681134)) (node (node (lf 102815008776339) (lf 9060679776) (lf 102815008776339) (lf 102815008776339)) (node (lf 335897) (lf 119854821228616) (lf 335897) (lf 335897)) (node (lf 5704851481) (lf 8781587019075087368230) (lf 5704851481) (lf 5704851481)) (lf 3326223))) (node (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88255274378863047984037892) (lf 810733701276532764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276964839556) (lf 8559919828922833928200) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1876069)) (node (node (lf 2214731785) (lf 810731505138958360) (lf 2214731785) (lf 2214731785)) (node (lf 128104447385737) (lf 1026913082071089192) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 8559955859918876213260) (lf 44535388872717) (lf 44535388872717)) (lf 15638249700)) (node (node (lf 47830836371475) (lf 102263910301754) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 8043744285419708792884) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8560081968405024210970) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 85837127663780156267462668) (lf 6641584554839210524696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911276715) (lf 963882476886474828) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955625001034) (lf 8560226095687728234544) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 10805829787) (lf 954846689523990552) (lf 10805829787) (lf 10805829787)) (node (lf 516127) (lf 1026937269984690260) (lf 516127) (lf 516127)) (node (lf 6241820749) (lf 8191291228506517274698) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3359079) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412526037914533249156) (lf 963856090218020892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 6494001586253917896712) (lf 40136939708425) (lf 40136939708425)) (lf 56631493189671)) (node (node (lf 1812127763) (lf 85771235885084) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 7822338316140471222316) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 8560145011103226118156) (lf 7449747535) (lf 7449747535)) (lf 130857656139978)) (node (node (lf 2214797321) (lf 9329115208) (lf 2214797321) (lf 2214797321)) (node (lf 483379) (lf 918836586618650682) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 8560289137286418513952) (lf 52232641470535) (lf 52232641470535)) (lf 25636487262))) (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 10805829789) (lf 963853889584152600) (lf 10805829789) (lf 10805829789)) (node (lf 13624713411) (lf 1035945570093285462) (lf 13624713411) (lf 13624713411)) (lf 122610177982622)) (node (node (lf 253969) (lf 3506545) (lf 253969) (lf 253969)) (node (lf 26940786663461) (lf 7896017203845363302440) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028745) (lf 7674701293364533772296) (lf 7047028745) (lf 7047028745)) (lf 127008828350631)) (node (node (lf 46732801155093) (lf 954857688331354156) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538124849165) (lf 8634103141776224976940) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 8781695095570539806740) (lf 16040845519) (lf 16040845519)) (lf 7449960551)) (node (node (lf 50029859676187) (lf 117656804655190) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148162708) (lf 963886874261880904) (lf 12148162708) (lf 12148162708)) (node (lf 5839167561) (lf 7010555472807673069606) (lf 5839167561) (lf 5839167561)) (lf 3260681))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 8633832917002489233436) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 792710508083281932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7181492323)) (node (node (lf 1695883) (lf 3359103) (lf 1695883) (lf 1695883)) (node (lf 3288670217) (lf 8633995053186144632872) (lf 3288670217) (lf 3288670217)) (node (lf 129206509461699) (lf 5682263784414951669772) (lf 129206509461699) (lf 129206509461699)) (lf 8121032807)) (node (node (lf 99516339626117) (lf 98962489376775) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228259887) (lf 98964100153396) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 7453367393773962166294) (lf 1728595) (lf 1728595)) (lf 7449944113)) (node (node (lf 8043492070650799079562) (lf 125352379449355) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120606745) (lf 8053850184) (lf 8120606745) (lf 8120606745)) (node (lf 8120967193) (lf 8781505956480817807402) (lf 8120967193) (lf 8120967193)) (lf 3227927))) (node (node (node (lf 684626317392527492) (lf 3490139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 99517413499043) (lf 837755299040804892) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 5903633718300100444168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 107598678076773038304280644)) (node (node (lf 5436088337) (lf 83569326358535) (lf 5436088337) (lf 5436088337)) (node (lf 8560081976655523119240) (lf 810742495758942252) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939107644646129676) (lf 7453160222693544607756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15638249640)) (node (node (lf 118208171548823) (lf 112155286896647) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 963869284357554228) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 7674755346455666966554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859763)) (node (node (lf 86322065875085) (lf 756688308335345688) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454634) (lf 981896877006602316) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287405265141786) (lf 8560181067388035842110) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 774702706844860440) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 1026932873280389196) (lf 4094124085) (lf 4094124085)) (node (lf 122060489244826) (lf 8560181070686570725444) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 125905692598437) (lf 981870486714122268) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151171) (lf 8191029983444245594120) (lf 118211393151171) (lf 118211393151171)) (lf 125909316706469)) (node (node (lf 14026940557) (lf 1053925882802143239) (lf 14026940557) (lf 14026940557)) (node (lf 58827831877675) (lf 837764093523214380) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 8781343810401557757964) (lf 114912724033677) (lf 114912724033677)) (lf 61030076801099)) (node (node (lf 1253401) (lf 119856096297032) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 1026919677798645812) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 8191093047033168429088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958549))) (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 12819095707) (lf 1035911484024619032) (lf 12819095707) (lf 12819095707)) (node (lf 1564849) (lf 1026937271326900308) (lf 1564849) (lf 1564849)) (node (lf 53332690034775) (lf 8781650092559614853200) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811084653856798556166) (lf 1026906485001322524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 7674593206973476683784) (lf 4899528713) (lf 4899528713)) (lf 131407277777123)) (node (node (lf 10403111059) (lf 92368305455144) (lf 10403111059) (lf 10403111059)) (node (lf 8633913990596238000266) (lf 8043735273822407524396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8781587004781436207116) (lf 7449731143) (lf 7449731143)) (lf 893035)) (node (node (lf 84122774184073) (lf 112159515148364) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 981886981401952314) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 8560054952304818077732) (lf 135804653068487) (lf 135804653068487)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 1035911484024815640) (lf 10805780625) (lf 10805780625)) (node (lf 15235342531) (lf 1035947769116541018) (lf 15235342531) (lf 15235342531)) (lf 6510338129)) (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (node (lf 26940786663433) (lf 837761897721184296) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 8560172030501967134728) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9076870068535266394310)) (node (node (lf 99516071190675) (lf 1026915282369413164) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390292621) (lf 7822257255745224917044) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 8191075027137100775446) (lf 5436448841) (lf 5436448841)) (lf 909359)) (node (node (lf 85232590831888008332066826) (lf 119854821228555) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516119) (lf 1053958868151468104) (lf 516119) (lf 516119)) (node (lf 8120885321) (lf 7305793449980110340134) (lf 8120885321) (lf 8120885321)) (lf 3260685))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 1351717) (lf 8633850931400998748188) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 936853183950094398) (lf 117111747289221) (lf 117111747289221)) (lf 15369789635)) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 963862687287787560) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226456714) (lf 6493920523659648335884) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7047258153)) (node (node (lf 7822122132367603810436) (lf 1053941278180196404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 918833288083767348) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 8191291199919214952470) (lf 5839151171) (lf 5839151171)) (lf 1657385143260282928)) (node (node (lf 18143888236565) (lf 126453166309478) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 126451891093576) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189267) (lf 8191291210914331230250) (lf 52233044189267) (lf 52233044189267)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 6375612447) (lf 8412526029114077249560) (lf 6375612447) (lf 6375612447)) (node (lf 4094074909) (lf 963886874932985940) (lf 4094074909) (lf 4094074909)) (node (lf 6510321755) (lf 8560226106682844512324) (lf 6510321755) (lf 6510321755))) (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 99517413499013) (lf 85769960620060) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 7674566185375712411656) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1044961022799544484)) (node (node (lf 11879587985) (lf 83570936971275) (lf 11879587985) (lf 11879587985)) (node (lf 90068884532267569981440010) (lf 837764096744439852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 8560027917512914272268) (lf 114362968260748) (lf 114362968260748)) (lf 13355938164705535475754)) (node (node (lf 1677910025) (lf 125353654517832) (lf 1677910025) (lf 1677910025)) (node (lf 97318390276241) (lf 8634103146174271488052) (lf 97318390276241) (lf 97318390276241)) (node (lf 117112082825364) (lf 8560145022098342395936) (lf 117112082825364) (lf 117112082825364)) (lf 991337))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 14966841503) (lf 8486421091800106762264) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 981902372954128470) (lf 1597507) (lf 1597507)) (lf 6510338079)) (node (node (lf 112711552835717) (lf 3539307) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005338427555) (lf 774711499716657192) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120437257) (lf 8560054936911655288840) (lf 44535120437257) (lf 44535120437257)) (lf 131407277777095)) (node (node (lf 14161240211) (lf 1035920282600914984) (lf 14161240211) (lf 14161240211)) (node (lf 33538393350187) (lf 954857687056285740) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 7010483405318030360596) (lf 14966989007) (lf 14966989007)) (lf 893029)) (node (node (lf 720660063086346376) (lf 116557293027412) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074917) (lf 1035930176930496570) (lf 4094074917) (lf 4094074917)) (node (lf 1108007568553951430) (lf 8560145024297365651492) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 1035911485232824344) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1053968763756265568) (lf 1613893) (lf 1613893)) (lf 6510223393)) (node (node (lf 1187979) (lf 3375485) (lf 1187979) (lf 1187979)) (node (lf 57727112241161) (lf 1026913080728682536) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 7674755336560062316552) (lf 113813212455107) (lf 113813212455107)) (lf 9076870068535266164902)) (node (node (lf 117110136283283) (lf 94566053412875) (lf 117110136283283) (lf 117110136283283)) (node (lf 96768634470564) (lf 954862082686779444) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553310987325458780586000) (lf 8560027923010472411158) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 131407344877774)) (node (node (lf 102814874558611) (lf 126450683084811) (lf 102814874558611) (lf 102814874558611)) (node (lf 434217) (lf 1053959967663112264) (lf 434217) (lf 434217)) (node (lf 8120967253) (lf 8560199068592405823526) (lf 8120967253) (lf 8120967253)) (lf 3244303))) (node (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894308389) (lf 7527082315773431414812) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 7231754255613330292744) (lf 954875284410613892) (lf 954875284410613892)) (lf 15504007331)) (node (node (lf 1140957193) (lf 756688309341978648) (lf 1140957193) (lf 1140957193)) (node (lf 128104447402121) (lf 1053934678895755304) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 7453151215494289850380) (lf 44535388921925) (lf 44535388921925)) (lf 8121032745)) (node (node (lf 1237015) (lf 98965375615028) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 7010483408616565243930) (lf 14295916739) (lf 14295916739)) (lf 811059)) (node (node (lf 18143888187405) (lf 702645109585575960) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834534455803985946) (lf 954875277631717452) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 51133398212635) (lf 7674728336952530599984) (lf 51133398212635) (lf 51133398212635)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1106053) (lf 1106053)) (node (lf 4228112407) (lf 8043618169236979400728) (lf 4228112407) (lf 4228112407)) (node (lf 516155) (lf 8412697198885266473044) (lf 516155) (lf 516155)) (node (lf 6510321749) (lf 8781587036667273412678) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 6641602578041397330052) (lf 954848889352650780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 8560027915313891016712) (lf 44535120453701) (lf 44535120453701)) (lf 61029942616135)) (node (node (lf 1204243) (lf 85771235688476) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 1026915279751938092) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 8560081960708442816524) (lf 5436465227) (lf 5436465227)) (lf 131407411962027)) (node (node (lf 1677893641) (lf 8053653511) (lf 1677893641) (lf 1677893641)) (node (lf 1466419) (lf 954865381221662778) (lf 1466419) (lf 1466419)) (node (lf 6376054855) (lf 7674755349754201849888) (lf 6376054855) (lf 6376054855)) (lf 761917))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 10625473221738958618640) (lf 8412670144302153367576) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5033746499) (lf 1053959967663194198) (lf 5033746499) (lf 5033746499)) (lf 122610245099679)) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1035923583082487942) (lf 8633850937998068514856) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 8560081958509419560968) (lf 7047094345) (lf 7047094345)) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 92368305848360) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538124898317) (lf 1026915279752134700) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 8560145015501272629268) (lf 16040714443) (lf 16040714443)) (lf 7315693613)) (node (node (lf 87971199090824) (lf 116557293224020) (lf 87971199090824) (lf 87971199090824)) (node (lf 93091568025196665124454420) (lf 1035940071326974024) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553853078) (lf 8560289139485441769508) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 756690504137375772) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1053967665184194660) (lf 55531042054213) (lf 55531042054213)) (lf 7181475939)) (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (node (lf 2751766537) (lf 7822338313941447966760) (lf 2751766537) (lf 2751766537)) (node (lf 129206375243971) (lf 8560289124092278980616) (lf 129206375243971) (lf 129206375243971)) (lf 66527500755045)) (node (node (lf 99516071190661) (lf 954862086109429812) (lf 99516071190661) (lf 99516071190661)) (node (lf 1433647) (lf 1026919677798449204) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 7674611229068567592982) (lf 114912791199888) (lf 114912791199888)) (lf 131407076245678)) (node (node (lf 120409073901723) (lf 8053850123) (lf 120409073901723) (lf 120409073901723)) (node (lf 991273) (lf 125351037239368) (lf 991273) (lf 991273)) (node (lf 8120868889) (lf 8560289140584953397286) (lf 8120868889) (lf 8120868889)) (lf 3195157))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119098552483) (lf 8486313007608072929308) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 5534689829625983565832) (lf 1630279) (lf 1630279)) (lf 59930162520101)) (node (node (lf 3288473609) (lf 83571943997464) (lf 3288473609) (lf 3288473609)) (node (lf 128104984289417) (lf 1035920281325846568) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 8781316788803793485836) (lf 59928551661581) (lf 59928551661581)) (lf 128108541542568)) (node (node (lf 84023517438318590189256710) (lf 1053944576715079738) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 963869282746941492) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 7305766421785276301338) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 85837127663781805736230924) (lf 6862945483724127797272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911276699) (lf 963882478497087564) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955625000986) (lf 8781695110963702595632) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 10805829783) (lf 963853888912949272) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 1035944469373648980) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 8560226109981379395658) (lf 6241820701) (lf 6241820701))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 981870487116922908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 7010510420318724866056) (lf 5436416071) (lf 5436416071)) (lf 61029808136231)) (node (node (lf 10134659219) (lf 1053928084040663068) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 918828888426643500) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 7453376395475658784780) (lf 5302214727) (lf 5302214727)) (lf 130857656139946)) (node (node (lf 2214797321) (lf 981896878281670732) (lf 2214797321) (lf 2214797321)) (node (lf 12550840499) (lf 954865382027067450) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 6494001601647080685604) (lf 52232641372183) (lf 52232641372183)) (lf 25636487230))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 10805829785) (lf 963853891194765336) (lf 10805829785) (lf 10805829785)) (node (lf 14161584323) (lf 1053959968602800214) (lf 14161584323) (lf 14161584323)) (lf 122610177917086)) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (node (lf 2751782949) (lf 810740298346299432) (lf 2751782949) (lf 2751782949)) (node (lf 99135754491495030974873608) (lf 8560145008904202862600) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 135805726941383)) (node (node (lf 29139004465157) (lf 963864887586111532) (lf 29139004465157) (lf 29139004465157)) (node (lf 90673421238059478307651620) (lf 1026915281094344748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 6051225692985136201750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 909419)) (node (node (lf 32437539397651) (lf 117656804851798) (lf 32437539397651) (lf 32437539397651)) (node (lf 99517749035156) (lf 981901273039798344) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120885333) (lf 7674638259462424887334) (lf 8120885333) (lf 8120885333)) (lf 3293449))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 756690507358601244) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 936825696159399948) (lf 117111747289283) (lf 117111747289283)) (lf 7181459523)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 7046832169) (lf 918826691014000680) (lf 7046832169) (lf 7046832169)) (node (lf 129207314800843) (lf 5903624713299868942348) (lf 129207314800843) (lf 129207314800843)) (lf 7047274569)) (node (node (lf 117108525670533) (lf 98965106982964) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449485359) (lf 7822338320538517733428) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 7674728322658879438870) (lf 5839167571) (lf 5839167571)) (lf 7449747505)) (node (node (lf 8043618172539944263818) (lf 125353654681700) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120508441) (lf 1035953265466703944) (lf 8120508441) (lf 8120508441)) (node (lf 8120770585) (lf 7674728333653995716650) (lf 8120770585) (lf 8120770585)) (lf 3277079))) (node (node (node (lf 756683911430455428) (lf 3539291) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125905692565667) (lf 8633913981795782049820) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 6124994647185017716744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 107598678076773038304280612)) (node (node (lf 5436219409) (lf 83571944194072) (lf 5436219409) (lf 5436219409)) (node (lf 1044928033423917192) (lf 7822230229749414133804) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114897932) (lf 7674521151578461880332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15638233256)) (node (node (lf 711652314142883974) (lf 112159514787912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040583343) (lf 981883681256456244) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8781559990880253329434) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 87971467575444) (lf 6641602569237720039448) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454618) (lf 1035940071327137868) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066955) (lf 8560226103384309628990) (lf 122610245066955) (lf 122610245066955)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p41623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69610f8065034a3bc27ccc6710069205e45d88169f2f19943914f9580ca087c0d4817e9f270d7440ec0fb07092036406830a901f2074407449580d212527c8c63f0c823e3e2b9860a90bb210442e47e391961f8a7c6c5310a1d3e2e04882291eed3e26018801b08e501fe031807e9f0f048401a4e6f809639ba7c2c21f01d53e0e129829a9e533ca41874f818be617bc7224f7f8a721b427bec10900f91f4636f8eaa819b1f440664f7b82263de629680ea9eef044c7bac52f01d53dce17b807e8f97016c066805b0f96232c3db806d05760ac27b8c8490f6d1ebe02d808d0f5e3d727b7c7e510953db621b8f549ed718847224f6982263d927b3c84b10b3233442c4f6581260db407544e7812a139a783c05b019a1f2c46587b700e20014150484d819a3c1c0bb47cf819a1f2c3e788cb118e1edc426806f000e11f2275c09509d53d8e033836f01d53d863838e449eb73d6c2754f5381ee147c7a94f5d8a2e016c21b8f5c9ebf016c7aec4a308fd3d667ac80cc9eb7009c0754f598f9e1eec03847d58faa03327abc05b031605da7aac70909993d4e17084a90f57016c3d54f51865a0e127a7c7cb01990a8615082a69183234c46087729e9b1eec40f4ef3819a3bcc11c4f4b8fba1f9a77cc015019a3be43d34813910e204a7a4c29d1e8f09541a848539082214a7a2c05106923d0e12a82968f9b1f340664efb87ce033477d81c49e4b3c9411b430987ce0c22313c60f0aca189c2fb4edf80ce3b7a7a0c08b06113cfe470883791a620da79ec0630092042c03f4f19811e04141a58f189e77090c0ff4f3986de0ac203dc0d301be01ea76fc36f1dbd3a76470887791a621da3e9c7d3019921b6469886c901b203474e83849e6f18ac3d04f35844e108a799c39d082e0fb2798c1a901013cbe29880ea9e5b14f431f4f2b80920202400c10110013ca60668ef9101d3c9e465880c900b231c4024f258fee1eee46387ba906b237c41a4f2381ce108a722c7730f32391445f4f218f063c7e3d088dd8f32391446e4f1d9c6e224278dc67f1ddf1dcc77788909e3301440594f0f8116017c1288f0f0616200c782c8cd101d202602f8f0e9003023c02380b28f67011c02482028f5f214c06687b30fa91e9640088090f4a1ebc3db88511e093c5e3e780cc8f5703343e587cf0f4a1eac3db884d1e0b3c140384f158862033423f87cf1e27231c4264f119012221c4284f0f84a20a9a786c4370b3e1212749c0491d2539b60258e6c8f87027c1c287c3103b233440e407b809201ea785c0951e1314ac07547dd918e1f72783c7dd118e1f3a410c7af10413c16003847e8fb7232c3ed4f0380ba00f407a818b1dcf01b40668ee70f6d1fa645887e880fb018c03e4f019196200277fc06300f51f9646687e49093232c4244efd819a3bee3f28ef9919a1f3277bc2371deb0334779cee70fe5077e04881de9de3047c0bf47df8fbe22c440347f58fb6232c3db47d7846e050c3fa88cd0fad3bbe46f88be9cf7025473d4eed8f5e2022775c8e1114f234c45342a1901203343d787d285330a6400e82a083c7024409381e29dd30e14066881b1dcf232c3e54ee581a63b8e06a84229dc3019c1bd8edf84a60ac2040c063010122e63b287b58f6a22e276ec01f00660a5a72dc04d1cb53b6e08583949db315042844ed785160eea76ac09103c53b4e12e825f0f013b4603c81b49d9f029c289482591a62092766c0e90c81222e3cc865111162342765ce7f00693b260a98ec49d8f05842c6482d91be20b2762c39f0779222e469888a9d8705540ff4ec18ad63afe0aa858c9d7b0e7c75dc15b0779230e461877290df23244374eb990fa223c41e487591be21d275bc3ff08020e9419148279192209a75ac245014e0802759c37706413ac61ba83229d5f11942844ead89b21422755c79d0ec6156e46e88df116515462a880d70ab53aa600d803108dd3a9e12b825508053a961ff8403012609541bb83229d4716a42d081309ccf110c7334ea1812a14cc22184ea980b301436a86e31815301660386dd18093a7e74b8cd3094a332274ec8cb10353a6e06980d70c7d3a6606b80e704913a5e25b849f19953a56034848f0f161232749c063021206ac03e4e9191621f7a747c48f1d1b1aa435987809d170e7c1dd4e89844618fa743c0dd01c600d2742c72f1d071e143418e818f32225446488d49cff095c12c87808b631e2c2d880690a66123a73ec0690a66123273dc53509d539e629e80ea9cef1dd43bd85b29ceb088c31d4e738212087c0d482489ce314bc2ac4e6f80c6042c178807e9cdb018c17a807e9cd7051c13e80349cd30dcc3ab4e67812a14cc27145b78b6e1ddc2d84e658a5e1564069863e9cc7088c1244e618b6616c43c58e5e9ca7025421e8e529cbf14b431ec0690876123a31cc63d01ce18e272ec52d0ab1396e031810d00fd3966111852f0c7d395e031852d091d3956031810d00f9394e280852b09c53946296848c9c9f15d42bb877f0776393614a82810069392e30984c50e5639262fa8e478f3221d4722c8df119d390e12d83209c831cac26287109127234c4494e3f8f32205c45d88d69c7b184c26285fa9c771b0c7184e398c1e17da71bc8df11b938d609781dc9c6715bc2b880349c63096c1ba82b89c5f183c31385650be938b6398861909f138ae2a3854b1805) (q (ReplayFast.packedGroup 6 0x181a845c12103b5422639f879ea10f15b42c550858886123a841c67d21032254454447581620d52236c46d003e11d283fc5030aa141f645f87b50ed141ee029850513cb10f423749919322279283cc77d0d2141de2b6858ca0eb0e7c20147118e4e1c42839c56d0b2141c614883bea0df0e7c1df506d83a6080a835c73b0f3941a62b6906788ca1642832c56b0b1d418e14583c0a0c322fc4518712a0bf1dec346868b00b210fc237505d8ad6163282dc1d320b31364305505788ca1a4282ac2911d15273e18c84028e231cfc38849919322273a829c6650e39414626c8604a09f222442f504d889e162a825c1d30c0d26462ec8990a09319a401a50478c5217e2822c54920871cc427d504182be164281fc6690cce00d281ec889118940ee2b68604a03f184480f503982c20efa81bc14103e940d618c871ea06719943465031918a0e6c41a83f0a05f0c641fe502d90c621ea815c39f07f940a61cd83f0a04f09541915023811a021c811502582c20f02811c54909f5408632b8712a03f15842fd501d86ee0fe479a400b80be21447898eed1e2e002c153501b80360a5a6bccf991af1345607c80ef01ee345280cc2e1202f10dc254901588fe404e7b880709eeb088c0888f74a02300fc07b82e1096a01c2807c66b0e39403601f849d08fe402e7b8806ea013011c05a5007824e3e52802c635200715cc3025001844a049c0ed4fff81ae03547d6866b0ea93fae085804d1fd53ff634484709ff706dc0bf4ff9824208740fc81da9fef0a6414d83a107793e660ed81df025e181235fc6731f311ae635c86bf0f013fd622384450f013bee04583631df53ca6045836307ce3ca27f9ce9f08dd3fc6296848e9fdf14c43ab4fed8ad6162a7f5c2f700fd3fa62b085f49fcf14ec2474fe585e60e527f1c065045603aa7f0c22d02fd3f7e46088e10f413f7600c807e9fb719943454fd986e60e527c2c0651f093f5e32a86809fab0cac1ca4237884203aa04fc237013d3f4e1b8822f1eed1f1611787c482db059c0b6812307753f463ab87551f9f19ac3914fcd8c9e153a7e5c11f03093e6e11580651f353f263ac848f088e1c8a7e3c695091d3f16025807e9f873a7c2394fc1803601f27dfc61d0f3139e629e8fac8fb310ec24647c586fe39e20a1c09f02861f643e24fbd8cd61b327ddc53909193ee61cd83ea9f6f14b42a94fb5906a23127d9c43b08dd3ec601984709f5f215c3ea87b710a601c4003847c9f5b0dfc3ab4fab9d4e0a5a7d4c5950c753e9e39186650ce60a7a7d2c3e308453df625c80749ef739fc14f4f738f7601c27b6c53b0c793d7e1158f57823e05fa7aac37f1ea714ec0754f4f9d021a02406c08b10193c4634484728f8f040403f42378f8e1fe411b4f0f887611ca781c08b065a3c0a786c04b1ef93c0e127880c9d3f110421f87809d2f04240d580491dfd1f0e079804306761f0a747c86511a106660cc806c9cd73c4423f47cb80ce1f2a406c35910191f0e04387c28543017c1504e2d80d23a3a46fc04900f9236e0468f528f5f147c3d747a580c21e9246cc20b1e0516c62d885b291af055c735430981160c2246ac08d1ea9234e0468f6c919f148478648cd8da63a7a465c0691ee523260348f7a918f082c7ab48c38a323d7a45dc3611e1d22c625c8e9680e3016c038406d80b601b2039c05b00e501be02d806e80eb016c03a46818f0a1a020e2c0890389028604380a08617022c18541c78112071a0e4c08903911206030848088ff018423f409f810e027a264c08d099111f6030847c890b0184242448380c2120a153c05f054d05de02e8176898f023426344cb811a132a455c5491c590ede3c483b68b0f1e1c2c3430f81160c3a266c08d09990c36045830c8d071e14341467d8f0a19f233fc7850cfd229646488c291432324450485591922152418c8c9106122564648894911f234c467486191a6218240ac8d310291ea646387a88fb3231c3ec485791963d3a421c8cb10ad20fe421883e9057210c4154819908620623f8c8430fe12236447888c90fb223c43e4871911e21c2432c88f10c91fbe44787ee914722ec455489d9176228a431c8bb10c5225e45d88968f63237c3d8488991be2292443c8df113921064208888908f210442347ff910e1ffa442c8b1110921ce4588872906722c441947f991621fe23d3c8cd0f4d211646688448ffb23343fe479991b61e62468c8d90f31233e4688798918b233c3cc48bf91ae1e62440c8d50f311dce46287728f6322fc3b946239102188a00ac7b100291eb63d680148f531ea400a47a78f4e0052778c0f500b63bc279cc0671e713ac60498eb09d67024c7594e5180d239427d1c10d1cb93e860888e7089c7025427140bb811e02ea05bc08f016d38ee0338e3a8563019c15844e5812a1392274c09509d10ae603382b8856b019c15a42b380ce0aca15bc067056d0ca604983288643024c190432381260c8a192c0930649390e0498e42864f024c193448f80d2123a0bfc06502fd060e0328182830b01940c2408380c6020a05ac08f016902ce04780b28173023c05c418180ca060271ac0911c69077604881dc83b702440ed41e181220782248c0690921124e0348492891b01a42464e7d888639f27cfc10d1cd938c60338e309f3b011c080807c9f370dfc7974f258cce1132778cf2500d9) (ReplayFast.packedGroup 6 0x23c048809d038233e41e384231a09247e06e80cf012a023c701491d91da254420489d9073a17844dd87870c2e247c399893f13da276406e80cf0ab2024c48e854b1339252632e8e44927f025404987230ca6391248fc095012215742b0860b139124761ce830713460f1c6ab49058a8e1d8a481c09501221822479c8f319fe13bc67d48f389e213cc6af48ed8bc223cc4768903123e246448e89c1073a10243c180db011e00ac048861503820f4c1ec89050f32318441f897b07da0cc419a83c5078e350469f89491a8524162bf8095011e1ce439b89a1120a1444232893e92930b94158491f91e623b4481891f135a26c41ce861f0f0625224d6c8ed01ba036c04a809313a226ae39087230cd61d5a4bdc39d19f20f1c1f649419c6e1e7a481c96711f70f6448148ed91e6023c048894111f623b44d688f31282247a476c97b07b223b24bdc08f0122080c0b088f587b20f4c47a48fb923e259c2e788fa923f037406d80d9012a024c2118fd1082e1c846ee891e92cf023c04889ac928b1ce44d049418b9e186c47984090f06251439b8799107e25042e189ab12ce25ec0e08f3292cf025404885731af618324a0c8f30b9e1e0c30d8409128a1cdc3cc883f073a246420b894107d925961ce8949882e268a4a2c39d0c360f4c1ec8905127e25142ec8982928b0f641eb83d3123225144b389091262056c8314945873a186c204872d060e31844a0c5d90382261a49fc4091366276c48c872d060e270c0e08c60920b02540498f97136624144b28ebb0efa1c8a49ec77d077523ce479893d0b9e2512479c93f07b223ca49fc08f012224fc4898155040524fe48c89410382252443f894512322504313893f07a615ac49c815b0b19252648c89410382102c41f8f32928f025404987350e56251c7cb8948933f188430a899e9ae7225c4144d6f8266080a696c7990fe207d2645c6570cfd23ee1ec88fa93430254049872d0e6e26824bac6e70cfd256e26285f492330254048856d0c15178606d80d90be625d448c910108461782418c03900d9178601480d902fe061c0b7808f01260244491840b073a440c6b98d0507da20e441388310bc204cc0d281a7085a35bc64580f100720f34165893700da0e343de895110660cd41db83e08bc3024401480d902fe061c0c2859502de256c6968f9519160f3404780911a0a03bc02080931ae6037401683610596094403687b70f7a3c044198873054e0f8434a81410bc2129c2478d76a20700a406c81850382440a353c6a70f01440e6bc89c8a203105c2f950ff917e3ed63da876298c3024c04883f118c23ed287ec8a3107522e645c88bea1ef22fc44b867ca1eb228c38750178a3e405a697d03d0e1d268e20490ea9343268c7cb89a09a131c9c3998948936b0a0c1a9495b811e024468489b4924b0f4c1eb89249233256c48c80d9005206146bc905d12f5342687a8d2f03d634224dad0f71add25de39888d092330364014818512b641744ba85f301b6108c4bb8919123925de049809501ba036c7e88721012207044bb84171369256e06c80db0846256a790c1c11f6a0fb2701c5590a1d35ee31284171e41256e01480d9030a35e44ad89c112ea17cc48e80dd01b60254049809103823f44390841713a226d639f8d7a92b700a406c817f034a06144ba85f312b6056c4da4deb8c5217da4dacd79136a25ea6bcc09501223e3a4dac417136a070448cc5cf123126d604a80dd01b202446b786491f2235e24adc095005203644ba85f3030a037400c809102d615ac30583d312b624540e08f91082e18a46bc49ad848608024bdc9ad0b9e27024bbc9b50b9e27424bac08f012225d40d2820292eb023c048820092e7023c04882028be725ec3c180dd01b6036404a80930122108c7c88fd112ea1824390897312ee18a439f8deb1c063614711879d0e160f0c2f988a511c543ee1c08766a1f31ed445f50f79a5a07bc68250f583ce07a467450f386ea096c15950f186de094c17282b295c7014c05b4ad795c62b5c22a8acaa1df1cb43a490ed911e23843cf50eb8e5a0c1c462883507d543a613082630f01439e3c082630805439612982e90565155e32080d30aad3d9e28f8437090a3d9c26650e38a4610dc34f8484823b047442650e1811a148442b50df86ce086c78b50dd82ae0f0286dc04f020a0d1c05b50d9844e0fe40ed50d7821e088407550d5821e434e11180eaa1a314ec24950cf86da0d14866c255064132de8668cb705963702866c2df058a0b7465450cb8e5e424a860c065218143262b9904a9d8f15ac76350c78cae1a02862c4f109de33aa805d00b08f906460c88cdaa1873a742fb401590ba0052860c0690b6d42fe088810319e1404e28c84a32026120a85ec05502d142ee36182b8a173024c1bb80eaa16f1c7c75041198232047466e484d80ba213285ac059006942ce06b80d50ea93d061c880a906a1203e1ac8385101e3d02858c359049e0cb418550af8a4e1a5c23f50ad81d2035c15990ab803a01fa854c225024e0612842c5332109429e1fc8eb2a14b1c3c851c41321430c141fe509f90fa239c84ec73f0f393776183873f1bb9426e058820495832b0456186e717212b0637786e31581426629e8e68a12f38dc3ce50958a963aaa849c6550cfd4246351888711213c6e32a8f1aa11f054c1de508d8ae6))) (q (ReplayFast.packedGroup 6 0x237a3d7c0f90f5d25d63978974a37b1ca48e141998a8246f201dc03b033145862549160a2d7129c8b54da18e7e368288dc2152235420e3949082a3db044c7db50d786e2435a111c2230c813f960898fe4a08f183c82350238e62408a184c3630611235629188d491a7147c46948cf80c2233a8d0c517234146661149198a30708a48c150c78e52431a891c22b2245464e39389d0a1971b5486550bb86fa42ea465c10b1195390e20391ec8c0308a43004de38d56464a4a3c739128d1f1e02387c69bbf0dd47214cad9bc6377c24e8caca3d747ac8fc80b6a3fb139c272856d087a16428fdc4710b1547e600e801f23ef0c8c07484e4a3eb1a7c89a51f383a618228f8c1d323df181c3bf8402a3db02240459028a3d7035406b8323006613928f4c53d23cf0de407551e58f321fc40f951e38f12101c45f51e184e20d028efc1d32355477643a85fa92eb09bc4ba51db9c6e217a8ecc86511791b6e36d826d0e6e424a3e7c36f056d00063e78001001a402a8ebc25305694756397867ca3a71df436651d1873e0ffa76fc2e51dbd473e0c18fcb036d473608380b8a3970cb47c951c98a6e0de438c8752a26b452489a51c78a7a08bc31f51c580aa05aa8e1c45b218d47063998b2c98ef103c2088b04832f065c0c9819b833631da8dbc6e5236d46fe37286df0dda31528dec4a322ed2f963a1873f17c9458e8b186dd0dde2b428b1cad50dc22f9a466d163119946ee20183451d4922c68b188b119a5458e2539162a37346dc5f186ef159d46de37886ed15e946d622d8457159146ce36a86e50dc62f9a5efcbe30dba2f7a8d8cc610ec918060978600a013040480451af8092047c0d38166a35b095414d51ab8ada181a8d4c2292115469e3c08e9f234b19bc01a51a3887639428d0c43309de131a8cfc403084546763578fe69d63096c758519b833a03d40364045808a12b433d845ca33314d4301863ea32f19c426b871c8ea3094c15c474f8e9e03a43a8519586320d3a848c65521961d0c84851938eea1dec1768ed323230dbc1594f4b9e9607228c7c7fd1005463602980b2a317013403e513f821644fa8c4c7350cf926a68c489af0b8626a28c4c5cf0b7e26f28c3c8ff0b9e2432897c69f225d46160fd80b4a26f093489b51838c0607728c0c20b01f621328bfc1ef013f03c404f517d80ca01a42db80e301be41dc31f517b843245e62cf8176a2ef45dc25784b51c2945de70284bb1c0d45d634591738ef616428b0c4a122c145c63a186a0a2df01a4032877b0eea16e28b6c4a5096233028b5c4b3097a381a8b4c251054120261b08808a2cf332c24c8cc6a26f0af489b5165999e13cc6395163897212f470a4009909e3c4c7488f17001205da8b0c49b1989457e32b87290cfd4576331868ca2b71dec3ba85b4a2b31bfc37e91578cc61a42367c78b18f91b2e36787750d953c4601380171e21455630281dca2a715ac833515189b21c728a7c0b10a25453621b84c6823b084408e514b84e21cdc34151498026001480a418980ca018c0c4500d8c1e3c7a695c431201931e607180df00d201943208c790c7d31f603480650ad616d263cc5730b6906560c98c7c8313065c0c48195031a31da0c4c065032e018c63e818918f1065e0ce8197031e34aa8a3c1d303fd451626284fa9a8b0a44647d0790775321603280631a8a32140c68c8e9a8b06740c78d44a28701a40338dd18cc61b326b3cdd10792359a8a0c0e301a2156289fc2f7010544f600e82b0a2771ef442784a308fa001c03751398e321c6c363513786b60a8289ac7a5054d44ce218849908f944c6126912f86d20a9a7b9c54f1ee621a2896c01f004e00b4019912b9c66163a894ce87091d449e3358724a24b1adc872512386f6108a890c505223f10f42714ef7841a3bda300c6011da9447676982b0a23717c40e451198aea445e2258780a22b048c00e83a102c9444e06880cf087a015c01a511180ae11c2887c12b0b4a0612886c4d12009442e23580550d211c5629b871508961392884c8bf11461c3243dc8a310f5441e0dc83eca20b01940c0802901d5440e03382b3005603aa880c73909f1420e22b8fcf8cae19f2747c2212171368639386291b421db4701c70d1dd61e726d0c629213e33ea2c1c76d0b061a026abc4111aad35ee10081ff009e02da6bbc4d90a2135b643288989abf1a34345805913c9355e39c809d1a8722fc43184fe9a83134c2874d3f8e5e1cfc32b90830e1934161d1814f077d33ee30786290be933e639f90c70cae2244444870c93b7186474788aa93a31cf432e870c926302c41a8492f80a602ea492c09501263f3a2f9c8ed0be61bdc4d9892513a224da2f9c9db01b600ac15888ed0bc2025404780930be60f5c4978f970e4624b41a883530e42194c397838104ce1cec3b28c610cfd24be49780dd01b624c43a9873d1ada0f246ec4c61912a22da2f9c9db01b600ac15885f301b2024c04889e7126e0a946dd8d7107ce108c6e249db91da276c37186ef125a26cc49249db91da24dc37389df136627461e7896e93870e341a849c1811e024c1a949b3811e024c14883529363023c04989b4935b0a0c1a648ed91da17ca49fc3c71b41247604a808f0a1d23b6476891d123e24644e48951011e024449f8923040605540b089a1922225ee1e8896e927f269c2f080db01b2) (q (ReplayFast.packedGroup 6 0x314c91784e709d203a428a852b00662fec2b48c489bcf23143a1862b212d15a6191878913d215a4591c40d168527a63988733164515a64688865118a21d45a189e9181a15243148cfb208e13ec6f385690136027477d8f1ea45f314c624935b245e16440998b430e6610343c488c510ea220441384c119f61dc41db8267266e415a917d26b1d420254260855d0eee1dec3bf856f0d2213ac074852b0a6e48bc28980511c66094c75383fd0da206e420985fb10fa239c90f8c58a6b7183c6244be18dc61bb45f04b3d8e661cbc59e533788ca1644935877d0cd2112c99a84eb0242039c295933703b94d663148f1e97f718643078bfa9543186c3078aa0a6af103c2068a66979f170c2ec8bcea64f10341389326986318a46185355a6aa184c3078c02a6ab310c30c8bfca6a7209c9a8c76f076d4d3e2068a68a3bb23148ee934aa69b4d2c307930b18a14d2e9858c46a69331143078c4ca68f013c08280b2a68b18c43148c38a6874d04621861515494d06307861b15454cfe5b1861316fd4cf67238cfaa67702b499cc4670a254cde04a9041006a10f428981fd0b214cd620183ff06ee0c8a999d33314ea18545bf53338c1e186c53953318ee233ea997c77126494cb62098400a65712dc25884a51c094ca63be83fca64f2204992c827112a0edc98a8680a63315b498c53238cd209ec34653218bb22d3298fc44f218d4c763c58780a6370aac3378264a633162c83b9317887a444298ac44f02661642989cb8d0c3629e2988d311152a186455253118c42186c60149d193a23142537ca6f16c6188453a4a6f8c32186c537530f8ada4c3602c80550b214c2e3a4922913a148be9178322a6132c9c3078b28a60f0c4449852fb93a23bac97d53058e6e223a507c3d9141d4c0e1218204a45f19a491753018ca61a2a97fc7870b9e2d0c206924ea5fb04cc1db52fb8e921e721d6c881112a0eb497cc5831c894bde20692d0a5eb184430b8b7e97f3184430e861717f14bce2e78b38a5e32cec977c5cd16354bb61cb8402a5d7167c679433d88b6187445488ad112a21948de833d09f94ba600e8f38a5cf18ac3ce52d18c3a4b42972c3990f6148c63a49230a0931a4c346846920914b8e2ec8b4ea5c318ac78f52df8b9e2a22937d2bb09a2074c8f886070ef61dfc75283ff0d220ddc28284690646080493780251d1d4b763be8ea4a4df029c100926f04054b6e04b81f6a5b3428c3cf52d78e922e4a96ac4fd1ada1a02969c05101754b4622d872b0f0e2344440906110ca225427e83352379445e2249116a59f22fc45189d0a59b06e43034c358b7e173c61a51f9813a13f28fbd1f723f247ac0e982010406090c0b452cb87320eda964ce3f068147de017803123ed2a4e04e88d110ca13f2548ca9325922a4430c8a96a593186c3108bee9527187430b861f15254b1e02880b49ae735cc1db52c5850e0d3a961c72b0e52301a960c5cd17cd4afe181900906a94af60dc908ca57715ec0ec8606a57331342dd8c3aa56f0fd43c052b5888614cc27252b38efe0ffa958c21d04421002957c3fd044e0772956c6570e524aae740867ea55302bc1a851098cae1ca488452a78a0214ac2c5856f0ada13aa952c1a50b6d4a8e2958558a543035c275529f8f161b4294ec38d05f54a6e2058a6ca5330254719858b0b1a10f494bc14d00694a5631885f4a52718c478f529189d614ac289528f97ae177c522528d97b617745144f87812a162c2c6843d1f0d30c63158c30a5171b8c3728be8a083119c8205289868e10b2943c8a9112a3f3a942c7830f0a2e4261bc5d90b8e30da941c02f00620ca407484eaa4c303940739260a50300c400f8168a4ff007c14e527d805e3b5293dc54b0de21d8a93cc3d1148549ae013926aa4ef0e341aa52758aea00d2810c7292041495e92b8b8ca4e71a2c34882870df949c611d80eaa4df09040b4526d83960802935c0e309d549a63c585aea4cf391c80f5265889610f4345526384c609543465261865200cc275525f844a049c0ee525d8222156292dc6e30ec9496629b8754a49f493c62452579b422e1292ad11909d5494e0dc83fea4a3195436a872f21ed493e723923ca49b229c925c8b50ec549262a58762a48f0e34922c28706a9490e3a1879ca483195c4ba523fa1961d9415e86a298531d0c6144bbd8b8617645de523d8ac233ea91dc035074e23362bb878091632334458523997ba16f461c523798a618a46245235904e21e28e7d1cf036940a62039028a4670e441aa523188f61a82917c2550d2148b602c8512a4571c4439f9229914623943cf522788d248961498690a4473cfc90f52218f061e1c5b9521f8e861e7a90ec4690a2529f6203840f14f9486e1e98c52a4331cbc3cc5217a10219fa90ac5cd0b9e2a3a909c5cd0b9e2f8a908c5cd0b9e2fa281ec7272079483e119842ca41b1e1483050838dca420a905c25b06ea0ca2904c5cd0b9e16ec5e852079e7e1e7a830c72920c148164448710a063101c81850618cae4182696c787081e050469652038e5e315a900c3790ea947fe2e785bb16f9470e2e685cf16b940f681e87109ee703e47b94d578c42355a80cc51f20313ff602c8ffc9ff708b47fd4efb84263bea794c2131e51424636a9090a27703e489d4cf98e5233e286fc05f21bd155e2978556a02703e480948df821a) (ReplayFast.packedGroup 6 0xe7c9c5c1610779282e7f68a0aa71315243b1537d899e15628b7c63f22dd282e1ee859302aa05849be8a0b24ad4bfe5bf8b7716c62e2c99f84c525fd4e1e26292f2a70b03841914a0b941628342e58b76941717742e18a0aa7070e042165381844207fa9bfc36d020a0e5292bcb95170a2d9c2629256a6fb164c2c5877b0efe15bc82b8ea503fa4a425b0c6190c1e2d829bdc3ff0802024c96e53798122024c2004a1f8bba170c2ec8a1ea6ef4b7401a9375839e4cd29b9d3730b96177c5e553739446171c51e537181ae18ea9b7cb350c4e2cc296ec3a5074e00d2948d2910a2135fe2888c37820e15625fdc36d06452f3e182840087bb0f742b681d30c16477c29a85e70b1517be1e8890c8bcf1194261c43d09c90f762f383dd098618e476085950bde2c8c1e98bcf26da2fea5e7ca310bb62eea591cbcf14a2176c5f445ef87ba18e476085ef188629042ef8bd28bdf30dc2f383dd098617ba483c3a50cd21e022f7c3d325b9130e7328eae87bb17bc23289e90bde0f743c483d30986241c6bf8b230c32231471b8bfb26d718ac84e4bfb97aa176c5218ec118652c8e2328bfc920f11943c48907081a4daa483c6290c1e30ba261c3d30bde11941ee85e717f631242328551089e1e240f286291646231471b936f0a92350c4458e1d010e025c0788233098608140aa8f1f0f3a0dac0d089071ded4dbe2328c0ca6db13146d050a58cba1d24852879e979f17742ec8bcf1d8228a22f7c3d30bde4cf6393933ca6cf4d9c395872d16494d9e5a18739181917be1e993670bde35fe2068b348bdf4d9c1e983dd0f1217bc624873f1afe18ac3ce88e126aa223a6bfcc490e7e1e249aa89c9138a2ff461988bf0f3215242b587b5105616443b1813302be1b4c6bf868f04ce4b2a2f7c5e71d5e14442a080ad18921cfc9b6808f138a35fc2f7536d8c5630cc9b4cec124f14d9e1e983dd0bce4da42068b2326ce4dae6d084c516494da6314860f0f12231471b9367213a183c3c48629181a152444581a10b26055452853678a22162c2c9877b0efe07f4752905693d31c9c4f452978e861b747554e2382aa4c0a617c8c50bd738dc84e43dd8bd62f4c62183dd0b8e29047608c2e9aff1dec3348667252e16422f5c3d31afe17ac2328c3707a61c9c3c48e2308ca4d522f5cc3707a6179c2f592dd9afe1c9c3c493551c4722fc46288a31c6e21d4601873f098a3904844870d060a104c3b68401037238f22f5c7890bd635fe2068b3a8bd73abc28881071b0a1504393873f0bd607f46bf45eb8bd622fc3da87630da61a2c96e86929b0b14c42ac4d7f8b22454c3bd93450bdf1a2c3698eaa8bd717bc71185eb1afd17be2f485ef1b0949be2628613207a23141828e3724de0ff261bcc3718a54d961d38780986f30dc5ed53638e861b743b153618d9a1b249afc53b091930de61b85df1d8229222f3c0950bce14d48cc863f164f03941178eb68bcf0eac2f345698ad213042f391f726be2c9c6d08b28a6bf15a42f38efb0e5a10343c484c125e64d5e1e98c1a9df70f4c61145e79df6179c8ef856926ae0f4c59a535789823682979c60f26ad3bee2b485e723be1cb4206878909824bcc45f879911461ed441593570e7e40f477d870d09d2194c3b78449087a164409983b704ce0cb4347935b8da61d929abc8c510ea22fc4518629208e33ec0dc876d0e263c7c996c30526594bce30793571df71cfc23292f30d221a2c13386d326b64194099839907a60edc5ea8efb10514d6e97984650d161b4c39f83d3186618ac755854b17a9179e2f385fca5ff1594318909f0be917f61e98b3a8bcf477c2b4840d0e5a179c3c488bf114617f42748449087a16440aa83d313a30f4452545fd8982119497983d30d16274437993368bcf477c2fe92ff1d8215ac2b4872d23be3a843c484c10c264d6c27384e901ce00c41cc817f0bce16e43c58bfea6b715ac39687890982119497990410d221a2c1cc83d30bce3144379878b267739fc14b45fda3be17f497fc3d3188517f62b491df012a130430992ff08264cec2738bf501d215943188eb7213e06e42fe533b8ad2477c39f872d0f12130423283990bce4bcc82b868b07a61b4c6288c39268a3aac3798565213e17f42a081b926763eaa2f3d1930cba4bec45485e711494bfe97f935787a64d5297fc46525fe198c34586f3269b0f4c99bc3cf15e14bfe39683d326994bce3bd9336a52b159494a526f882642226b7c789110222fc4138817076e0d0404b8d6e8ad315a493792f2a49f173c92752f398422f6c2e98c52a4df4844927cbc70bb230b260cc549013a13ea550cc190ad22a8499e91c10e664bca550d21b15424d5c3c484c107a6493c6164c198ad230648fbd1f124de47da60cc56907a6486c99e8c1909824bfc6164c198c2e183c60c5331806a0e948d345698ad2477c1e9935b24364cc422793571556186c59e8b4318ae4a2c9aec2711d054d6e1e9856923be4d5c3c484c118a64cc4227846513d2276c606533d8e662d0a998d0870ad148be2b68fb588ca162a77dc54b1f6915a677d844f07a615a46298b4318ae312420682712516183c7424efb87a615a490d8efb0b2231240998b3d0982183c3c48b4318ae10341388881118a209c43a9331076d3bee59e84c1189215743c4860f16464cf22b4c56908ca10f427445698982)))) (q (q (ReplayFast.packedGroup 6 0x238484e921089f708042b980970c16130427d4bfb985a2fcc30c8c2e97f31e244f48c2318062cec629861d081a30ba5f8c88f11c21e725f6c53509c92c7609981fe93a7074c8fb86088f5b18948f9466184aa2fea32fc6630d1d17f618292ec838b2fe45f64137826e0f74971413781c20f7458e8bf9026e071420685cf25dd07162e79367038a17345ea41c58f12231471b88d110fa37ac0e285cd23ba2fa20e2c789181a4bcc31483991f021c1c3ce413787ba2c740f28f79026e10342fe413797f21e241f188d110ca21c443e83d318062f744eb89d3278a310c6298e3d0732114c7258e45098a13f49e182150cc2197c0208137038a1fa43d64b1d9df64d5c58e8bf1081a0f4c5974bf18f120f4c616938717e52c7658e87390e562cb258ecbf10e5a2c728eec4c5247947062b08e389c7b300c9e28c431c7a314a8b7c1ff0406040c05b50958e7e1d8a83dc01d006611ba5f6d07b0c32183c5f6507b97de184c60a4faba78e3a943464deb8ac237aa7bccf790e561cb458f4f7998021ce459c4d878cd2199c9bb4aa188c21a42505d29f277d21ae2e785d30bae288a416c727238105be334827b0d2103860b78eb525fe0f7448f80e1219215cc88686370c16156426a8aa12412107c21480eb1fc607fc01180632771038648f80e102de4bfc1ee8d8714161bcc4168f79089e11849048413085207fc099856925c64e1499e934b212a15842c3886b0b9a38dc90f8be69ef3247c6c38a0b1d6a4f1c34892571d4a0bcc3bf877925ba3de475b842d01ca03a4935863f1d4216ba7bcc41f084203ac2678f78905b1bcc3698569267a20b2505d3c70d161a342308ea524124b742138a0a81c305bc75a93c725fe0f740708573221a182c2ac84d515423eac9048691085241ec1004aa1815a4872070c91f02de3ad49e392ff07ba361c7d586910d1a113c23086d30dfa48243c58413083e108421481ff040204cc070855d0efe100c99a8eb1004a4e94550848b27761cec8b7933d23ba4e142c3894110d547768ee8b72a2df0f742b4c3d325c503869b280e082df4bfc04881d30396073c6c3916f02de1a3434584610ad209ec74393770c7e43022b4c3dd25c64bfc0e98d8722de05bc048868b08c24edc34685691dc2107c9be841307ba1e241e9933d276a4e1484a85cd24222f9c9788b1aa76b2b945e486f110594df63c586cd0d923a842458fd09b0f007c0568469252105be36981d307ba05bc37992e30f120f4c99e882d270a42549be85610b9a48441cc8be71b0e2c6a9bed33d0f1231245ea8b350e7e152c20690fea12b1e2459d8c51278a314c1cc8d87881a2522416cc2b1846306c6168bc90e9218a484a416f82de4bfc8b7882d0d121b4c1ee86fd25c64bfc0e981cb22de024423093b50f16073c0708aa107ba1e241e9933d23ba4e1494f93bf04864cdc2e68bd516362b54314840d070609ac83e864f1b0d4a7e2e885d58baa2f728eec78915ca308c60d8bc9165e183c2a5840d070641f2550c78b0c7e168429e86d0905b074c04886910ad20bcc13d9257085a4ddc0fd93a726f915a67a1829705470e941fe416fa5fe45bc04883dd07f20fdc21484270ad2113c230868915421bcc94f82a305de4b8c20981d323ba0f4c9c2934b0ac20e641e893bf036e06d4099816f0b0e21ac41683cca6971e246248b35188e4bc620690eea53f099417c806326ed47763c481d307a62cbc20693c095430f74971856908c2024497f86fd0f1645bc0e780e10aba113c21484130396074c1ee878915420f4c99e9385253e0814099858710d621c471b88d1081a477294fc1fd0f8e06dc0bf8197277d47768448b4295430f741e983cf15c915a620f92ff22de072c0e9809107ba1a4494f86f304f6495c9bb8575279239947bc92e30982104c0e981b90f122a842b483d3267a4e149a5856123ba10349784f79a792144422680a71ef14f267678509099e03aa8b7c1cf0396074c04886690cce3a1c8b79376a53f107c0e581d301224bfc34882971dc200940199291014e03ac9e486fd09164a7a9e4cd8524b214229e3c77d0cd24cd29c2c6170c22310a904c3ff080248241d29384a783308c60d8c2d165e4f0461553c59886158461153c39886308c3088586a5c74b8c5ae8b8d0b9a2dca971d3c323864b8a9e1cb550ba62db29e0c60f21dd4efe5258a2b0b9a28ea593c0d9164d4ef629a8640a777029c83d85070a7e03aa97fc3dd17954826048802126f52f2e5e59209177b2ef497f53b9836a05a29dbd26327094ed60338eb1275f4b741fe53a5804a099418d80ea81c3241c9988e8700ce01a407087550da148e69d28bcba75e2f2c91c53b38c1e306a9d8c1ff215206c29c2d38526ed4ebe6078c230b8e2f025e5c5bf0ba62f2a9d6c48d0d954eae032806303654ea6048802b26694e9e0888ecea4af034492b537da4d64df428953a5a412287c97fcc130b822f22935c5110a1207ec2ac80e91d6d495e071926b0ab21422505c06300ce0c021eed38d14160f742b691df03a6182c29a85e687bb0f74505846524ae4bfc760939d274717749d0c5d914114bfe9cb92fea73f15242a58b4ca73b28349cdc5df16a94e5e9cb93998bb217045be539796ba4e562e18b5096eb2e142e18b74a727197439e870e9417421c50553918dda1b7c5c9538f8d9a1b1c1568754a71b) (q (ReplayFast.packedGroup 6 0x2e44206888125e64ddc3838b788a17423c2e88a4c866f0cbc0708c4d184e1e1c62b8b3f0e5a185c4ef81d31f560ffc2018ea5266a2e442098eb10b0610349708c3a865f0cbc74e85d5066e314c59d8b8d0a1610341cb86570f0a157c9c293c51c89157e3bf89d913aa074c30584c125ee300c94f89d08a170cdc59d85d5171a103462986571d3a0cbc3c2850b270a4f149e0450b967609c420689d918a63a743c281d307fe100c752933508263ac41cc850b0b06157c61c43378baa0cbc3c28617066e2c145a186570f5a1dfc5938b350ac22de46174b279686195c74e81d325e2412c3058625164e18d42608bcf12a22534209841f0f4203ac4708eb5048a2184592820108b6025c27e47ad8c2e1eb459a85610c523b640dc93bb1bd53b661ff841307323f7a3d6c95103a6100c75293351d623b642c1c1d30806098c01983ff084243242b986350c164e9475a84e4866f0cbc2ea87ad072e1dfc30b8e9d0f0a0cdc20682710f3223144158875076e04cc09e8f810b0631245288deb13a7090c4e9458384e21e1430b840d117e225c3cc882b076e160c32b8e449f0309c4206878503a64d6c18284010826142a19bc6170f0a2e5432b8337170a15844528c2f91c6485a19bcb950cae3a740e992f12096182c3128b270c6a13046178b6708b60cdc9684c2f92d625bc75a80eb083e2f3e5e783328f5b0cbc30b85d51d3a1e143d68c2f172a31242068629111e231447088751bd606e41ff84130f4130be32b8e9d0c2e1e148e1840d04e21e6445f882b112e0e6497c83b698431cfc38747ad8c2e3a743c281d307fe104c3d68b9504e2142a3d6c1d308060c141ff84130c2e3a743c2865718421034447906111c213043d687a09843074c2018eb1266a3a949d48c21185e090c2dd820116fa47ac7c74c2183a6100c131830507fe108475a93a509a230848f945d5865e3e041cf908f0baa292a7c0c32f073e423c7c085d114a13e06197839f0c2e3e043148e8b1d4a06e484f8dea9f030cbc7d5839f211e17445214eeb8aea19b498e4e9d8e6e1ca45a14d6f8c2e18a46f58e9d0f4126de3148a42865f308c96a8b2f065e2dcc2068c2d136e4d9c60d49b784e2195c3c281d3136e0ffc200877f060a412c610c625066526de0e989b71376104c210841f0a1618645f98eb501d61344886860b182615745bc88e31e6d142e0e98399081a35bc78f83050c4a47ba197cc231f56306c3148c2d0cae2cbc96a8f81065e104c815830506671cfc84e8eeb0e1d0cbe0dc86290c1e0e7c3c287a11e3e238443b9047098a2fcc39f937d06660cbc610850aa55b1b8c19ec7370f0a0ce444788c5255a22d44448765065a4bfa19bc33d0e260ccc19b4339867222d444988a719160ccc97f5287a50e4bfa723c7852786195c5a18c49081a391a9e1d3c1081a4eec9b753c196f222029ddcb7910f14b5639b8729165928f62eb85bf1479250622a8b548b0b25044594337866e4b522afc6570f0a157c3d888911046431c2c283b6a773159431890c30f414dd60179374a76f02b41024f5b812a3d6a94fc1d309aa4a7c96e53b58ada4bc29c3c89521954c7e2ae932496f30e6445249d3837207fa3d1cb790c4e06e40ff81550b762dba285c6291b421cfc26087a313a61d9c470854111264c7c285537da5fe3bac3d153778c521e1c5f853678c1e1e149b2c88f11c2485e314909c8673195c3b2832f0672485c97f52498dca492259ec7271679391e7238626a6b709c46b753578c2e3c7a9a5c617261148a691492ff8cae1c3a873d0e726694bc60e9904b0c162c9c9de52ef9d023f3a976c40d04e2452c1a0881911354a7e0a880ad0405305e30b860f182d49be30b860f16d549ae1528dd2a1eb22fc32b90f49ef3074c7bc5257854a1a8a927d01f10f721ec3864f5380d23d4a90ec4c509f148263c292aca40b16cc2da85390c7d30be00e802f185d47de2a384f8a3bb0df488e51018d16016414b413781ae1902070c0e1026e3eae0e98f809db316ec5984d878bb62f22610c1fd077920b62608ed887bb0a2c3474137905a04dc1ee8c15a49e2f6c2e98c20905b04dc1ee83df985a2fa42e68c52826f04dc1ef83dd105a2f4c2e98c1496bf0e0c3b2482d87ba17642e78bbe87bf04dc1ee81c598362f542e68c42826f04dc1cf8ed707ba07144168b5f15c20f7c8478a3496bf0e7c2e98acd07be423c511482d8c52173c41685d916262b2c39f83830dde22364e98764838b04dc1cf8ed71c7a4ea40e2933d111a2cec5ee89d515e2361c7d5873f07061bc437e876513a64d143c58e4f0f01223699e8137073e3b5c1ee8629111a1734572854b0e7e1bc4755488da67a2c6c4cc8ad50e7e3eac1c18b5e838b04dc1cf83dd038a4d9c8ee8c0316762f7461184530f0e13142a3873f24de2234880876710be0cbc90251dd87ba47749b68bf2a3bb17349b68bba9f570e7c7d581cf1c7a4ea46c3868b0d1a118472650a38982113c2844f81873e3de67528e8a9c9721d42fb4e3d82ba0a541df4c2f82d245ba5fdc05304052fe644388b296bf4d6c4e9d0971165223645a88b3114e38dc3888651a146422227dc6190c2e2d7a070c3dd25c603841ee813713d2074c4e9862507a62fe45fd8797081a2cbc5a18b250a92427447088e710c2223432885bb046613ec5984bfb8f1227a45fd8617111e) (ReplayFast.packedGroup 6 0x40aa60fc3cf18230f444fe4b8f879e2bb25c0c5b51fc216ba5b8d0a903fd2dbe0e9860a96d709c41378ab8964710ec2484a418cae1c3251ec5d507750cf622d833c946f1b943b44a0f9126492a4e2ce4b11891e8e318856521861e722e5c8dd243d160e2c186110c262fca2c1cc1b0c3a2ff219ec45717750cde2b0856518250cbe36a873d0679038619b80e1065e31342c1839f0abd160e19b832f01c231342af8337065e0384626908f251d157e1e98b86865f038419b832f18ae160c9c6855e8b070f4c5c7455f81c20cdc1978c570b9e3092197c583138a3b04070855f073e0cbc19b87a28b0703842af839f0efe0cbc19b92f10b0630c42e587a2938b0cdc070855f065e0e7c4e245cb84860f4c2e5455f8abe038419783371299157e9c5832f066e03842af894c938b173c2f5494d87a617645ab47a387a6283a2f5c3d316dd157e197833701c2423c2af45cba13a238443b87a28b070f4c5c0455f87b2173c51b43398b863042197c0e1066e2cfc19c8b91081a1e2439685830efe157c19b80e1065e4bc476083d11499160e19b80e1167e0ce45c8840d0f121cb419785830abf31149a4936486730e7c2f54337866e0e7c19c855f24362e2a2afc339066e0e5c3bf89c50abe16342c5813302aa113c2e5894d140a177c58a45cb938a0cdc3bf858d02aa157c19c839f2739157e19c8337073e2e343bf89c50e522cec1cb865713aa27641d383a50b96157c9aa9041006a117c2c8815513a1157e19c83370efe0e5c3948657138a0e7c5c68b3b081a09c499288e30abd27165b5832f06720cdc1cf8b0316da28f419b86570e521dfc0e9904b0c1618942608c1e86730cdc3bf8339138a16340aa8b22938b0ce419b839f065e173c1e98b70929b09c42068d73218d0ce64e2894d06720cdc1cf8a411c8a0ce419b839f24de173c5198afe9c8f0f645044e4583a60cdc3bf860b0982253486486250cae1ca460fc73f1c05290676093a294731774504494d929a27161e98338929b0cdc1cf93968b971e1499343398672172c4e2832f066e0e5c3bf894d166a18a43948b1b0e7e152c3728eaa929b195c394878504e2103499288810c1e4da219cc337073e172c5c28b050e522d749b3873f0dca0ce22e5c9c5065e0cdc1cf83a5072e1dfc8ef81d30c1618d42e5813302be28e4520894d25312906138840d076e20a444b904d218d28e64b59298938b0cbc32b8337072e1dfc3c292f1138a2cc459a8565114a21e42e2936f1472281a4e2c785066e0e5c1cf8657065e1dfc9788a410e520e9c1d28271081a4c94440860f26aa27244e29041006a117c2c8815524f129065be8b850aca229443c85c50c4e284c51cc1b902aa3cea2e5c591040614148fe43378b960cdc90d8a39066e29042e58c1f19173b044e84c2f87b62bc260fc5cb066e2cec1388a410b06310c0708b3d1872159432b878507321dcc44b8c8b181f1b945ee4bcf8f161e045bdc66d23492dd620992530bed2dae1e9832e94830cbc51cc3d30b97172c51c833714822c9c760939c8b07160c9da4a41a716172e51c83370b962e2c84783d91491172e51c83370b962db458185bf16ee160c51ed2f514651b5e0e983fe8b971ca451c833726ea4ea484785cb0b0628f41dd826707ae2dac36b8c8b112238dc44490a516ea175c5208611146528f659485d714091b5e2e586d716ea175c8c38a3d148d2dd64d78c1f147b3bac2ea45cb947a303c2e58a3496d72b842eb89fa964f2ddc2e38b549603117c2c84a39866e17ac5c64a1180b211c44ffc033053517ae9c5832e866f17ac1e983368f5b1e2c8d3470782661c1a19bc5eb066e170c2ee85cf0f5a2dec5088ec116e11eb63d685eb066e170c2ee85cf13fe183c519c73f255927fe5808aff1d8227fa3d6c5eb0f5a160c5198ec10bb217745104a338bd60cdc3d683d30b06173c5b547ad8bd60cdc3d693b507a62dd23d6c5eb066e0f4c2e191ff16d117ae19b832f0bd628cc2b5860f1d3a1e143148a39164e06e45e78271081a2204468887d0f5a38e25e7c6291d3a2d0c32b8bcf060a0ff420987a111c2239443b87b5208e1c249248b1a979f18a41994b279d3a1e141ff840321ce104c182878b0f423c7c470840d114e2d0c5a0874925fd28e62b586291d3a2e5459381b914720c141fe84130f42238447288770f6a411c384924916b928e63148a38964f2e5474e83ff0806439c20983050f164b5c9be4a338bd6183c1978e9d066e1e1459381b9179e28cc61f8b310cae0e64138840d11024c7c7224bcf8c52183c5be93b908260ff41828a38964f18a43078e9d0f0a0ffc2018413060a1e8447088e3111e28e42068b431662195c2b28b7894732e5432b83329467183c2f28e9d0aca391a3d6c76d265d1c1e22785928bd70cbc19b85eb0b064da45c24583a752074c752933508063ac42c145eb865e3a7419b93b5166a31246198b8504e210343158657073242743c288e111c64c7c4604337a7160cbc2e783368bab09e41448034866f0cbc847833707b228e219bcf79065e1b8c2ee908f25aa28cc31483bb04ce322c2f58890865f03841978c4d167e309c62b86170e5a1e1c19b877f072e0e7c5c8840d111e23842ea8c450ac24bcc7b093768bab315c2afd04b0a17189484e433781c20cbc613878718ae2cfc3968c4d0c2e0cdc62285610a16))) (q (ReplayFast.packedGroup 6 0x2fb2a19c77f0ef216caa16c73f141e457a92dc54708aa1d8c63091888b8f50b42e38a7495371d0c8658c6124b52a5e84889f1878a508a2e3ca89154a177c2e985c713e22a5c54d943182b64172a17cdfd1be6348475983311bc950b61e98aa4a857227447254298de61a32a13c4e10c0950961bb8422a847487c78e90caa843090c216541f81fe146c77454178cae225c45194170cfd4936926870c9d7301645cc423b82aa3b0411d45f79d7217da87ac78521e95076032937b024e00d2a0dcc570e6a3032a0cc31d06220382784c21d012204447844f5980b63d629d5ced305694ace35b863ca42f0b9c8c1c2530561441e2778044a183024c1ba80ea864b147c21b847c84c70c9419082630e393a2609391829d03043490b4d678e324802642c6650e3d276e2a4888a93ab0a1c34849cd81ee01c24e5c66b206926f62a58c84935f1cc44ed498983a64aca4acc9590d9e170c36785c1133125664df83d312b126161ce91069257130438e48ff8d9e24ac47f85c30bb226124afc1c10c4d255e1cd840707d9254e380875292871274707492b91fe038c06f86410d9e03440338065137e266431585590a96359a48dc83707d523fe071806700ca018c3c588ff123625ac1e783d1126a24340da90c11d12421c215830105f21a2437a491b87a61b3c2ec895291ff1b3c47f896b0b9e255a47fc3d3002e4eac2f7401780ca018c011801702d605a412181b48d9f275436783d312bd1b3ea0d89bd00d201944a186cf0efe16d2367c9d5283224ac1ec88ff0d9e27343c1891a92872754a0c892b07b223fc36789cd0f061de448dced7280e0eec75d908f1396250c13389af12361cbc86584110c3e3a02367c989283626f44ea85d30d9d506e4ea85c7131150661eb89d4a82f4bfc1338305069d1b3e36789aea47f195439788e111c6239444988a10f6a48faa0ad03506324ca2a09c0b10a2129063948a40a5ff1ca497f4fcf8e523f3a811c61920454a163c49284801301740044e6b8d3e39ac897513b895e00fc0374807900e1ef40368005054d402e0c5913b09463a4446380110006402a08ec089023950460258ecaa60b1e14982540f8f0a223aa06c391071203aaa05c0571d52059aa04c28722b9501e14183ba88df015c237540582223cbaa01c2831d1550061b990d4a7ff1c9c3988c0ca7fb0d541a9838906514fee31487a0a467029491953f981ca039c3aa53f7a7520e529fac08f012a14429f9c091012a182a9f8c5b526ca16ca9f7c7770ef204c29f6c77924094fae232868aa7a34b7401a8145039e15dc9e8533f820202da5b0cb61267d4fa633393e788c61a2a47dc6930d1a199c23748f991f617642ee88f8a7cb1b043c053e38ac2161a9f0c6050c16401411480eaa7bf05f40da53dd8cd209fc34653dba4c60ca29ecc21d1da942f61028201024242f29ebc05702d1470e9a291c318854bde6bc92f700694f5601a81cf26f54f4e2ba844ca7a305ec098528f852a4a3a9e7c307067d4f3655d85d9157d4f2e02a82968f5b15ac3d653c988ca144a1f7c30503720fba896c463225923363c588cca78f02440498402a78b4f14611861917e54f1630b861d180549f693e8320a7873b541004b99812a2e629e0c22f07fd4ef6312908ca777199c230868aa76b1b2c6b98e7c9f5707447d553ad9ae64eb29d4c36d06e61c7a9d2cd5f20a54e8e1b68320a4971994346924b273b016434551018efa095c880538b844a049c0bf501b844e3b525cfc02f20352e6621e8034972f2e5c5cc85d3173d2e5e2e78b96a6fb10342038b0a9f73101c7dc537786ee0ca2949d29316094dd6384830aa6e70194115812b24ea06129b8c1610b221dfc1de536f81a64dc2910c78924414da69de860aa6cf0dfc3ac53658a72123a9aec59f02394d6e2048f32a64f1354284531f89c2414a6f8c3e713ed37be65a8def093a37c297bc57b03a24bdc97ccbed0c154bde302860709ca074474352f381d64bc631b81cd0c0d4b8656a92d795ca1734578528f9c9a492494752d5a4921e02968c73906854ab621d9248943f287c9b94b978bb22e5a94fc12b0f014a4e5a5830717294a3e0a583bc927b24f434652798d1a1df43338669077e49c60a58034a4a72c542e78b12a49719943918f430d1949261d083a30069486e58d8b3b0b9a2cba90bc52f0aa547f61be82b2a3df47bc50eca1d0bba2f028f7c5d70b9e288a8f5c1fb03fa06da8e1c62b1865361e0bf85b69417282c9df8d871845469e0e8860a847718e432081cd047607fa8d2ce33006a05342c6423182fa08c28c3c0b10a1d450e0a983c0a1cf1cc4818c7892061430e5218631147d00060308000996f07343054c9d996e0b8c16f82cd1939418609181250f01090612092709ec3151c7b0504d8c264a4a7f0c0a504013eae2bd86069ec31cc483e4c798de22d72013c66506321c7c3918537012a3cec7b0877918f2009c18c86650e461c7c29b8f3b1ec21de404a80b1244e24c426b835325ba39a48a186891f031564289402786321994391871f0a6e3cec04a84e3004e08dc20081cb01d60e241a881fb085908de20f823698f33cec0e991ef080231e43e24f79839610027b0c09508060ff40e581d3083e03ac01384e3084e24c279dc0a507220d4276cc73f1d55392e206935c9c8b158430889c49ae71e2c3644c31a04e) (q (ReplayFast.packedGroup 6 0x251601086ed12a923d6010892d11e9203e07f880e926f25144a39438925b41d401088ed136a26cc49b86ef125924de371802087b7036c06c842313850086010893712de0f6ca974021804224444bd89bba0ea23b249bc9b3136254721edc02112220e341ed89368043247c4d389bb123227244ec802101ba0254047802d00320244884899d091a15142b58ec120ba162c49184712a0227b42628d7d1a4612f40f48ccf0356365a884c0cf1f6d21ee262872b10f617d24ddc9bb13b217344ce4ccd8f0a4422010cccd136a0082893c0950126449a8bbc7790efa1b1a4dad075011e024c4da88ec93431cbc39389df2a0227b2010c9a1199a1b4c010806b12de1e244b38923081e270c20980dd01b6036404a808f012600ac04889d90c3645dc18082b9124a0d447c886091a124d644e451779386104c06d80d9012a024c048838d12a2467c3998f1f0efe1894314951ea1df1b4c2549176999b0084171893693c306ec0df8ef8804354a436990ef13c20084331950101ba036c06c8093005602449bc8ccd233e4e3c79c40218cc6540406e80db01b2008406788ed294a52243aa86ca93c354a487789e1011e024c9228fdd050e0d4a922c0cf003201fc17886d301260244476943f080543bea94950101b6036404980912a56104ca96924520ea54bc8cf877f072e34244f6896f12a2279c90f865d0f12103498588e121de23042f69526aa5f023c0498350a48b023c47692450be527864f089e6aa5b54aca94950101ba036c06c8093005602443698663199a0ac48cf938f8ef24e3a666c0db01b2024c04891d3233d278606d95292a0203743ac802b0572333434d89e0aa57023c049937906a223b2a94c9df0dca2672a93d3f31391474e3bc91d28cf7338433d8cea9fbb033c7ee49e181b603743ab80db00560ae404a8ca50126326c65586970e422782a92c09501261c8a64dcc9b0e1232aaa91c0950122182406e952181b202540488f90aa3b54744ef551f8c1a27224e1c08f01264de44e188ecaa3b24dc375899ca0eb024c04890749edf233c7b7911a999b333434c8ca2aa3700cc01883a8aa33198c36386d10de6514aa8bc283228554560a4817b036545ce232917320ad544e01885792a23182ca2e8604aa1f2a6430b8aa4aa1b144c287844f098234fa326c7930c8a1934755550b8486055484d5509aa0e0c549d75507806a07649bd550588be135428855038cca00c418c83a7206a3e5c201853703b2138aa80c093012a3e5a912c46b244953fe18c919529fb0d4ca7dc105016953e6334827f20ad53de141834ea4b71b9492d54f5882253ce30d888ea9e3083c77854ef8f8e06b2a76c64b041e08e2a75c37f0e3d53a652585491461539e3129050a9cb1b4437a54e38c0639d2570c5d915c153861378a5ea9bf1cd427f8d6d0d053bbe777867ca9bb3dc403954db8caa43da977c72925dd536655281411845535e61392131899534e2e994d2a9ab2f5c9098bc2a9a7176460e54d1942609c4526413d953204f453c54cf848606daa66c7351a85532e527813d1725532624585b6a98f105c20590eca98b422478e915ea98719ac38f54c186320c7c14d54bf871e0d52a5ec381282d52eea5b86d0a9730dec77082b104ba0eeaa5bc37b223952d68308034a96715b42c694b18c16528e8d48604a79f10249e754a1a942174ca5154af8e0213142748e08a95b0c5420154ab8e7643fa7d8c01d1f6152a602780baa94f0f4c50654a5850e1a32a51c58b1469500629e9400a943174c50f856b146947ce26c91f2a93f14f429a900ea78308a49e052318dbe48c299fd46705a63d32023c047267d527602b858aa937105c1ce83ea92b715944ad54838a7a520aa4cc121024a181aa4bc6d50e863aaa8fac52723e937061bc83289b3f0c140dc83e708022e8a16fcdc105be0b641668d9e9b83525c15f82d11b81525e6d482c51b45425e3149096a31311548c454958f0e187c4474fbd8eaa3ef43ab4e6b8a4e39aaa47cceb19c633b4293824d1cd710c424c8e6a95e72bcca47549395ea2b0c1388ab8a92309ac1368b9095e71bbc37186dd15e54cee025933aa91f523c56a86e515e9523e3789162a91b1ccc83e548b8e122652a44c0eb00560ac2a33c03d28cd521e1708074a90b00f4037548386fe1d52a40c2c7100d11e6030847910ad51fe0178164a8fb00b4238547ba0c20592a3cd0e9064151de11383f91f3151d629a911ea8e71ac415954718bca0772a37c821070951b61988359070951ae3449440a8d343a47594f4d9e9a0e12a33c2d300d92c5e399872f162d51960958184898714ac261546389821812a30c09d140d516600d9458a8bf0e741f6545d8452076a681c08b0112340a407c24f065a203aa2dcce719c23c0c6725459806211c2a2bc3cb19c5352e019803107523a7a423c3c51a951f2642387c8a8ab2a243148a869e633e5400d8f30a8a7096c1ba82b080f7047c03d817ea35f3a4c10091aea8a314cc2218494a89f044c175807ea89b002c23f944b801a004c1504fcd893e3f32a24c43d17d950a63319428a88f0e341a747459f3a0be2316c7450c5a1e72a22c37d056d510e303860b0a6a10f411b937aa87350e4592544180b20a7aa1fc77d0d1950f615680eaa877492401a8147077950e63768b10a86f19b424486cca86b1dec303860b0896) (ReplayFast.packedGroup 6 0x464294fc18502524a7aabcc05b11b2215c66d820921523372abbc11319e200f435b8cf50976166c34a87b71e02514467186c30d6e33dca42c75b19e95146127836105820a9a92fc11319e203541e48ce324be514415c525f8792338c06a925f19da55dc15c525f821e337c0858c6d0316082c045805b022633c407684a32016167ca428cf30f6e1eec42b925f06ca554c67455778066035c24754518a2e146428d8cef19da33cc2d09450aaeb061c0c5957382fe336aab8c359065a4cfaa00c5950b3e5002803c219042a083c66d8cdd19be401caa58c6caadf2124ab6ce3b1c6233b434a86b1090655ae2548cf4aad316a46795567845e1c64ab2c60b0c85558e3808328aac312ac56447df8022004c0bb87df054d557e42788511d223bb40bb800f801e0a9aa04c2bb021a3f14a04555d80965022aadc2bb1cda01fc670801f2ab20afc67155598d6e42b4247555780c6042c07555518c7633caaa3c20d06ba215a7b8c4a905c611fc7b88074a4bf022c1b18f16a32319046794f6986b60d846738f6919c942d629886409f9b3a7c85a4741893e03f4119843700c2145c04680630e82339ca39955110b63c5c106820f041608246748cf319b6337404885170ebe33dc3e290b30e0213342f2820524bd1d0607e85171fd643143a0820b0412336c66e8fcd10d23c4c192859521511d06aa38cf31fd6431407e843700c2145c046919108fe212c78988591e2e13241ab87010e8233dcaaac53d0ea946462a084c11fd61434862810b05ee1a54736807f1592338400e82bf2322338aaa3cfeb218a03f428b864b0a9e21a47899546aaa33c4caa8954719e5554e73c8cf6aaa3145c1c084371e2611fc34a82330ebe33dc73c842ca8e70d5c1ac835b06be33946718cf704b60bbca39554f830e08e2aa6c47f0d3633d2aa5c49f19ce03fc169803d00e21edc424881b19ee552629e853719e633bcaa3c597064955161968ce4aa870b6ca9fc03d202d50060c28cda956b33946708ce7069a0cb455a4ab384b6099c06b8109021a042c673834d15652ad616a8ab49567096c672832d19e2337c3278033091e1adc67a82d515654bae3e292eaa27f094c17382b29cab1cec72a8cdb0792338c177873b1caa336c1e48ce302120f1c674837b2279441e1e48ce29cab06a48838cf11caa006c7ca510783522f3489f8ce6a20b3d8c6719421291d2f363af8cf6908b1d7c67847158b2e33ca2cdc0f900e101160848063220a33ac21887610b36339c02585e30cf63384675843108ee1b4c010849f0a320dcca008cf30b2e11f44258845220e011467784ed0a6e1c547c2868f0b6e2f32882c021009a166c21b8cef0bc614dca9f459b8b36178e3ad8cf68b37042424f85190bc611fc23e869b0b2a166c2cb8ce319b633cc1be821f035214f488245e38042178ca9fd53f2a831d84673553f8212018c1b990d71f0a54f66748873878e336a2f1c84f10e6042424f853d19e6165c323876119ce1e3c2f181871dfe0bac67183c52a771094674513da27a01fa974c2eb25d201faa9cc2e300e554de34b87090b2e3d9aa9ac433131a33aa8b4c08b22d154ce7cf95318eba33d215ec2c9057a0b1c67a8ce118da1d7c7cf8cf0aa5b03fc1b482c72a57128c8fa552999d6130e28084c2aa4f086c1098cf30c063372a8fc3c919b554763b08cf0a9430f2c66d4e898466082c1048cdb19ba08147445489848e05faa1fcce90852337aa1cc2d319c1206e3af8ce688f308ac23c817f0036127c2538cf11caa31b223cc089045601942538c6d0352337c24f8499094a08246788ceb19ea04347cf8e5b0a5e3fac85c8ce105760bbc6738ce5065a338c1ad80fb103a202423c881aa84339bca04c2bf19c14e3e3cd8ce8a6b300843ad875d19e2339c1b888c8a6171a7c2188527090949162d491ef8f3633ca353c6ad0d4d442672d9158a1d702941024fc982aa422a505ca0b146b47bc43585df0bb228d26bec5d9294134e6361837d0a7642147e445a780aa059a2d0c5a10b4e3b4a684cd09056d06560d181949a131d441814c9582fa06ca4e1c9c31a7213cc67849c389ea13bc677499f803e123a0b5c04f02d5265616580749327015c0b5498f82f204c24c6c04d00fd260e29488d892ff10f4239497b909a0024008847c92e325c46d182e3192925c616b82d919512516201822707f924ee880829885870b0c1678c98926f18fca9180ea925b04b40ed49278f12355a48bc735111d24562518497198d244e6ff83c71ad123d62b5931c8ddf05844b9402192f6540401086ef0dda2652377d5010dde3424489891511ea00843c186d30dda1b744968937122e25c483a894512ce10344688871124e264a48bc6d300421bb436e893b04ce245447a878308120c1c46288bf106a222440b93cf07021d74387876f21d60fc420981c12842245a49dd15d132524de3088982925b0084376893a924f198c48b868b1306113c2b081410b0d244e377898f125a23d44b39501132a24544a3897f098a24ec01089370bca1e0c4898927117e218c48b8c191319249e4cf89168ddf0084369898f0dde1b7449394091325263e3768020930f0a2ca144915aa46261a489c915081e244a48ac915082224e24c3c987004107de206809d028207da4c3c6ed130d25ee01086e300421bb44c74913881a244a4a3c46527e9))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc1738cdf19ea33843ae8cf7096a339412d8e3b19da01842cc8ce91f260cac191871919de023428f95468b33081c1158227045e336c08c917919e50c263db82e5061231b225ac359065a2072184c17505de33d41758ce701ce034c3b0919085cb05d41728cf505da0ba46738ce101ee519a172c1751be212d467382e519c200f4184919b00e6337c254821f19da336c361811d19ed12d607b84bd290d0c26036807301f212d42548cf1035f33ac72f8cec82eb05d489e8c6c82eb05d410f8cdf033a06bc0ba821f19be03d41128cdd045633a46f880d301ca01b43db87bf1e4e208415894530496094c6728ce123960c247ea8ce6835f039401e918319c105d66f88cdb035e05d467b42218d6e0aca0d7c7f501a6007403f8cdb18da08846368cdb0466062c0d785988443063c3fa8cdf044233a410e8cdd1be2097412d8ce5080a0f9c11f89f6a27b034c072913c9be30aec07282b1003a034c03f8df0aa7b149c67b51ef99b608ac11691ee9be331b407282b104a6552269cc22d045e54f23fac0e505611666636820704a6338401e95431a7233a4110822b044e08bc66f8cdb023233cc07a859900da1fd40bb4d3998da094caa1825b19ca09742098d3919be087466e84051be134e612d8ce506c6104c63682532a86022c670803d00b6081c07a8ee71a7233cc116953c9a73149469c8cecaa87338416d82d319ea550c67352eb843e068466f4e8f833a337a46cc59f0905047615d958d0442337c08e818b2b2e31b208ec22719ba0224acb8c6d1d1e047446c92eaab2f0bbc1759595ab1233d208ec22f19e614a41138cdd0112081c07380e518da03d4747935d023a33b2747c35f1d1e565a0bac0d301ca0ac4a2982b704a63394670808b06ca563446c817518d9550e06986b11fb243cc1a954dd98da0b84674835d01ea497c670803d267e0cac1968ce504b638ec718832319da1a5438c901719dd47be8f78ce8a6df0d141ca52eb84a6338292fc2331dbe10b2747c0e701a6039406f86d318da02fc1b2836b06be33946748ce704b63a3c1158227045e337c66d811919e6062c76f8ce1007a0b6c03687b70fb60ae4463917b0b2a33b40d686bd0fb233ac347867b096a289208ec089023a1f2c2ca803f0fb233aa855c069004203ac1b8958893071a5c25494dd09052366110822f19be260c6794175855642aa012c25b19ca022c1298ce10556336caca837b0b3e33cc117859504961a5403590b519ee149c012925f19de05d467890bf0226337c67382d311b1497e12d825d06f608bc9b78603233d00966708cdb0b3e33cc125802b004a0074075852f0a6a33c467781750f4f01fc6364175886e018401e8f5d0f5e212c0ba87a6a16b096c672825319c200ac01290b50d861ee49758ceca16b096c672825319c21654019802b004a550c676859f19e614f43e2822f24be088c85a8114ab2b096c672825319c21654019802b004a0d9467b93730f8a33cc2cf8ced0d86550e29d8494a6e70d9467b835919ce1ee492f50198952032c05f835700ce008421b90190d2a511471882b90ea20aec672802f19c20d6401e8ce700e21edc424847d0b2a4adc66d859f24be1f1467952b78456061280cc0bf2032339c76f954319c140662548437019611fc42987c1017e00841ac9019290e339401b825b1c621b0435d818f19b6448c9b992b6a89f0084aca8ce5017e0d5c36981131ec62324298852b19da33dc6778697289e31b4a298edf057654fc670559586b20d946738cf7022614c47b1544f85d6396c1b78cf52b360acca27804b19c219ec32f9594ab3733d412f825319c219ec347959585b21e3c57a41a99f3e06a2aa5d0f12a930b5c6704f85821e3e122f1c5e3007a12ec2cd87b710925522a76c0f929d9472615d82ef05da0ba43588c6d19ce33848e48ced2a965652a76c19d29d956561be8756a39300f435885410a7618f4aca8ceb0e0212bc2cd87b71e4e210c8588ce5239233bc4e1851708661322accc75b0ebe565e67a82ed19cd56561be853b0ea5564e1779558a2130bac40d4f958ec233d20d4c2ef221101167ca804519d204241e381a8ab233f14670558f8b2a1902ac0c79b19ed395eac08e56ab1b0f1c674558b8d2a1d62ac4c75d19cd561e3ad8cf0ab0b0f146745581803e01fa72ac3c519c501160848e5500fe0dec110810900c60bac1778ce719ea0084ac080eb19da560c298804519e139561bd822100c6006472a82eb05de339c67a958119da011467894052b071d7467b4e55803a0dec159958319ea1ac472a8cf6ab070dec00e82b3009a33ac0258ce10da6560433d82d90cbe33b424d8aceab03018c084822100420dec075852d19e214ec2f1557f896a3f06247843b19d53d56010869b0d3233b47aa8cf69f2b042467183c90353336c7ca81a91f8155f6671957b879633a2abcccf701aa14742948cf12aef39c46795541869a0cb41698aaea323156467847b98d6233d406b80d301aa033c3dc8c6d021a555c3fed54119e11ee612782670d8633b43588cf50d2a03b406b803d09520b6c03890170f6e1ee46778f2723221ff4673832d216209d4380867b0ec210f4678850109c946460898cf12322146428e8ced0d8633da8c8c10f19be044c67880ed01ae034c01e8695011655dc67690130b2a55e41b28cf70d761b0494f8cdb0b3e) (q (ReplayFast.packedGroup 6 0xa41ab802301fa0d8c677853301d6030c017835f19ce0e4c1584363898203140618357005e0ae485d900e818b030c1ab8117004600a401780fd018a33dc1b5836506be33a46728ce724163ac41fc83e3068a337467082b105760bb41c782eb19ea03ac636944f007a33c425d85e30b3633b43db85390a661f8c679911b19dd03160618357005e0ae4062853b19da14dc67784370a7a33cc2988cf10186032c08b80310036008c01486950d6233d4250847f10961f941b183e325ba446c2bb812f19b90d8e1ab802f01fa0ca46728363084633a2062c0c306ae008c014802f01fa03ac062832919ca0d6467387530f721aee76f8ce0818b00a41ab8023018600c400d92dd018a1d642bbc6bb27c9031601883e301860d5c08b80fd025615ec097857719b613ac66e8cef0eb21a543618ced1ede5542061c35719c60da467b80c30eaa338c1b08ce506ce33a406283f9006200a4011801b25ba030c1b48cf7005e03f438b87a919e61f9c2bb923b0b5604c23f3d5670af6190a3d4cce306c233941b48cf70e3233bc380836719d203141fc8cdd07c60d6c67380290186008c86b8cdf1e5e33c406580c7022e00c432585f122361fac42e8841099a18cc21b859526be33b2062cce306b6339c07e802906ae030c1b38ce9004603ac1b08ce5005e0e4475940c399c60d9c674835701fa108c1b48cf70a6e33bc29d8ced086e14f467980231e5e33c41b08ce506b6339c1b38ce90196031406181170062006c01483e325ba0fe466e85f122361f9c3f58f1310ba13348d0870119d646ec670824d0f5200f46368feb093e5532797c36919ee03f42988f6884bf3cbc2d08cf304be096c019801d091e33dc67280d70a6633bc39287091ee231b4177807e9ee3191c25c8bda9e5f00cc2484f298a3a149c2918cf119da33bc04a88c89e2b0aec07e82ed19ea008478a83931ec53c5629d85e319d93bd628e836b1e2d3a0607c82cb1cd7068c7be42e586da0b924e6c2c7139937c629d80fd06e6555c00c8021119633d238ac02119e91296671824d19da44bc405880510a6129438a82070eb733c4a47875f0eb6339c7f58cf4894b149c1b4869f00be4c2c242848319d6003402684a519e6081c24f8cf0894b011466f820f1e2e03b407d807f19ce0bdc2528cf48353044c17b820719e603f40318fdd1a7233dc7f58ceb1f3e33840d48ce3049a37c467688c906e24e3a6f8d4091cd534e61b98f2e956b0bdc17586ca80df149c0308365011601bc10d830d19d125f667a85e319c101be25180f90a4e01841b2808b10ae1edc4be806f0d3e338c8788ce1007a552c038406f81160d94293806101f21f5442988570f6e128c07e806e92fb018407c87d510a6215c3db84a301fa1a54037c8c311b2120c0038cdb0b2a01bc0c1c1870305106607c8061008a3fac66f8ceb041e125c78a430d81f2109466f820f1dea53b2185c36f05da0e54195873b1bc611dc29a821f19de3d744258f0510b20c2c35a897d19ca0d9438488d30f5e0c341f18419038633a466e8601297525f629a8cef1eba214c3e084a301f20d14670803d15690c2e87982b304973394125836526e9087e07c80fd0d2a087c63684a312fa338c1b782ed21e243cc88182b3072a3384672853d0a6a092c195803d19ee33bc1b28709061620443dd8ab585ae01c24bec6950a3203e403080fd0d3e33dc29e83730ea639e43808ce910ce3d940758ce5012209447948cdc90cf0194a8f421f81fa011417b8cdf1fba1d0467785351ec6555c67183730d3e33da103c10d1ce1047608e843b0886087c67a82070613007c4658ce728e6011466f80fb088633bc046843b19d600c407e8cf10a1a270c28b864f0956153c4be886710ae082c66d85a90309087e08e8443087633ac10f850d138633c4256804519be193c5da421f823a10ec22182078a223a0208ec53900c603f49b2811d19c61b0c35b8cf719ea00843ad8cf1021a50f467a802100c603f40868e5b1f8a43047b1865f0cf62ad208ec539091a16a4a8f40fd823a338c4fb8cf101fa146c679822f19d208b4a5040fd81fa33a41158df119b503f64fb8cf101f2087c07e8cdf023a338c02f820706ce03343fc8d3919b608b4679864b25d608e210fc11d19c6022466e8225044e55ec66d40fd823a338c10f951e81f303e407e83089ea30b2c89a4df1823a441a69cc11d28ad1fd67378ce0870b33dc677844323390b961a28fe482eb43a4194411d823a05d466f8045043e06446364175823a05d411982e518da0bac0c68cdb045610b2172c19d023b05d41c28ce705d631b408e8d3905ca33a467987bd0ff21fd466f94ed19e227de07380d30ab11fd610f8872870b0e142ccc0fb01ee0c2666f804518d9047618487db02ea081c11582270b32336c08c8ced023a05dc67b90b521750e1618487db070a207c3dd82e518da27dc3fa8cec93ef01141c0859908591fd60ba87f50d8633dc08e91ee8feb039c07282b90066123a1c2c38102ea37c43fa838519da27dc67083030d6e38c467283591ea127de12982e9103b42ec3a8d58319e90e163fa8c6d05ca1eec02d83090fb605d46f8820701ca1664674835d070a2074174875119ea1a5469c8cf30a4a3c5c0068f70903b0e040ba8ce106060cb41e38ce519b638c411686b12b0233ca3fac3090fb605d46f880e5008a) (ReplayFast.packedGroup 6 0x3e1440d40c58b3a33dc3f080c4865316a472840c5824e337410481c707d233b40188fc7018a338c02f812719ba02240618029004603f40e380eb01da03343f483e919da0f94677859d19ee0ca43f18ce9025604a408b803122d2339421183e303921794275871b0f024d642d68cf50d6612521f4c59d19ee0ca4014802301fa071c07580ed0fc633a40628ce300be049c66e80890186045c34f852708f2337c10480cd07d2002c15087e919e6004c24286311f4a072223cc0ed008a42fc24f91f518d90f962ce8cf70a4600a401180fd038e03ac07687e319d20314671805f024e337404481290186045c23c8ced07ca3a8c2118cf307c6085477e911a87cb167467b8523098200a401180fd038e03ac07687e319d20314671812719ba04ac061811707ca559467944798b3a33dc0628ce30d3e11e22cec1c70eae03f4093812902561f8c674859d0bfe33bc34a86b908f233b22ffc719233d16760e3875488f30ca4014802301fa071c07580ed0fc633a40628ce3024e337406181170a3e0f9467983e90412337c02290bf093e44d463643e980be02243e9944d1dda11e21f2c05f0112085406687e908460f8c88d4329805203f40e380c519c60ca467b82bd19ce555c3fe4329825204ac0e38029018a338c3f58cf50d4e1d5a0e3c7e319d20314671805f024e337404480c3022e00a462d80d70a2a2ba41948ce50e0a210467685ff19ee3e6c29e853719e233cc67782150be2127c21b80cd1e2e1f543f48f1310ba446c0e38eb1064a133426383e507d21a742ce48418e0a0aec0628ce315d20ca4672851501ae017c0938cdd0112030c29c85330a7633cc6778cf7042a17c43ea885d11aa54d43fec2cb18d91c160628ce315d20ca4672851500be049c66e80890256030c3828ced0a7214cc29d8cf30c1a33bc67b82150be21c243ea884110ba2bac3fe906317060f4c62447059ede33c40628ce315d20ca467282510a2a017c0938cdd0112030c08b8c5b1ee233dc29e853719e633bc10a85f1093e10dc0668f170faa0a843f48f1310ba1a7488d81c7064a133426383e507d216762ce87051ed53dc61288515024e3374061912f0d3e202c8b48853042a3ac467984370a6a33ba7b7cae90652339428a80d70fc633a40628ce3024e337406180290a5a3e6c2978ced19ee33cc34f821522d12ba63f18ce9018a338c093812b01f21f9c6788cf70a5e14ac30685ff15d231b407b80f519ce3da62128cde95d3337407c8cf10a5633bc2978cf30be214b467b804519be03ec6738ae903521b2a574c04519be03ec6738ce301f233c42968ced0d3e2ba417884a519c117fe15e8ce70596508463643298a2a0314671812719ba030c1948215041233cc66f853d0a7214bc0228cf719da33c4636869f093e3d42194c5150fc633a40628ce300be049c66e8089018603343e98f170faa1fa47768f1310ba17fc67b83290a6614ac6768cf10d3e3ac4009912f057a109c6734eb18a2a127c23f4329824e337404480c30a2a0314671805f019a1fa43ea885d0bfe33dc78b8f130fa63bb43f18ce9022e00bc677884106520f8c88d8cf30a7233b434f843708f211fa420ccef19ee145404480c300be1f5442e8f171e261c0482987fd0be233cc29c852f19da33c434f843708fe151c26447fd8a2a00c400d84cd099610cc276847119d517fe28a8117005e14ec29e853719da33cc67785f1223610dc2ff47eb81fa0b241678ce72aae31b23f3c023005203f407680f901d614c467847e581fa19023f1c0c51ca91f860948127006214a428e852719e633c46768ea31ca11ee61ff832886d7149c15d910918da206c25182ed0f561a5c67a40c5825604a401782b9018a33b41b1c6bd0d8a1e02062c12b025200bc15c857719ee1a54158812719ba030c23b80c506ca31b43dc8363042a33cc29a852f19de33c41b5881a8f73149c08b802f01f203dc6788ce70a5614bc1768cef19e633d421b85f1095211fca9b884b19ca1f9442c911b0bff13341f1956286c715dc1b28c6d19ee149c03082bb0d2a02240d1836286cb33dc23b8ab505de5652062c12b025200bc15c857719ee0ac4011802901fa03ac0628c6d2212043467840c58052008c07e80eb01da04ac094802f057215dc67b852700c20ac415d8695024e337404480c3034603141b1c7ab1dce12a401e8cf505d23382062c029004603f40758215041233cc66f90bf21aa206a061c02f06ae030c1b28cf70572031466d8129025615da062c02906ae008c07e80c506ca33dc01780c305721d2c07586b119ea0ac41b18ced018e045c2ff87b918da063c321c0fd22f6190c0bb47b985d61ea608687fc8c87563c67945ff80520d5c01180fd018a0d9467b802f01860ae43a580eb0d6233d415882bb0d2a0d8c67680cb017e00c400d87e11d22214c3de8759094211fc46c8483000e10dc2188cf30b2a01c46778ceb0c8631b42ff860320b211c490b915c8eb333c485f8113021a337c6738c6d031612a4a43436586c6030c05f8357005e1cec1af8ce706ca33bc1b5cced05720ac476f869505762ad41768ce118da54fc67a436586be339c1b28ce506d633a439d836319da03140618357005200bc07e82b905623b7c15d8ab505da33846368cf52272513c80e93ef19e20e4c2f18fe286c7030c3ac836319ed1d6601790ba86c7))) (q (ReplayFast.packedGroup 6 0x6020e4c0fd01da03e467880210b32339c69c8cf7119203ac676852b023210dc67741319e4e1cec07e837b03923394384813119da1adc8928ce12162339c17682b30056097c4648cf08393148c0e48ce705da514a0e4c0930b3238c41bd80671092023407e86950d6e1aac35a8ced00c210dc242885708fe165494f8cdb119e082c6798cdf093e3dd467841319e4e1c2409890b119c20ba477041318a46210c21b87090992234c20988490da6339c098869508fe121431885470e621da42ad87a082630bb43e7412f9daa337208cc4a9215d03360898d388047030c06280fd00460dcc7bb40c5800200ac00c802d012a00846778cf50a3e33b435791288187019c883402399be339c1e48ce3018631b4011818b0182032ca6e925f19ea3384358933f1c625512061ccdf18da0f24671851501864664677851f19da1b0c7d640c381fa008c08c8cdd1f4a032428a8641238e16542f28f4b118d008e1be837f2af900060e48ced0262337400085250a3e33cc8cc8cee8003031466d9107019a33cc000837519ca0df467b808b01860dbc6738599018a336c02e837b19d2085c3ea885d025e03a408b80fd0046337c7d48364825f04c466e81c919da179430188d319dd008e000837519ca022c061836f19ce16640628cdb00ba0dec67482170faa21741be8cf701d20334679813119ba072467680230b2a18ec73a8cef0bca234a011c00106de339c2cc80c519b60dec674821706ea3394045837d19ee03540668cf3026233740618117109a061c731881b03a23964678400182623374097812d005e1a741f28001019a33cc1b581c919da031466d802f0bfe31b480584a319be008c34a848310a61f0415881c919da128c0628cdb05761ace0c78074804717fc63681c919da008c014802f05660aec40d90f105da25f486a43e5818a336c0b9800102623374097812d005e0f9463685ff0d3b33dc2bb82b88bff00bc88482b087cb072467680c519b6165400080cd19e60dac061802f0bfe0f941058217287d190e29e82228c7714d4a7145ff819a33cc0988cdd01fa023467785350c0618ea1f2c05d0faa1f2c429800705721a544614001819a33cc1b5813119ba072467680c519b601740618031004600a401780fd19e23dd42978cdf01d6082c0868c6d031600042ca863b0bca180c677808d086e1f3442b87cb10b21edc01f803d098e1d646758ce109da3ff467a4001819a33cc0988cdd039233b40628cdb0186045c4268001011a12746778ceb0c06394a1b5c023005203f407680f901d614bc67840cd82623374097812d039233b40628cdb005e167c1f28ce3019a0dec15c82b10aee0aec67b836b0b32339c76f82ed05d6338467a8c6d007a063c4c1436b82623374066802f07ca338c1bd82b9025e04b42bb901d19ca022c67b86950562031466d8219039233b42cf805d0186045c011884d0faa0dac4298cf1119e33bc0c68f0919bd1676a9d8cde86cb063442642bd8d3e0af4005c00b28961212098c0c519b6441c0628cdb02620decac64131826200bc15c4131805e03341bd82b10bfe339c0dc80cd06f616740628cdb042202240e48ced00ba030c3218cf702620d9429382e918da215c67087b7031e519a321c69d19e206e4066837b0b3a031466d8211039233b408b8023005203f43588531280a33d40758cdf0eb204343db8c6d0fb6062c321469d8bfe339c0dc80cd06f616740628cdb042202240e48ced01860dac67b86b11f2917fe0dc80cd06f616740628cdb042202240e48ced018600bc2ff8cf11e723b7c1b582eb19c233dc78a8c6c8bff06e4066837b0b3a02240e48ced018a336c0618023005203f40898fd31a7203ac67981310a2a4d740d48425032d16760e480c5005e16643f38ce702620bb479c4131a7de45dc363877b026107260e480cd819a33a20e4c1c907ca338c35b8cf50d8633dc07e935888f314b467843e9ab3233da1f3d01d19b90f96062951e86c733a485c8ce4839300c40e4848e84271d7caa941c9818a336c01780e90572441a0e3c5992276521c67592b319e9033643980c5818a033467b837d19c60dfcac240cd818a03340c1cce706de338c095c3712b0903360958129005e060c67180cd19da071c1b182b4838f0334676818319c603140748031055a123a066c117024e3374062818319c60dec674837519ca0f9c10985990112030c0e38c6d00b6149c06687e9039217941c0875f0f3633c42168e5919e5071e062818319c60dec02293828307031406a801b03060aec16387a68307166410980c501d2049c66e8089018600c40e38cf30a52060c63683e519da3f1c2cc916919ca0ddcac243e58b321a7c89b8ce10ebe54cc67841838426017c0938cdd0112030c78b8f130fa63bb407e83e519da1a7c8978013000a1214773859503050f96109812719ba022406180c501d204ac094803107ca38b425e8cf487cb3c1c7ac8695065300fc7e041c78062071c28e852719e20ca467641c780be166410980c5024e3374044812b0252030c01887d31dda561407480d506ee3394128912f038e33b2109c0c501d203540938cdd025604a4018802300520854104821319e6337c67487c5008a435c1bd8cf718da339c67181c719da54b48c841c781fa42ac2d48cf51d1a1252062c029004603f40e380eb018a337c85f859d19ee) (q (ReplayFast.packedGroup 6 0x17467b8df119ce002467a805f0106547202ec05f001233d402e86950d321a5c6718ced023a338489f80d5018d04760048cf500ba1a5c676869919c61a5402f811d01aa2acc159411d801233d402f805d0d2a1a5c676869919c6031e03f90ad133d020e0868e5680bb020c678800919ea0174676805f1cb633ac24d805f1cb604340048cf51f8a338433d82d9159e197c568405d80ba14b467880838012521202ec00919ea008407e808319c60174673810b1ec5020e0048cf52b12002467a802101fa04acaab405f8022339c085805f01f233c472e82bb0022339c1788ce105d603f40048cf50042018c02f80f919e203342528cf680bf004467382eb19c6042c0048cf50042011466f8063000203f404195570a2a017c0638f2f06d20d9c1b08cf119ee33a46728df10fce14f47aa8ced19de33cc25084370c9611fc4278885280218cc2f883e680bf002467a802101fa004467380832aae14541758ce30576011466f806300be33dc0668df10a7a33c46768cf309421a6c107944c80bf002467a802101fa004467380832aae14541758ce300be0bc467082bb008a337c34c9131100a047478b820f19e614bc29c875a823b33d467186990e7602344c88cef0a661b2a041c01119ce0bac67182bb001233d40228cdf06ae0dcc1b8836d19ee33a46728699041a45a428e8529064a33c202ec0092a6100460088cf1021a002467a875d1b0a33da008cf950013047466d82d1035233c407c804519be047466d820b00ba020c6739473040e33dc0048ced0d5e4674842801f061233bc0408cf321c2192c3f9954e8013011466f811d19b6063408e8cdb008a337c0d48cf10012167c6798595040e33dc3a08cef0a6e1f92004c04519be047466d81a919e203e40418ce728e614641058009083225ec8c08497002233ac242898d0d2a035415b91068833020c6739473023a336c0d48cf10a32011466f820b01f200241038cf70e8233bc29b808b001a339424283790e32562a103c08319ce06a44224083808a047408581b1010506a638d811d19b606a410382d185de441a103c11d021a01fc00f95590d3906a6a3985990da6072467b811d19b6011466f818d040e33cc294820b19da1c542cf801d009a0024675930b0862338c24282ef0d2a0ad208ec6d3023a33c40e48cf7021a081c67984191f3e33840228cdf00c603f40d086490fd614b40d48ce705a21fa43fd8821096a33943cd90b919d11fae0228cdf0fc60474678820719e619240d086d3039233dc29484190b2a33b438a804d19d644cc42787f90e361fa62cc82388e2b1b4c0e48cf71f3e3384086807f05760bbc2524419808a337c1078325840e33ca08ec7e3008a337c08e820f19e616a467687411d1233ba08ec7e301fa047467382f71fd6042c7ee83250fce106467b8cf30a6a16a488287f4864b011466f8cef0e820c946764419823a339c7f58ceb05ee3f7438a80fd0fce33dc20c88cb088655642558acd2aba338a20cc51b023a339c7f58ceb0e2a33b424b87430e8e262c20c47e78a6e0dccaab47e3800203f40c2471b8352339a192ccef0a82047467382f71fd6042c675850d218a556cab0411d8e2a51cc02280f9000203f41928ced0e360474679851b030a011466f818704721fcca3983810b5a16943f1885700be338c21682ef296d1f8e045808919ca33743f0d01d08591c6e66f80f9000203f40c085a919e6068428d890111fa3bca192c49f008a337c28c80610e2a51cc07c800101fa0c9400688570fe6125411c4715808a193c66f432580021464030947301fa0c94789847d0b4316540c2432581f2262c78b422199da338c1ad806101f2145400080fd0ebe33dc29b853d19de33cc0468437093e088400080fd041e086466f8cdb008a165c636832510a61f0403a8495830e05fa1f4c20f19bd097e1c08cf70a6e33bc29e8cf3093e10dc046806101f2145400080fd04a6096c6708ce506b2401c110cf171e26500423e40bf817e14ec67b948505da097c11040bf87d203f405f41c781fa14e40e3836f07d202fe3ef80bf0e29071e25c853900b6339c38d84950b52168466d8191038e1eec15c80f906f60dd41be8ce919ca33dc10b808b1de91c6e019871b057647f45e6471b887633ac01f844319de12e429c80f900e21d7c67b837d0e351f7e07e83e91ec51f3617182d719ea338435890f087d343c4670811319e21f3c78a83e88f9755c467247a7858e166400080fd0f7601d40c3817f03211d6621d876119ea1d7c8ce8cf68e371edc42185170c7a33ac86284330ebe13244a98cf6835f129c25981ae8e0b397c675469daa3e338a31dc6650d21180e357863d233a1bd422386908bff0df435891028393072467a45538d120be20e4c5311b0a150485f810d0392338c00080fd036e0f24ab941c981aa1ac43ab40c38a6203060898558817f0bb488140bd8042166467380f919e203f40c188c919da336c05e859f19e6030c7bb40bd8322336c010859919ce03e467880fd0306232467684a9018202f405f81c919e63ddc297806719c61fac34d87df2abe11fa0e4c19119b600842cc8ce701f233c407e8183119233b425480c10aa6072446c80670d36338a2a9c4a9109e214c74887c122f6000ca9c40f58b32339c07a842b19bd0f96675836b8a02154a0c1c59903050d9600080fd248a) (ReplayFast.packedGroup 6 0x1146788067002216640048c6d00ba33d40e48cf706be017c3d58f590d2a00f48728ce080bf0024636800101fa086c10c8ce919b604c40bf87b7030e01d202ec01101fa008407585312b0501160088f95002201143588bcc808b01146768011070203f440d805d0566097c881405d80220e0440d91c919ed01160088bcd0d6e03f429d805c802300246368ce7002233d402f806f19e20114671836f0d6e02fa022c00918da0b2c05e8ce1019a3394673804510123c043db806f19e200247408c6c819b03340398ce6817b01bc6788ce700be01a4022800918da03f405e40cd80de33c4673805f00d201140088cf5001231b407e82bb05e60bb46708ce3017b02f43db8f0128a244c46728cf70a763d9205ec00918da00f425c859a80df339c72e805f80be156402f8ced008a03f4678806f19de02f467280931eca3d8c671806519b600246368f5d10a61f0425180f9019a1ebc1b38ce9084a06244ca40cd8416085c2ce40bd860a01bc6778ced001231b467884a300be004467a80fd017a338c1768de30bfe3d8c392948b19ed02f6022800918da3d744288eed05962022037ccf100be03f404a8f6319c633b4022806f19ee02f46b38ce4817b14640048c6d094603e41b08f5080e70db49b7406f801231b41b482cb001231b407c952a80bf017c0048c6d05ae0b2c6708edf19c5017e0228ced001231b405e8cf101f2128c02f853719de3d7442987c100ea10ac747405f99da00246368045017a33c4008805f19ee0334677853519e601bc67280f5068a338401e807308561ef466f87f929d903d60748394819b14546768045001231b405e8cf1094603e48a487a519ee44bc671801119ea1304185853e817b0044022805f0a2a03a407180dd19ea002463680fd03923ddc2958cf7072a33cc67780bd007e00f46758ce10d121bfa05ec32b019a338c05e8ce105ca339438488ba817b44c48c780bc819b10dc2cb848510963c1479c9453049502f6195824d04ea19d437f405f81d2038c06e8cf5001231b407e82bb05e60bb46708ce3007a017c67b913110163c0442987b700e633c47bb852b19e633bc2cb90e280e7128c2cd405f801231b401e800101fa072429e8cf119e650048094045808a017c67640458d2a011467891ed1cbe42142884045801231b40088cf500e60bcc670803d057601146718695017a145429c85330a7633cc6778cf706d20334675843b0922401425c808d01f20024636800101fa3d6410c82150436336c66e8ce90b5a16943238ed507ee16347b9878109da1a1423640cd8a8212bc4e184330b361cf43db8843099102f60228ce30d2a03f41e28ce906e2017202fc011008a338c039838b00be33c40048c6d19ea0bcc670803d0576128c10f859b19e61ef43fc83c529da1672041d57519bd01ce0228ce30d2a004467a80731fb20e5467b80e906da1a7c676863d19d61be48428f97010633c428891ec8107002463684af17c901ce008804519c60e2402f8cf106561a5467a800918da1be433a807319da1a7c2518cf7010633841a28e690e9e14dc7cb40838582093401e859b04ea1ffc3df407380221a540228ce300be33c407e908500ba14e4039853b19ed01ce6798cef0a2e02340048c6d00b60da4186938e80bb01a402e80ea80bf1a5407e81c919ee1a7c676852d11920176016848e808b1a540088cf505da0dbc87890f306a60e52008c00918da03f401080110d2a011402e8ce300ce1f7c8788ce100be33b434b8cf7019a04aa02fc36f001231b405f847880bb004401080fd0d321a6c67b8ced06e63d4a008c01100ce219c6714011801231b4171801119ee0084369800918da03f402e805f19c61b2c07a8f6501d633940c18371101233a478087b700e601d40c38365032101ce00484bd18d9017e0088cf700420024636800101fa3d8c02f8ced0952020c678852b19de10dc08c88530f823b7c670803d035201cc24a80bc810703e40d486ba80bf0dbc01080fd01050176010800918da03f402f8ce30fbe0dbc8788ce100ba06a467688c9017e33c20d4c00918da00f480b8cef0a5604ae2f18cf080bf004467b8021001231b407e836901ea3d940758ce50306202478087b7025633b4293805e82570024636957f001231b4194807081eb0da4010800918da03f4074851500ba017c67680839192561a02fc4a92269017600480f518d9004601080fd06e600440754045801231b416782db19c643c4670401181fa00840668cf1001231b429b8cef0a7633b47ae88530f823c4c046853d19e6145425d80f90022338c02287cd00e101160048c6d007a1aea008c00918da000407e82cf21be01d467495751ed1002600486950352004402f8ce68013002467a812b010633b40048cf5040e338c34d805d19ee0084022806301fa017c673876119e214c4075837f0859017e0418ced00ba33dc02f800919ea00840228cdf00c603f406683730fce33c40758cef01f21464250853d086e33cc23f820f0c96213c78987f910d208e42a78187218a013477f420780ba33dc02f91fd003a01fc0d4c00919ea04ae08587a8823b55a466d4083801233d402e8cf71be2339c041810d2a39020e02e8cf71be2339c29d805f001233d4010804519be018c07e80eb06ae0df41bc837f19c6339467482c904a2020c34a82a7100a207c8e595908107)))) (q (q (ReplayFast.packedGroup 6 0x174037800b054e004c240406f8012001400080fd2912045202ec009094e31b2022c00918da339c0068ce3058e001407684a7017e01d2006c00101fa05fc67387e3000a03540068ced0b4a16b476982b92176004635b8750801b061c673800501da03540048c6d001a1edca338ce104a60ac415d82e92ad601d2006c8490fc6061c6738595001231b40088cf30a4a00341af835919ee55b4672400d801231b4673800501da035400686951a12439471887cb19c100362928849000a03b40048c6d00b6120c24284a3001a42fc1f4885680231f8c2ca800501aa002400085a30b563fec76990bf093e0ae428c86950905001e08781b6800b00440038ced000a33c405e804519c6547c3f1800519e2001c6768069001231b4008804519c60b1c2cc80fd018a33a485c8ce500ba1a544048f010f6e39aa02ec0c519d201bc0028cf10022017466d8219042633ca02ec00519e201740038ced008a338c0088599001231b42d48cf30972191c84287a719de21a42a7875921890316037800719da085c10d811c80df01bc6728093000a33c40038ced00d2004407e80c501d60de45e640c58022001c676800519e202f629d8bcc80df0014678805d000e33b4008804519c60d6c0048c6d058e166402d808b22d23c5c34a87bb00be33ac21d8fe71799017e01f84af0b35001602e800719da01a4008804519c60d6c0048c6d058e166402d80fd0a5a00140e4802101d60de4672808b00be3c5c8b487bb0d2a4044382405f800a001c67680690a5a03f40e4802101d60dfc0624005800e33b40048c6d0022011467182c70b32001402f86951cbe33ac01f806f10b61eec05e806c80df001c676852d00be1a54247842f00de33bc67b80fd00d2001406290b919ca1c2402e84c909da3eda064c20b19bd017e0378cef19ee001c676852d01fa01a400280c521723394384804519c6094402e801106b6002463682c7000220244018f0510b20c3c1f1855509da132c2f281c3025d00160378cef011a001c676852d00ba01a4008804519c60d6c0048c6d058e166407e805f22d200141b1405f80220114671835b0b3201bc677808d001231b402d805d0faa217467b800719da14b434a848f085e017a002c05d00220114671835b001231b4163859900b6000407e82a1000a0f2c773849519b50316674852d01fa085c10d8cdb19e616a4320406f99ee01bc674800719da39f40228ce30796491466d40bf8012068c636406f800e33b42968069001231b4008804519c60b1c07e90b919ca421434a836b101233ac780803f0f6e12cc4e6405d80ba02fc678405d80de33cc0228ce300ba5284674800719da01a428e851719ee33bc04a87c4817f03f40038ced00d202fc67b852319de55e478540bf80de33cc0228ce300ba5284674800719da01a406287c480df0114671805d294233a40038ced00d203f428d85290a4233c467b8cef06fe3c2a02ec00719da0114671800101fa06142d48cf30a3614a46788cf7018a3e6cac24007800203f402e80c900de1684003405d808a338c02e8cf1001600441ad800918da0b1c2cc84a7226902f600080fd030e05c4ab940718a560daa005c69f00e1001e03780650016147c2928cef000e33ca005c05d19e200440228ce306b6002463682c70b32002c15e80718d36072467b400780ba33c4297800918da03f47858007093a0f92003c05d19e200440228ce306b6002463682c70b3247d467b81c906f21a6c672880910163c0442987b70902001c4e6406f808a1a7202ec47700220114671835b001231b4163859901fa54b411084a30a3233dc89a869500ba3394049837901d6019466d806f11d6016c42b8faf0f6e05cc03a406f842e01c4674405d808a338c0048c6d00220b1c1ad85190b32128c89a86952a5a33dc23b822104a20174674837f00de01c466d8fe30122025466e8cef086e4d9c3d387011022216c18781c3099901c610c8e7919e501be0228ce3011614640048c6d094600441ad82c70b32016c00080fd10ae3ebc3db859500ea061c0b9818119b5017672a8045808a0df467b8011108a01141be8cf7002254c4022837519ca0df467b801100ba33b435b908519de1c2403782e923ad01be6728599001231b467082d31e050176022837519ca022c1bd8ce906fa33dc1ab80110b320024636805b0a4e01c402e8cef098610f42808e530e023214238952700b21f4c670881321610176022837519ca0df467b80110b320e04384805d05760ba4a2d405d808a0dd4672837d19ee1c2403780110b320e0402e91d728b501c6022837519ca0d5c008800918da33ac01f849d017a16640048c6d05760ba40388ce10f7e0cb4a3740bd801231b4675849d00de01141ba8ce500220e048eb954119c101be022837d19ee149c1ba837b19d20d5c07480db00ce00442cc800918da1a5435a86ab055a0abc0378cef06d633ac01f8431093a017480a406f99ee149c672808b0702002463684c10e121c9402e8ad3093a33ac0378ce1069a0cb455b406f8b320024636805b000201643448fcd053a0a6c1cf832b158a1054774405d80120b74636404580ce00440048c6d01fa01146788f0b19de01bc67682dd00b901be0228cf100ce03f429680eb005a008467a86b71fe101760228cf12aee002463684a700b9017e39e855109da132202ec51f011a) (q (ReplayFast.packedGroup 6 0xe0c10c449b83a645ba24ac7850f0e2f0a242c73929e9120e32a9243285645c2240c72f0e7e283c7e7447f8e461c741bc875688f316143b144778e8606220c5c613031510ce331931c886316d408f8b80885f0c7c13244198736101c1db441586f60ae21f4c04703590f9e20b8b0e87cb15cc8284385916e228492b43758e6e09c4449882526a219fa12fc0bd0ef64162128c25f04a10dae30e8f1e86d315b426c94b10b2101d633280bd0c7635dc12a8051069201d21b2c6b12889078603492ac83b7076c0f082290c090d8e66284f119850ca64798d5c861f0c3c1948ada86c33fd42464359805e00cc83d904908e50d5e5ab8b4d08b62d3a194cad7061e114c567432782ba052c5bd432580ae3f0a187d1b515ad0c3608180b88617427478e8fce86131cfc97f42f18402013c0ff42e580aa014410142d7824a49d2168c2471da10b3e38790fd07d50b26a518f8e858f40fc1488690858704840ee42c1809e02d215ecff509210a9e2bd85791c990a865fe8739166909d639183530a6e448212fc2cd12e1003e8df800e84a325c416582bf192d09360e9914721b60802125c03306420c9c1bc9196847319cc05e4221805e006c14d421f8096020210cc6e70e661d0c8d886da842f40fc347421586320d4a109c72921e908461088dd91b720b0466c4211858632ac16d8da4841749241df42078d1e1df41df41c988ce16420e3c15d077d070e2ba84890b6906be33684890d8d06a631087311101068e30f8a86834300c400f8164833f2cec2a48b248337025429a90d28023004468b8d0f065a344a0cac1951a8e063c6484195833a0634643419386be1f0a0c8c66b0cca1bd20c5c4c5213e17e20c4c72f0daa19543b18c610cf9060e0898e70830306840ca41738ad63ed20b8c4110e722a4a098c4110e72027431092c8825f1c9c9c9412b84ce4bf208ec44f0982504a08cc307073a105c20483ea8223051484d40f58f161ddc82c9051039a03d207ec409169103e65b881ac81eb527c32040cd8dd21a0a065c22f0c81032618c8722818b35dc22f80bf806a19cc18f80bd89b21c8a041c28f02c60efa03ac0b301aa041c756832280df543c30f861b184501b601a8e331601017e06893a702223ae4287405da70a4ecc611405b8a121444022c107016500fe05684670a2100963c38e4480470a1ca1440138326068c0cd40118022376c19a8da880230cec1988da6801f46cc5ef400d80a62e62005c74f0eae14dc3914009811e02b49ea400789a6403a002c3d316ad000e2828ae28003001c66d958d00ba338c0038cdb000200140018edf19c24dcc672839328a5000e02e8ce3000e336c0048c6d0016337c0c58001019600140768ce7022a0d7c1ac800319ee339467681c91c62406436986950d8233bc69591392a51002e00080cb000a043c673835b06ba338c6748013000200140878ce706b233941af8cf706b6338c065800719b60024636800319da002c3db956f0b2a167c3218cf28017001485f800918da043c673800319da128c0038cdb01da1aca001c00106b233941af8cf706b638ec6714001800e336c00280010016000c01f90be80170114673800918da0b1c0058ce2800700040048045000a04540068cef19be0094676800719b631b40088ce300061edc3ed8f011cfa42142ca8695001e231a006c00719b6002429185210045000e66f801119c6001c66d800918da062c0228005022a339c000802519da03b4036800d000633ac72f91a30d2a1654a408e91118d00460228ce700020094676800501aa00446708253224a2072008c00719b60024636818b008a339c00280ed0f9601146738001004a33b47188e3b0021002e0228ce700020024636800b28710116000800719b600140898cf1007f441c0128ced001231b428d851d19e633dc36181c6804b001c66d800500121464293852519e242fc011ccf7004633ca005c253000a03540048c6d05760acc0058ce705c233d489286b12a7a33b2005c00501aa03f40898f2919e233dc28c86c319d90006005805d19c60004009c2bb000e336c00280ed01aa002463682b1056e3b8467082d305b6339c67a8113021e1adc6788cdf19da00948054001800e336c0048c6d031e001c66d80130192001485f8013000e336c1088cdd00160174671805f008a339c076800918da000401f8ce52ae2338477082e91f2900fe12290d88027002c02e8ce300be0114673800501da0024636805b1dce00dc01f803d002633aa02fc0050002022c0448ce519ba096c86c90a7085243aa02ec0072a3d01160038cdb000a043c66f820b022633c407680d7001231b402d88571dce1edc001803f00ea213467584a30b2a1f64676401399c2094c00280d501a2033c0048c6d00020ae41588695006a2e6421d8cef05d233b446d8cf4801b0024636803f000a03b40048c6d000203f402f806d217e020a005cce910e6001e07e800102fe0014004800719ce0034671835b001231b4163800501da002c25c8cf1217e004c66f81af0ff2067c34a880680171f8c0058ced0b5233cc0048c6d19ce0034671800501da1e9c3fb8869002633c428d86470a9e1d643b090c50ebe0e1467a40138fc6002c67685a919e6339c0048c6d000a044466f819f041e19243f4400b99ce0034671835b001231b416387e30b2a01143db88491e02) (ReplayFast.packedGroup 6 0x4c06f80d1002e266403487f9121a14640b08249137901a64ac815b137d005e3678013002e17643fc86cf0bba23da00bc013002e256406f80d100ca018c0b0815b0492060447b40178bb21b3a009c935135224d436780130b9e2602009c013002e01a403280630bfe22c478883bb00cf1dfc3fa401380ca018c0d980e300d2019c0328063002623bc4b588f6926b01a4031899900ce038c49a896b85f20c0478885fe81c71b3c1eb899901c603442ac854b12d6109c63682cb078a3062636c06700ca354c1e38dc292d725ac03380631b7e0b2c65a4c5b8dfa1a2a3fcc7f922f92fee369855a92d7019c03182dd17f517be18386c68a3317bc4b5447d8a3211f2610c5e509c5252639689488ff3056c3fc4c1f80ca018c0c049bf933224342e489be9833019c0328063193e0f246414bfb858a329a5f0c3c7078a3552461c8c31b891cf6393873d0ec52f7e8a8877b20a12f3632a86d50cf92e561228fe097170c7c2014b8380ae2fea5bcc78524a12dc61e98a6c96b715b471a49438f020feca3c41998332334c4a18e1495d336ec1658cae8d9b1df43bc877f0d9a47748bb4ae38dfe1b3256dc15b1d762b5e3bf858c95a30ba4a724acf8e3a1c8c1bc947886ef0ddc3f547cd898238ba0ccc1990f9a332a1f4d0a907d12ace2329174920b1cc44824a93920e48ea543d0610b121a3a53ec66904a61a32507d081148127360e0903093872f849458c56927324e437191b8927346dc8dc86e715a9193e465921a891b31143148c4c818f36743278e248103013421d80c705ce018c3d58081091a38c45919365091e421406e80e901ce0ae4017825d06b21aac8cf88c7a0ba1b160d5842c891b02043d5804d0876031c1738063118e123406e80d700fe0aac71987db0b19123621d88c70d8a12342b589c302b6052476980350126023c010834d002224e41e989508103013421d80c705ce020403e80cf01ae3a54247848d0d7a0aac45d89c3a0ba231e8ae847285cf012c12982e7118d267e0e093b8932b1e143c38c269327187422d94cc9317313462b8da11889260e1be82b092fb1f6c2c748f38af615e401a41438082050a194c8f3065233f427a8d6492f719944adc5f708fd254e8e289930d2124fe06485372069245e398845523ed245614394290cca49ca480c40b080e29e247fc6190c42171a47ece3105f123ae33983170e3d236e18c835085670a0c1e040c785de564c35b8033018e035415948d9812647a246ac6710ce61f6a469c3c9127d233e7088de10e12382a409c8131ced232e2e985cf1629192632486471b31231e03f80d50561230e1e48d5a9177018c02494b4916f188430e8a84914319c42708724866337a469283311be91f1606e84df0c12182c3e2877b0e49221607280d3072921ce115817e8287046c0f581428b2b165450f8bdd0b8a28aa434c3191909219e3bf856f0ae2175481c485d943e28fc5e885db1871180630091a90b19216e3bc877d0d912166287918d0a11215e42b8c070e722cfa42bc7370e6a2c92428ce9d167e1cb462b46d98db219548c4484f89b2403a1b0c3610da121367da877b20ad212e37e903290931e149774771906e21dc1f687711c7120f641e87ef10fa132c32491c0908b15243b4410982123f12420c01928f920c636994a4904314dc271481d8e4e166a40dc73f0e4e43fa409d36522b517de3a6900e827b187c0e085610bee517a09dc277050a00d2077c0ef106104e6409813d027604e45b94813947627cc0a08a1290232eac30d8a809017119c7c040a181e20282403c61714e9200e09695108b6315cc2d886048fff1e84799862525791ff60dc8f328ff70bb4905834c8ff323fc63e45b18ae6423480085b08fef38c415c837d19091fd63bc85b48fe716dc2d984430a663a523f5c7790efe05d23f4c3d30b351f9e3be87790efe43a49058dc10d911f9653e8a7514fa102c5a447e3882e1e823efc3d316a91f6e0a4815900691f4e9bc8eb68997103c26544838daa120a3e6c4a112291f2e26a95128f8703cca3647c18e4e30823dfc72d279d1eee309895a8f5f1cbca4b4705881a1c1237cc61f0df1147e28f914c868f0d1c9bf41af8f1606ba3d5c10b25d101ee0d3807a8f531e2ca1b47a78a6e359a3d2c06721811d860438d0283c708940f1475f80c650423adc57327c11d66394922886671c9c19947518c3630623a0c61f1a591c6e3c48b788e2b1cdc97647058e6e478237cc40f206d1b6e30c90448d970f4c60f46c78e524a1a361c6111bd51aee73e91a30a1d1ace38e87230a76479a358c7830f122e12355c56b1d82455234ec10323091a3e02a8eca8d0b08fc216467b80a610f428284708c970fe406980d5203649f409090ea8c870de438c90268bff17fc253849f093233122ffc5ff096612ac66445ff9c0a12e466042bd8eea1df415e45e386f60ada2d4c619122d168e1c085410ed116862278d568b3f0fec95492dc8b3b18ac20b8f1e8b372d6c5c585d9172916663a184788b0b06e4305455b8e624e222a7c743247e490a293c61503822712292c66320ad148e3cf855b0ecd130e84384c3207514862088733110114761ce8f208a2f0e3496244cd882a38c41fe44cb8282187c0f844c98e7e1d0c62c44bb89aa118428844b58f1616d2254d3e109be4bca252c411013a188471f83428433))) (q (ReplayFast.packedGroup 6 0xacc1ea8ad4800b0f340d181e30f0605dc4238005082e0f4c536872f0a3a2d4c2b68b550c363c7c6df86250b1a421c164843d0b610f360bb81a307a60f645048ec11b7d068e0d186e302ee2b6c6ce41a383460f340f1817715b6367456d85290ada41dc843814f089e544426093191a7e136494645298e5e1e0c1ec89ef144214760e086151c7d1256183830883c7078c24a8c1f168a103c53d449583c605dc56d83cd081638121e6c17715b60f6450a4329a8a64ed20f1c17703462c1c194840703c62d540aa8a388653068c42341e39b8202c419441a382ee058437790250b2637042c6832900b2219c0588ff682ef05dc0d18b9b16ba101c20b8be30e5e2f2424a83cd17aa078c41f8f33293606e418281bb17c61cbc24a888f1e3e2384312879f2112181c39d8be90ef61c7a1e6c4071c65068e2b48177892a068c28e817717c62e6c5e4872f082e078c41f8f3303722f2c8468bdd0c4a4d5a0f1c8e90f321e7c90f90890c3a1cec5f38be9109e2eea0ddc61717b905de0f1851d034612545cb81771786105c39781bb107e23a43cc879f243e422445b873b178a2f1c4278bb283772a140dd81bf8c362f020ddd49b060a531c39d87430e7e2f14a618bc682ef068c0f1851d172e12545eb84170e5e05dc41f88e90f321e7c90f9089192e187c39d8a8b109e2a320bbc417073a16fc2eb85cf0bca3ccca4d8a890c3e5254a6381bb037e3c7c41785290e860f5c31988830fba20140bb88090799078e5cb81a30a3a078c20b952314162f2c1218153211e15cc10281ff078206dc3bc83a303721d7c0238f3309aa20fc30288e90c4a1e8228ec51d177e2e6c2058a8e977f147471c4b13a5be2a1256bc73f15ad147628e8b9b08122c6c0f1ca0b0486054c1e081e3036d193ea8b82b305060e340ae8303246601f228ecb970812282c1218153078208140ff91eb03c6193c58941e382a6545c8758fc48347078c0d18b9b151e105c205851c834738ec0f181a3092a2e5ca6a8bd3177e2a1439781c11c7f231441a8f3297a7173c20b81a30e5e231441a945f17a6068c78f81c128a938ee0f18e39972e102c5429215151138ce39784170c223c7c3148bdc83c7282c121815303c5068e0d18e331509147624a8bc917c62e6c5ea8a8f03461cbc28e41e383fe078c0d84e338c3e18545df4e2f8e961d340754c6d80a20a72583cb0718da2d12716c78521ed38461e98b589c170f4c57e4e0587b227ba6f8c42d1bd70e4c1c580ea9bc70f641eb89f89bc3224444492fe9bb7053c5dac56b179d0e3e1c786210c362ed2541c54921fd0e3e544861915050e1e1c3838f01d5372698784ea89df072c6964329a0ee16342b887f4831f0ca40c7836386c6459427784f518e11fd63fa82029b8341dc2c685930ae215bc2388dc100a61fd2583c407081a2c1a2d1c5a3229d37065c184709b7f4e545aa48d391a62f626d4cb550c322d321b0c77b0efe0d826d3c22727013696207841115f936761ec8a24950f041405c401380262a1a6b3c0132255236600988d891e7004c479497d802625f246ac01311a92a4e0098a928d1f004c34748678026219a09dc01302751f6e00987da8f8b004c3e246b380261aca254c0130951167e009859e842f004c10b420b8026082a153c013054d0b1e00982c68337004c0cd435980260d6216bc01305ad2dee0098b7a979f004c5e7432780260c9a6b2c01325a9002600980089abb004c785400d802600326adc0131f9935560098eb880db004c0364d53802654226a6c0132a0d3526009903e926f004c49b4d47802648ea69cc013275d34b6009940c9a57004ca214d13802650ea681c01325ed33f600993d499ef004c9e84241802609023adc0130eb51eb600987ac99eb004c93c4b9980262e62679c013251d08de009823699e3004c8d24cef802649222eac0130ba933b600992dc99d7004c9bd4ce980264cc2673c013209133960098f8699c7004c94c4ce1802642e266fc0131ee933760098f8a91af004c46b4cdb80263932661c0131c9d03ae00980ea806b004c01a4cb5802638ca655c6bf20691836260860c992f187c30e8a829923187c30b8a88990f0e7432b8307059d320e7cc860898fb004c058909b229e504c784820298df0f4c7234bd7a4262f5a0d1c611034531b6204840715f9307e203929a983302c41a94ad78f6a1cbca5e8764947b044c95149bf8e7639024dec45f08ce02fa4d4c319265203224ccc46b22161642062c013018a119c6bb40bb817624bc0278590931302ec49780510c7526064c48b6e92d71dfc5b74935926a0fe482c49598a7a3e4249ac4d9017a1c843358e78921b41448f9877b09b202f4a3b8608867b2f2419e8be291ef004c4799427006902fe009847120b2076405f48ef8d7e1e02469c8ab176d1afe00986be90bb004c51e45958b2a2172423c3d316891fe600991f120960c5447947f5a7b208120b5c013011e05ac01a8e330d9f117c2c541df87f2077a28cc01302ba49c21b1c36318dd127638d88e2833b12746e440e38cba48c206fcc89033a3522031c8d3108e3532009c6cf01be018c00985d911ed037e031890d0027004c2158c1e80cb063c0c68c9280c7004c0318065085606d2068c2911279004e8a0801280d30a441aa4017884610b2009c013002e45f400b801312b22b5c1de40178d9e) (q (ReplayFast.packedGroup 6 0xa2413c85188b7308bc2dc4e3f8efe0e8c5c04e3d87760f040ae8cee9c7708bc11585b68a3333bc28c83bc94b3186c30c8a589c670e7c7198e8a9c73116c6ab4e33a04e0ff22d3c3bb077a08842d34e1181ca0c8c7024e0b847e06d2702c42120551a063b6868095f710442058afa9b831dfc3024cf599ea1a343be8e3c9b7f00c468947df88ca1f7a6d4c17b10252c5e58b834e9b3b11d41aa80ab11f5361607482b08207040c1a84ce78e5a1ce45dc4ce58cc64faa664c28b2285330623183a10e010fa67608155048608141f481fe895b43bc8b08cc1095a3322655c56b0d9e325e3ed905c93eb0f4c1ec89f4931f07544c74c9199de31be38083bc925b15ac302860b133e18dc496491b92362382566c5cf159930c69fc842294c73694531840d14d92bbe072842118612bae096860a958b2bbc5628a5d079a2baa3f3c28328060eec3f39446983f1ba40b541a3873e3a2c76282790512051c5bd81a297eb01545bd86c897b7008436986cd091233ba5ecc46319e12cce9a593090c222cca5ebd06102cd2f4e028805504092ace120820494e3198c6e8843b26c11dce3b98a710c362db23efc6d315661a4c0a687de978f15c45e048dd8c3223749734bc58da61a4a5e1c0b1248d2f06146827b00692efe31294629767199c334870096e31bb48b149f993f2063c5644b4fa16636125a2cb130fbf1b4c9f480210d161dec3ba87de9633173c2df8bf4962f4b1c1a84b1380421b4c349868d08d6352254dc77d15352c1e01086d315a71a4c2308ce6953744043464a8da7d21194559868b0cd21f6a409c66710252a2e7f8850c950b1cac26292ce950710440f84a7b8066007c14d4a398ad616e2513d1ab0a6a2872512c57325e1098e1318720944306b44c68590943b15b4a58413781a604da50ac0530409267e2b6878086730ce460e4985900e3392380c1630e0122de441858d0b16117c3ed48838ade32d43ed84670b2521ae32082290c15219e8fd8807a93a16323efc68f0b211eb6260903a8c6715b431947738c3e201a252c73909491c060a780348ddf0e4c21646e38c2a267a326d041029a00d2319d30f1ef514a603b81ac878705346b3432791ae0eea0b5c16b0dc61bba0dfcec5073e0eec13c828928060b5c0d18bcf064e19ac0a781470a51068e16b931c82d706fc0b58e0b0dde00140d187e9146603841e18b70834706fc637816b1c162c5c37780050c66191c5b88da503460f0e30d87de834731bc3c181a3117e22d4431864d04e225546df856b0786162c82e844f08ce117c0a48b7919da1eb470843c396aa2d349cf83c3013a1b6c9b1873b0982403c708464d9d06113c1e988b68c8f090c0aa8ec1276118ce2b481bf800a3a2c133816b0dde18cc0df8adb251a195c8af94c51122104c444902b060a1f020dfc0e1037e494c5198bc70b9e2f6a319c0051d163b1402a826720ea0e7c0b586ef0c66191c56d814f0d7e287c47a8a9707b2289a323ce8b1d8a01541339075073e1e0c0df8a3524a62f2c589814707ae148444a90cb0c9a173c5e28647159519365ec8acd0c8f175c2ea4633800a3b247628161143a3b2443545d78aea2f3a294c39f07760a247528ec50242059a0dfcc91037e2a121abca8b08222c620b5c6ef000a1e0c397816b06ae175c3f4873f15ae22fc32687de87871e0c1e14357800a0d5c29483d307ae0f644aa92e31b7e2aec504905d0ad60e342c58149232a117c09d4529800a0d5c380816b0dde1cbc3c18633071e22fc3da83d3169a2d542a4855b26c61cec294463386ae1cbc3c186331c221d0c1e1c3d31b522d345418b5486af220c4c2416b8dde00143c1816b0bae1fa432b8ad711ca422484e835716e2103c1e187730aba2d54971858b0c8e113c24045d78e5e500c74582670bae2b5ca1688e5213a0f5c3238acc8baf0f5c569435787a60f649718867141105ae377800506ae175c4c28b71081e0f5c1ec8abb14120e348ca88db050a09dc9718dbf20ba05240b545d786321cbc319888312623064708838104ce2a6a1abc7970e5e0d5c4c28b71081e25545a683d707b22aec504838d232a236c5aa8267050a09dc04b80b50a92173ca6f8247169e113c2168d67082605242eb8478930b0c641cf907528063a2c76289cf128a378c46b82c30ce2138406443578c66220c70887430caa0d5c4488e37110e487c1e286a286af1cbc8658bcd075e113c1ab88b79fda36fa441d4031d92378a433d50b0486055475f82050b2615bc0558470908f1cfc2ad4633924a18ca417c44f0fbb15246ab4771846e34e2319c31913963cec31946ef87a60f645ab8a2515b65352319c74b0e9a08dc7bc80ea8baf1cec655452996b2272c2cd43cd8816105c9fd862903821dc447041bf992206fa0d1c411260905de394941680db02c4100400582ee00145f18b9b0f0a1cbc0368a8f081614745ea81e3118a186c5ee406d800a2e6c20b8177034601b449c83cd133a0584433858c80db05dc0028b9b0346105c03683cd96ba0f4451581551d82090c5e881ff17ba3cdc0dc88e1106e3cca0f1c4171c6e20d43d0862503c6517a036c177000a2e6c0d18be30e5e105c4ce816115b628ac1ea937107820ef456a844f04ce016413c83a305661a0c036889122de20d44c242c98c5240320f1c1b92355068e204840716362d7456d81611456) (ReplayFast.packedGroup 6 0x55c1dd83a11d16082a330c3450cc1328629680c095d301fc00bc0d501a6042c00b420b9a0a082c23088ed1a2512b657484ac9937326c6aa44ad995e0b342564c9b887a0a0423944a385c60b2c6e684a31ba52ba617182cb15d237643848dce98630b2c6ec47bd8f7a329a507c37f186120ce507915e8f7b328424b8ca2895f0b2c0cec19d095e128c6e3419d833a372a256cc9b19490f861f08ca6833312b40cc43e1878a32f2077c3e110661ef48cd80ef1a1531ce02b805907811f0e6568def0f8631ca657ccd1195e1c2466c4d0b9a1a128c68540019a2a03bc01d80009d4b45ac8b347d98a721f62709c4a31c51379670d8e130e123792684c73f08f117262e485db0b8228fa2e4ca4b0b9230e242ecd090b16163422f814f131e2172740cd0920c63a042c5421f9e56087c1e04ea388ca154274ecedf1e720eec88a83c098df1df4226466d8efa19b46374e918dbe2bda747c0e91e453a3611780cb01d2108a744c3730ea53a063448cc1077539e674c925c870b0e142ad4e779cee45ca54fc6190c26188454f4e77928e1194896929100a2359ca7c80b301ae041c2758eae94b7224c4538fcf21462902421c56d1afa10f4305462395b2188452d44c78c46210c263436d88ea30641b681749ceb11d4498914f230e09540498059087a355467e8fab250539ae22781708d6b4f7413f83150d6a0992731c94722e6415c0a481591a9139763318e458de61a2a69cc44f1a85310620b921e95431e6441f935a877f074ca1a42c7a2e61194a7c82931acd082e4d982910416055c0a382c708c234e2105c291077e082c3be8aa084170a444d983bf04161df49134469852211a260bc0d301692fbe0478cf688d30eec3be83a307421a44230846900692fae7228c170c2231022e1cbef0b862faa57fcaff0c2e2c0a5b4c7c71fd60d522dfc5bf16d2170c5b64b47968e185c5a44e5b82aa4f1c72cce4f0fb5220e4a394f911063ed272bc73f120939564a384651f6a05bc4414e518cae3bba041c9b30522020c838912d08d633ba727c3a5062a391e20189450585376e9dd8cdb15a5367e5e094289afb15b497c91aa9af3393c1de4d5388c24c9a6a6c305293534e667783ba9a57198c47a4a2f948e15245174d05a2b21a4a67ad17320ae33ce0af814d1a912f368a78b99230d1d1601182870e89168e2d184749767152c39e47b9936633d2202c7b908092ca609483bc8e8b0d3c1aa8e310e892c3682b8947176645ca041cd05058e1a443be8082931f1dfc72341d580520752409c3a7131d1fe6331881286eb240c3fc4359881a0dd2113c02b06b1077e11381de96031cbc5e649958f06265253fc56f1601278604489e094cf0caca17427584ea1c7a02fc0a700bd29262f294ae948b4fcc69541718c4205c2301c53b0c0528d62098d9e94671c9c92644a98ae612a22a7c6e70a9d0d6600e8358818b246406241f78c4207da43dc61310f528169bc8d4c91971cd492d47fb81ee4cfa3f5c78925c91d46397942c8d8b4de4a0e43dd87ba486a32cc7390ea10b1e4d982c68bd34de46a94451a6f234e21bbccf31c7906fe3798ce48347114432c867c82bb17a40ae8adb06ee068c0df8b9708120f7692988cb0bb22ca21bbca4902b906fe1bb815d946a287c4da81bf02ba17a43cb87eb0cc61b1437983dc8d8b0a2c6829063136a342423586c48fd728cc00247e789122e02362c78b08621224502464f8c9e10442048a7e8c9f2c342058a6682bb0e3414186c508ea500c011800502ba193a362d403071a0acc14187e70ff605b4a018a448cbf1bcc32f43618eee0d822f4c5e90fd60ddea0382b328060a0c1c6834f24160ddc36282f88fd717a41418e8b0fd526c605494be8fd717a41418d7905660e343fd87ea82bb0a0c159838d0ff626c40118a4508da05740b647fb809e01243fd82f8948b0e3415981630fd526b63c5877d148a33ba3f5c283069e482c3f5415da80e1df43bf82b3050639040ae87eb0ff61adc177844d20fe17fa3f5d40705060be47ce807d135a03543f54a27943a1394073908b144d35e63f385e8990f14c42aa45e9930e17a22c4c7811d3e16242374c6f8cde31ba60ed075073e376c7624a4995b62f2a522c4890da1267e6bc8573179d17a659e816b0bd229147288adb133d29162f48a1e942f1cfc3ac4a05936a078442e45e982d62cf42f481a32862267e2e985d9172e305439f8417183a321c59445e98bd2282a47cd075037d17a60b58a330ad61e2c3c788f90bb2177c6be905d100e28145248a45089e053c218873f1a7e0c2c3638b7b091207842f48307133e33a450b4a338bb2177c5028a4914662912728cbcb1d7a287a727c77f1602391a595cb370c2e2caa0d1d0750345393638085d50781391e1d08701039233ba722cc17183930d66778c349a131dfc2b8856f10b929ae1558a6a8bd734242f540f9848603e2684c6170abd30d6689802f10b92dde8e7822b03692bee14490dc94d70c541324a6195f629842048a6a8b9f04cc83945bf8b9e16fc5bb451d8816147256ed1d12056072ca0c80ea956f075c55686090efe4f02556c1d70c150756018801b1a7233ac18881d501d50c9e1cf83271d892976684830094ab297455b809d15b90ce661a833894a72954207840d14a5295652a8411155913ee1e984fb16da18745b14e419c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15442e483bb074200ec37f8f6904a21c0423888f1125202542f0818e80770eec1d085c90076122438089b311d900ee0a785c90f162b6c7ac40018aa200ec00084af0f6e3b14831800508da003c37a84b28f6f15443aa83b9051609e423686f5060213347b14755936a17241dd830305f21dfc3bc83a10dea1054768842d02ae30d4647843b05d112be00089b5007615442e488f9095e0f041de9063051211b40028cef091217fa257c9b50aa217242578055077209e416b8bcf0c87051c50544af8b9223e418182f90de61adc034c46d0bfe0012000c03b0aa201a41e080010dfa475c64e80f7052a1d520cecb711d21000603483bd1d8a0f0401d85510b921f9c148829513764b4c67784891ed2288c00083651dc606742ff83d71a31067618785510bfd00062e48069077a1df41e0803b1d8a1dfc3bc8a0b0fce0a5414889bb19de12247b48a2327a62f6c96981870d2a15444d6873b0c8614dc00084af091232542d786250c7e0f742708ce70f3a23943da876307ae3842000c551061e2b640ce8cad10122014780881f0f6e00043e147e78aa21bfc49c846d035f12cc0024069807601a45058157035e1bf48eb8c9d0aa21d5625e830e86b71bf42a88199061f2b2c5668ad481ef154449c846d061e03dc78241af8dfa3a2c1dd877f0ef24eac64e893d0aa224e42368005061e03de56c8e0e80d300ec2a885c901ee051c0ab8069077206bc04980cf20ea2c5c47641af96f62f3c4668cc304a61bfc64e84bd1e0901a60ab8e8b07760e840348d130126023c1a688ec80d30eec1d0877d0efe3a2c0ab81470b921e2c2448f690dfe0ba421694bb035e0dfc0348c1708450ba60d285b4835f1e2ca348eb9290616ba07bca0b007715442e48adb00760d6c1e08ec520c609e400282e9035e03da174ce991d1e10b20d7c3c1051226d41de8cef09120e8c13c82b31d8a1d541748ddf055a06bc0cc8d551fa11d561de83a30efa1de476283c10ad62b6c4d690651aaa24b43f3842d159e342c3aa47e799de0e8c4398a3886b700ec56d835b07420ee417c87e71da3105476882b88fcf00ec1ad8163136a33bc3bc814f0b9215ac56d87e686b7053c0b189b515b617241dd8ed7176a09e407bc6f51dd900ee56d85c9007603a40738e99085a3a3ca5c8eff1d8a015460e86fd193a03dc1488f5281ef053c02a80dd0ad63cbc2438cdb23f500ee2a885c91e960f0476283bd07423d94195829112720a3c7a886ff000a32447b491d7193a2b646fa8dd319a634ec1ad80f71e9a00ea7b4c4890d993d961de83a3078226ec7b286fd1e5629ec2478a109ecb0ef42e4856b1eaa1b3479185909eab0f042e4856b0dfe1a242c84f4b9e960e7c7aa8f5111d93d567a583b907420e7c3bc814f15b615442e487011eaa1bf47ae843b040e3d8e25b80049ebb053c7acc56b17013d563bc856b0fcd3d2e0a7816315b617241dd8f4b05221bfc7a88bb523ae32747a9c9fb1e093d4604980cf162d3d2e1dd814f02c617242b589bb176a2c8c37e87751e5e123c21d868b14f53cbe37e8a111e574fa466d4a11a3ae284437d4f29a54a0ef43bf87790b5d3c9e3c58b7b0da13c8e63981e09e43141c4fb93c29e2f34245f447bd86de4472136cf0502d62f8c5478bbb16361e14136436399520d8c3de47d781d2035c1ca411b82361f5a78ac411013a4b42789c43b1d2912f64588fb3096f12cc25e84b1096e3312752d16b22da3a92788c66b11993c361408663119b23342eb80349e1742147f390529e13447c23f46fb95e61bec2a8819902d63c14708926b17cd331e33588f48967331c25984ab19a5331e66384b91c1d3c1e37e868c9e07039c7ab4ad98a96151c56c4a398ef226b424491c7147127ee78189fd0bb227ea782c16b15a93c0e2ef85db15e1328e7868ca29dff3a2c2114efd814e156277ac153299d38465dd854917b9085e1cf93351c220b0a103c20702c6085a136c26d0949346656a8be916362eec5478383013a1cfc68c421982d62b5458d8be304322f9a779d0cd0e453bb61808a5d082a3b42773c54b0a8e28b2771d45306ca3212769c4db01d5378e62b8aab17623b4c6244bb99bc62b546f183d5145528a63728a4c93f328a425689f894532ee40c78a289bdf41d42f94cb38b16251c65a4cb1819e036c1ca44af833a0b142578cb31bde125c6584ee18aa222c2769c7850a393b46685842c8b932f2c56d85958b92165250fc45f123e1c022e4ca1f0b913b2e2878ebd812a135c61a4ebb8ab2037429891971869375e11b8dd69a032f8c5478bc9163638e45dd44f59ad2358427a8d009d7318ec5cc8f969d6f2e643914eb18aa2030c8cb4dd79d661c8a66bc01713192b2668a8093235a1afc6ed93a4955f335c1658dd694af295c5658aaf15921e1c25244a189460b342504dd980161c7a087c10f27ed373e1bc83209b8f22c40024d158e3e1c8404a86be994f06640024ca39d260f025dbc05708e5128665184a1194d2c8e02a8e7f0f021a3c333829a94471a244f74a1b9436329c24f8ca29437129c25c8dca8f7b0a945db40dfa1a21132032c06501bd06760ce87bc9403343421642bd857a2c8c34549ff87ae2fa209ecaab185a2ec409e8c4893df27fc239448593de280451184851435342e06a8d0a9a1b3a3c4fb8ee30ab1342e0728248994b1184647420b8782) (q (ReplayFast.packedGroup 6 0x60c2d7415d851603be37a8dc681a30f043aa8ca507161bd40684065803200b406780dd136a41d447689b30ab21bfc2398ca6807717243c58001007603bc0ae83bd00aa0194140825904a62b8a0aec001007603bc2e4878b0efe1df41d1839f0d9a2e0437f868919b64f4c3e584d7099e063c060815c831f17243c5818f2976081e34281af885a18fc794418f8b92283c9fc842d1e5a3ca20aec6cd0dfe1a2478c851281df17243c583bb0efe0e8c3668b8104161bfa01dc5c90f1601a4000898711f2001401d828304f20a2403283bd0efe1df41d18cef1702092c07791d322ee0ab40ae8b4f1d7a3bca0aec19919363adc0ae40ef8b9223e4141824b04ce261c3c586d315a21cec0778723169e0576859885881df23e43e589870982135c0ae8b3d131620cc6f140658f160ee416b8bcf028e10c201dc9870b9223e4002878b07820eec3bf877d07460e841748b8102ae30d42d787cb1cca00ec1c5838d268e4e8c077806522ee3adcaaa40ef81de3adc2ff403b85f210b4156803a81df0e2c17695551e4d01a600085c901de01a448f81af0dfa42141038249031e0ef2124c5c9035e42140b1814f1bb6092424791291fe2035c13e88588493117c53d84870a1214440548558840f247c56d85c91d160eec791898f090e142473c80c1140106be244866d131e23d2077c00100d203bc6f78d7915b6000403480ef035e475c5dc814f0dfa17242b588b113ee05fc7f68e61030632744fd41e19ce202a428841b39cfe356c3c0868f089614220d7c5c915b60eec3bc8e3e81df172407781af0dfe1b3447a891f0cd906be8a983b91a5503be1dd8b0d0dfe1b32034c001136a2172032c50d0332135c26a8217000900ee117842280031544000803b07160e34032806901de06bc145828905e6265425e81b2835f26d41dd80d11e46323c37a416d82da007c9b2848f1e0616ca077c06500d24214000803b071a0e4c1c589b50b9203bc13c82891922121c22380eb035e2bbc734871c835f000401d89b500d203bc13c8289192210ec032828b001e0bcc2a881ae81df17242b58069007626d41dd8f230b1501a6032800100760e341c5855100d203bc068828b132a11b40cc81b382d6384468040ef80d20194000803b071a0e4c05c838b136a0e042e486d305e61bd41768e8b07820eec661877907460e84a3c8b8102ae3ae44f485af0c4a03bc5f2888c81df17241dd877907462e041e085af2aaa3a2c0c382e905760eac2da817d1dfe15440d984c91c560f8407780391a4d06ce1ee8a1b172e30541e28ddc80d30194000803b0716154403480d104ce3b7c145800f116205ac7088be717c627c46e9419d99520f1465f40d187760bfc1d082b880d326d474086f480cb00ec4da80010aa2172447c8065091201a4068819d051611b47b1419d8b9223e41e0846f0cbe3d8a068c5c9136a122403482f305da180c1e083bb135a055c50540698cda23d41d183a11c99019601d85c911f215440328069130e11b465340698b9223e42a886f300d1019601d89b50b9219b447a878b15b638fa01dc0010076034437e806507823b141de85f30efa0e8c0ce8f230d163b142f983bd1e461bf42a88f62833b433c78c82670f9e1bf41c08207052a0a443eb8c5b19363e5c744819d14ae12b44ff419d8dfa154404184a1094612b46698cd1199631d466c8ca909e21a7c60440838dfa154456c819d1a4a37a470f81e11c51019600080d10f9e1bf401d83810aa20194133805507723c640d990851416051c1248cb10fae020c66d8e69087612f4829916314ae0d8c5f28c308493172413e9129005a3fd42438d2d0b5a382a0d9c05504ce1f3c37e83810366051c10382910fae39a41368c9b20a60c9c8b1824914ad0c9e37e8ee084db081c37e85511fb606641ad916304932f946188cd8840f11b437d41b38aa2502c2ff8bb880cb1bf41dd80650efa1a3407b40d1807600042e4878b01a20f0476283bd1dbe1df450582070d921b341b9853b036606dc2f08f84840f0f041de85c914163b7c37f8295052232c44d68fd9048e06da068c0010b920344331820700aa0ee4140829119622332103c5c907763a2c068803b1416055c103848908de33bc6a288ec840f00042e4803b0f1603441dd877f0f7a282c0ab94fb07423a2c33190610da2323c2378b99005a081c1c893fd1c5e05f42da420786e61f5c9d18fd083c31c2452a40d18b9200ec00083810dfe03dc0328edf00aa1ea450580d1000a09b483a832681a3154425e4065877609441d08f388077172401d80651d8a0ef42f980d1031f3c8c83240d180ca0ef41d1877915b63d642e4406580761bf40008163029e01940688cb11a92063c1dc8cc1040d063e37e80d119620eec9f38cda80cb00ec37e8adb0aa217240328779073e0e842f980050e023d7421d84b680cb00040b194fb029e00ec37e8adb1d3a15442e483bb00ca4214041834504fa44a47fa843b090e111c2d68e6908fe12dc4fc40838fae29ec247406580761bf4000855114220d1421388b12056001201dc0010b9200ec1e083bd07463d543668065010632c47954065877a4194639884103c100ee0008adb1d3a17242b5855102c6053c60e803b0772433c5da8cc71a56025406780d90042178442086ff000a09240cc80650d72242425688f08077058ca7d8adb1d3a) (ReplayFast.packedGroup 6 0x3c4008fa3210a14345488995000a3e8c1ee8065031b38ac198416d82da39cc2da416d801e00145008e8f036220040be85af0c7e06343e5846c82cf10b43428e730b6a48148429510828f0004737804b194601f4772842c8077172400081e105ea09e41738e6f0096099c4dd88011d260b5c216841302da1dd43c5800f040e059c56d8079028e344c0d3818f1f46121c8428f0f046e3eb46eb951126ee0f74198803b0956233a0c7c0011cde012c40085c91c7616dc738818d08da326c42c418d882611341ee8535046e3384533849f0661059e3c584131d26200446f807d1ebe035c0c6848f006210ec2c58166831b081c007818d031e143c50f897e831f081c007818f1dce177c715418d8a260632103c16b17ce508c5f1418d831e3b9c103818d1b2a125c6c942079ac2125c6b1416d8002078402589bb0b9209e416b83b902da344c0d38ff50b6905b600081e1009626ec2e4827905ae0ee43c08e6f1d2610b420982f505ce200446f807d1ebe035406980d71ffe108c47c800f02da123c2da416d9fea3a7c88c86710a12409c59e816d02d6384478b416d82da233c6f28497031d05b60b68c0d0bb230020b6c4f50a8e05b20f0c0011d160f040248e9315d226ec1dd80010782012467783a10ef21dfc7498e8b0b9206bc0f082fb085a10541bd9123084612242dc41e1937606bc7458005077600041e0804919de0e843be87790efe20042e4810b0f564e8c1c5807d0f522b6c0d3800f286616d484c8e711e46121c84295570a1a1c9411789131c5612ac4678c14835f0eec00083c1009233bc7498e8b0b920bbc17b86f5135a10b4244837f1c76108a0ccce3d04fa0a3c28c418f9ad205b61e48dd282bb3c8c348400180023bd450580011d8e17220abcf6d116104f62048aa0821f2ea459b841708120fb2068c73f0d8d030e4928f1080d3247c35f403b8c9e305401d4065982a268c5cb403ba46e04f2000c03b00d20004032891f0186421408780d107820ef43be8f230a1a01440ab86fd23ae1a2c0ae41578566016a087d0850a5a397c6bf40d181a20154842850908763c3c247829101ae2162068d085123e17241dd877f0ef20e84791816d02ae344c2438d7f0a11030e0008065123e00ec2e4848b0912030c1e08ec5077a0e8c79185d519b61bfc00280d1096d030e2e4803b0912122c03280690186043c02a83b91e1a3c3c0c789f70ab2497406a842d084606640cec78b0536088473f8ea7133e38d20c7c055018612240c7819991ae282a0c7c6ff1f06057664e84b71e09043e2e4848b1d16063c068d25d1401030e0618055077209e446686a90d7a0c02061c3030d6e0be2032c03b00d20004650819900ca0f0476283bd1e320e8c791850d0886175466d815c80cb0004034803b1942066403290850186034478c8055021e14320ccc019011e025483a88ed0a1a26cc787410f88763c3c24782910fad034684285c907761dfc3bc83a11e4605b40ab8d13090e030428440c3a10a0e2c1c6934701860a2c1448f0f0a1a27dc46440c3a10a0eec0688f231515019601d8069000217243c5848b0182030c0c78f1900aa0ee403282911f86144a032c3b900aa3c6424580c10f16019411085a713de2dec5e7850d0ae61694750810f0369063e74583bb1e4634140aec6ff1ec5030e01d85c909161e2c034898711f20e2c1c9838d000a03ac9a380c307760c9417984b68187172447c8001130e001401d84890f161dfc3be8f2328f2143425b86af216e18dc2d840658772330c5918781023e1fe201dc06900ca00ec00080c30dfa05740c7805900aa0a541478ec5000a06640d985c91a1a0784216910d24b9063e03480650076030c37e8001033a3b141de83a319de376c3e5818f035e07862e48d0d1cca3ca421641af80d2019401d80c30dfa06740008ec5077a0e8c6ed8dc6831f0ef42e4877f0ef21bf40c78ec51b8d067603480650076030c37e8001033a190c6ed419d82ba01a4032803b01861bf40008a0b033a06bc23988d71d4a08620d9c7d7018106be8eb86fd035e327478292d70ba62b820d7ca7b0b921dd41dc86fd1272282c8eb838907220d146ec800b035e27dc06081831aba443416191bb000a06cc55784ad182a48da0d9cac51bca129c65741af94f60d141c883891e321dd40a381af1936143a0d7c5c927a6066499384cf1eb63814002419d80d205741dc80650076030c37e8a0b028e475c00085c9064a067434788d70ae606bc64e8ea51e0906be78c87d70182143492a8e69159106761928575223229ec2d781e10365057603480650076030c37e80010b923a2c1e083bb0efe1de41d193ab05d22e046ed81570b5e33bc3e5815d085a08bc747863e82bb1f2c00289390dfa09440c19099232e057439f8ac482bb386c7098cd8818701a4032803b000217240ae83bd07763b5c02a82790dea282c61a80c306022974266841501d21f2c10340c38b9205741dd83bd00aa3b5c5058c3504f2501c1c583931e32030c0ce8eb11d950676719821701df443411b40c39dbe0e4c1c086f5001e015400280ef0a82030c75d8d0d167a06740d784c9094e386a0d7cc15172e1cfc20b852282bb17243bf877907460e7c1d08b8115f630d43e580d105161bd40ae830114ba105407280e9035d05761cf85c907461de43bf8b8115f630d4068815d031f))) (q (ReplayFast.packedGroup 6 0x113c4d791f709fa2c5404e8a88882b0f4c1fccb590bb22e221c7c3d306af2dfc2ec8b5282ff103c581415d8b3629d45368bb314ed01e60008569103e40cc379815d02120fe40bf90332a0201e41c5839305ee10ac9ef80ea80f3199431d90330de60e8436282f91c763eb403c8ce1190905fe81986f302ba0e3c83b863b08d600043c18165293218940bf841506ae490c94b88e107b2121220ad0330de60fe43c18f1f0eaa104c17b8e9308590fe63328e310fee0aa46ec415d8c7611ac231881f0cca40cc379844f2a0200043c78f0901d23764718815d07f21b141c082f72a2a00d418f841507a62d8220ac783071e217444788bf116a218c20a46c5918e0be220ac7650ed21cec3a190530982234c2ec854717fd0fe62b586652a023a3c1fc831f15261f6c01a817b27dd0e3e3988733082a2c420aec15d02ff0e3c47f85d90bbe28b20aec665103e18ec231846b20661bcc1d0817f005e057478480d7231603a46ec8e310f1e21cc3aa835705f21d0c1c08765116638dc921921f0c4a104c36285b686af0d5c2ec85df148d1d5681986f30c76113c3c78783111e22fc45a886305f20e043b287690e76414c260874311a6177c517417f8cca3c24073817f0eaa16dc446c53d20a521ce398873307b2280a242cee7090921761e98a60903f000440f4859a1d251a49d1842c903f0f4c404cb270bb24e52402c4d922a2032423f853d01ce320a13ac31904e91f9ea7f805304291f2e3c58d468f8713648a8847f056614c442c47b789821d6a3d5c62123f11d6e39d905286370c6c3b847559e1251d40738d868e4b2a741e68ba48e030c5c13a46fb94be2b7c04e8ab88d93301c62284c518ad147e26980ea886f37848af4015886e005428f46c785ca45ba35ec6e715bd1ade961941a8d5f514ca6146a9860a19b62608f968c9f193c55186131529193e310861517f9190e3c188b88c47296431145b98b72300a301d2b9184d175e3bd871c8bab41a473b45d3966202745fb45c9856a3b8c53e45b98b762fda2d3c7330e622c922d2c7330e622ac22bacc2308b6300a29dcaab0c36314a291c72724051466616861f15551436534861b167513d600781e0897b2a9c30d8c4c89674e1c440433d95521884605427d84fa0cf2257c7851e9d05760ae80e91e1112b618b8280895753fc02782148947195435144a18a7a11fa24cc54114b5123e30b8ba88917189481d446f8e6a1e6212fc3050372097a223d319296510c62b994e6882b176458f43238f0a536a161d33506460b0a1f6c9f30c36292a191c0e5064625121f0d10d09b211fa1dcc46100690e8e4078764874342147b6871c86ff285c5f443638e7e29421adc7330e5e2cfa198d1ab223d054e3398152864f19ac2fb8ef285130a243414325a5461442190c22d0c0d054e35f815301263452187c90311e6181a179c743149d0ba60e9857909c2182a0b3c2e90c2e1cfc0b342e98e7e30a2173c77f18dd092e338824b028d0ace06a80d70ead054e3a786bf0e2e036c0a942ada9aa534ca6b429ba6560a6c707849f1c0d0a6e25584991c290a06a7e834e84fb09f41408c268517402447e4289a18e270a141c7231b9e1c72140c45308ae301a13ec45508ae2fca13cce2b1c2109b6398872f180d092632a81e0843f31443158c3c84331bb451442178dea2972105c77f1982162a103c10b06a906761cf8cef049606720f0c785255506be9c58f5f07fd06763be814719dd063e629862b187d06365a184111555059e3a18c4e82bb0c846ec41538ce234547438756828f135c391410fa6d2181a084c4df200903de0e5801681072894769875a80cb10ac100403b8e661cc43978b20802f10848e840018002005c01d821f0f8e090c0a98204807700042e489b51c8200cc018803b211e090c7648adb00f2054c8a18cc92a2e0e5c0028e6d04ce39bc173842d140208143d484131d66011c00781ff1d1e06e480d8fad114213549938b3d2006113c31287a111c2224c41b8683021e1764a6b403b936a390400f8031000217247ce8ca300fa03540698393085a3bfc21182010506038447c81d30c961afc6ec40178002172401d8065043e1f1c56d80f7009639bc17381091f8a0a44140842d019e035406b810d002e344c1cf80310cce175c37e8fad1bb61a2c6af90530876409c0a391630de2020a0a3c1471a320f5c18741478dfa020c0b683d7093e132470d40f780023a2c1e08c8f1d26335a032c0010b9226d476b828b20c6330c3bc877d074222ec03281a702ba16d2032c04917ae118c348403b8002172401d8065043e1f1c49c86ff15b6051c133804b1cde0b9c13e81091f8a0d4421680cf01ae043400b94c1203a104c689839f1d8a48048d780310bae081c0b390851e1e144407b816d07ae38aa0b6cdf5058a374a0b3c0d701a61bfc49c85b71d363e4426a80f707ae38ac2648e28828f1f1c1e08f3d06a9019600085c9136a0a0ca03838d28060acc3bc877d07423a4c45d842d035e0bec95f94f71d1e10544d88ce1091238ea01dc0010b9220040f0804b1cde00ec10f91ad12720a6c03f86ff02122b6c1d080d3021a005c4f7819d0a26086407b83d7031a0f7201dc00103c20b9c737804b1376172417a827900763b141de877f072e1de43be83a319de1ea40a38adb00f2059c2098eb302da3c8c24390851bae) (q (ReplayFast.packedGroup 6 0x2d2c2078a80961f2c3c582840916952c3e2068407161d288e1218a22875b1e141d64b238e8643fa131cd7704c63bf475644838c56120a35dce7d0d761442580cf1d16012c86372914a963f1d0c46e4b19971a47fc5b94ae3801e2b8a58ac54b0ea12c4637a8e24961b15bc06f4afba1d20a0246cd05122a202f482c813704522362571c78515c6536c5a04aef8ada043a574d05109b22992571c785159a536c5c948cf8f0a3c6a2eec8cf0bba4e6a383c7071599170e58c85c295c309c43234ad180aa0a7a383c7070c8f1e143234acd8e6e392a565c89306b24c548a54ac992b20382562c73f0b352ade18b8a2c956738bca614ab18f8e3f1408685128feb12a40418d02853b02ac3fa414b82962f3200cc02b00320a72557cf0f0a11037e22f919709ae037a550c14708be135c54fc3490a212a4600d81d1028a45ba545c6bf22a111ce2398bb7276d2a26056922c949302c484d8a49040129ee717800694ef072c7174a6b853e09547d34a67839e100a532c4a10e39298e26b803494c3073c68a4959a0b61dec4ac4a5d944629645134a5ba5ea49bc5b640cd80020332517d3f52826135c0cc4a2d9f5623da510c0b104020e345168a2e8c8f22049a981e08bbf07fc8548a20819b19d4066856982d6177c2ec94a689331cfc8448d0909322382066c5690c8e033228fc66b0a3d098e07484d314ae098a52cc1cf028a07fa52bc4d30a621422512ca25221a37aa52ac15f276d292609093d6948f203c34744ef89de236a51cd28127ae4a42517c38d085928b680e8930945304347674a27a32e1c7c18f80348a3f38bc28f4a2382a24eda50bc4d3046d147e38f871d2832147a4acc4d922a247cc0e98ab712b1285626c9151142a38bc23f4a1589b20734304480f806649fa374cf3b046d1056203888e8617285c67e40cd819a1ba433a816a83e708cc04b81f282bb104ca1140cd800205740668a2307c61b3c50a83d30b360c2c99983d907ae289c33a816b10121764407905d12c6283472c8414944f285439487e8942b00040ae830b019a19d41e983d914461b3c48f816b101217642b5905d141a201c3ed8ced1429288e397830b07a61e1433a816b06ae17642e3851d1691287e7f6905d1956235413b8700818b0704361404583b2056402280c4861719d40668a1f02ba237c2b6800107a6166c843844f1a7e2efc18548df8ada24648289059137a076473881070189203e39f87852412237c109880f21fd25064a0881e943f033433a800107a6288c2cd8a1f10e5288e06684d92966057250fc56d20ee52c484392a70cf654320e4ca7f0ada41cc0e480be942f0c7c22849bd8ada26f47564a15863e391a508c8eb1955283e20581e294031cec80748998e76272a2afc4d9019226a43bd890c89fb0c64817893f1e8208da066c67500020f4c27e8c1f01990fe67d89440819b0f4c01d80cd0b36099c8af8893116a395c0b540cd87a6157c50086210076099c0b5873508aa03341fc8899112619ac501c865116a2422500c16b0076099c39a9093112622d4495455f87a6157c53a49ff898233ea217c3a5085d27ee26083050e4527c600f898690f718c443d458788b6161a4a6c73b298521762f28e668fcb0274382455f8bb229b201dc03b00021d52242c27103c100ee03c803b000225342af403b87a6057401d89fb00f200044f88a6f16c612143f284ab0b36195c39f88cb16a91216000878311a2219442e809724ed00ee1e98001090a00ec4fdc079128317640b5403b800229bc3c18079007623444328b630b8e2c0c04e885d96c6250442e49f98ca624224f8c72f13e127d6717871e93e31cc45b249ef87ae27d207ed37d01f9020e0168082885f19cc217497b88ca32ca3dcc66f12f50a4614887b8828f19c40a346cf8ade1b3a4ddc7851ddd26d63c38e3892e725cc55949b380023dea4c9c7871325149e2058526936313b4524497b874a29aa49ac6631b5123de48188f6921b24d448647c581d225ea325c0d70f89077e32581de8b3f02442cf49ad860a1c1243dc56510f5263e8ca82152466023c05584ef046e24fc3be86bf039e273a255c31929fe1f9c255801b003e41cc4c3877d255e273a4c3c0c9127e138a4bfc0970db525f69e0864089df0c644d48401282a14dc277493d89821b6a495c743120921161c188449253546c88b491382a22852484c90523ee23fe39d892a91fb15ac4be48f98ef633cc2c848f185d606d246fc73f0c851fd600d815f0fe9235ea24908686070c0c47d804d0d25234e3c190ec8fc3145c1c6874504861f84761407980f200041ec83d302ba233e4048ec111934e8450648c78c3241f245dc34f084e114245cd22517b122864798a44821328949198109095234b4189834e81fb03f4581487380024b8a42ec6c509fd01e600080790ea9081e103898c903f0f5c1e98abe8eab0f4c1eb93cc8d8b151c9cf8b5480f301e493b8517004613c61c6828a871f104c7dc407980f20576000856880f3000436280010f1e01e44f4848511fe0e3c48c856d20ee421c403813308c6210c51381b903b233b41e987830b3620244478799117e2f3c45a87f111460fe40ae91930e7a13c40fa46c587a613f69908b62890b298c2ec841582fe29942068a7482ff10440bf438f953e00043f480010f0622fc43188a3071e13148c984150cbe) (ReplayFast.packedGroup 6 0x2f546c987cd201d172e133827116360e341a79195060a128e1848be8875b186c3078a8f17aa090c0aa914683770e6439780011b0e1e240dd88bf1102228c41384a323660eb41db826704e22c6c1c68bdd069e4654908830506110eb64aa81bb133a04cc1d98141075a2a3c32986570f7d128e3c4872f12aa00046c381bb117e225c462899d0b96128c09983b302820eb48af8be7151e194c3dfcbe9048608140ff8a5d014e29da2e5c72f0f122b8445f86471636099c1c69195164d161636283d3141200043628d8712aa1e244ce8bc90b0a090c5e18b1b0e6610340dd88bf111e205c47087bf085a172c2098be7211250a45368be88f7f2f745e18b1b048626741c0894917ce50a4536826701c21efa4a4cbc3133a490c58f8629144a2f522e5c243085a2f7420986170b9516165048bc900021b146c38a8f081e187c51585851636008c28b828717ba38c494e86d312921c9c5f487e7143e2e6c1e68bd492931b140008d8717ba145c182802317ce1e2445f88a3025e2fa43328c828b0b28ac5048bc9151e187c3628141081e0e640008d870f121ccc5ee8521104e0edc133942917ce16145f4866520661b4c64145858732103c0a087890c3e148441383b70e6622fc4518949025e464c2ae8561066a13045ea85850e8128ae5e58a0980021b146c38947183925561e983d114551b160008b5d1b5200045ae8a0916b21b741eb8abb02d61e0c0f28955169a00ec3988621050e2bf46d2888f117e22d44318b4d16aa1b1432c855b0e7a130439d90530b3525560008b5d07ae2aec0b58955183a21ca504c00114122d52536c6f31fb6008c9dd8bc1028a29641028505064d28260008b5d07ae2aec0b5802315fa1bcc33183d914121e0c4aa92e3101230742b58ebf0d162d349cf85a114d936a653685dd8bba4b8a251c7431c6e221c90f83c5094536561178ce08fcf199401383190c7609d405e87e69b271d0c5f342cf882e0b3a653c38d050e329a5afc7370dce2d7a5e8c119082e481a5a8c00116a20f4c5e84d8787a635fe56a83cf16b930466088ac29af30f3c5b34d69852609fc01a4d63859a0b8c64f4231847e08c22dcc5b917e5358620b8a189a8f1e0473f812d1aa9351602c805327f934fe25b8ff11d4934be1728d1984aa000414f44b38e5e12ca689c23707fd343622f846719e12c0658092428f8720143e1483d86321994913883c9947273c3be80c8907b051c67684fc87e3103c1cd81c1194620f426083f11a170c147cb4aa184fe2a843ed82c68e8b0e343a2436b8f0e0daa630c6e508aa241463086829a073e5c3e290cc99e71e2420788be950b184c5424ca38282070420c9235203d322e2088c14985f15ac231846b1525193605884bb0ada0b1ca7c864c954b09c47eb4a03911e280c4684a1f8046199405e915109b220141898fef230d27465038307143120a62b589d90d9e05cc82e858b189a04cc2278c2f00022e344e88c8b154a103c50f826702764b2c59d88290e6e225c6078682991700046458b8c943f1b3c4ec856b100e274401a8c2f00022e3482e813302e631340f2840f143e224444d88351056328c59d838d069e0c1418a949b1755328e13892ca943f15ac0008b8d0b16113c0b98c4d143e2cec607914a943f15ac61789d113b2162c2278173189a287c6298c0f1f9d287e2b58807000241740b2858b0d7e287c6518c6893a300045c6905d02922742617caf119e630bc680c001171933cea1883cf171930be6178a4a84c7136403a89592826098a1fbc3f7075132ee65d849f197933be232869299cf5344503498b8a7a3dfa364c6c91315335e398859899a3042c737915882234eec0888cc8999741ec6594cc9a7ba00d41498ad2998718ec9fe4cc1852611ac6824cb38cd209fc348410382062c5a657cc4d0b822f8a57dce7f15f532b65268c4d0bb62f8a653c47500f13296182812e9947157c13a4ca18e4e223a64dc4d92495042e085898c85eb0bd43484bff8cca1f0a48dc91b0f3d24ae36f892a900320041868bfe992b1ccc5824c8f8e921cb45f84c8397ce1d0c5f88b230c5209e41f08bd4963f2c6c3998bd11bce2c7c30b8bbb183a2f22639c6651bb131be3a4859a98d31364a884c5b8cba34ba416c44f1059037e33280df0de64faa06fc17301bd313e8359052986b1ccc1ee40df8cca1194731816f051a32d46b380df0fb530a64ac8074983f31a487f4c098a96302260ec6cf109a2f1c7da4c178cca454260ac73321f22d7a359c5330d651f463a187d098131b7c5914c0180421cfc3b283812a5d2ffea5481b68f7f2fa43df8b9a97cb1b9c52f45a98f0a16a25edcaab028230b25eccc2b02822aa25ebc72f281d2f36616861718a52efe63b934e977305045724bb7965e05045344b1584664b6a08ec481023a28ca192c3250aa11b563728b148c5f19c40e786bf027602ac10a43678f2a1b54849874328464244448889306ce38dc45a92430ec61d94317941e975315844ff41a1834229fa5cbc1fb06a12b8e33a835b089e2b8a5b2c15f170616425b0cb6516c22362125c24b09b2007405682831aee143c3bd84731f4241425b8cc510c32302a5a9c66b0912135c5a94b6587c22d8682c81d102a52d4e22f844c969f135ca094b3d8d9e33c4233815f0b252cde5c6861716e5121639b8484964f2b5c5f449019202)))) (q (q (ReplayFast.packedGroup 6 0xe7426484170f3e238441b88a7118229042ae84c1082a311c30581b912ae12da20ac5ed082a12da176c4170591058e30d83cd118a078c623414f85da31442188b410e66053c605854900022e4c3c48b411552302c04e861b0822350c2278162829f10c41768aa918a2053c62a80011682186c2088ae302c73fb461e85c117cd053e2188465029e3f6c37e89e71839053e21882ed13ce316426485d5183a10c42328b410e660bb45548c510c36104457b8383029e1d9460a88b50ed61e24453870d172613040b1805a829f11943698b4519de053c5cf47f583b2376a3f2c3cf15ed1f3620b84c921d91e6e314923d11fe2fc2176c2ed086330ac9608c5085db00045c9843107d20bb2218c00116821e6c3e68733172610343c48c5113ce10c44628baf1c6e256462393fb0c52104c5f8873b232e0c2c51182ec8863167420b82c91e3e30f42188c468f9b1e6c5a08c5901c22ebc25b878912c91e6e628860f0c2e311c615879b0ada1efe8208b608f372d0462c80e1175e13245e846c5860a18ce133826f069e0e3457b45cb8c3631422c2c40f29e507ee11987890372025c0fd8aa9081e186c8f244b780022e4a176c3d1149d0bae3c4841484771c9c76c422f924a38ba0abc157096d08a656f8b6704d62c92020c039008231ea113c3cf07ae2df20c1cae707a62af20a2c01d28fd011e1c5863305da0bdc17585cb12ce011c29e90991f7a37ac3c58777196e18e2023c09b03060bb403b82f70b9639bc1c6829b028a011c71188fb08d9051617682f700020e3404d818300ee0bac2e58ab5045205144b38e6f044e003c3468ad303a224d431c422781360bb417b81830b960bac11383c5045e109c6ff422f81360bdc2e5849f084e37f2113cdcd093e374a0d8cbe1118505164b38e6f0486161412181b1053605140aa82271d0e1104117868d08d908be56984270d8908a61c9824300ee0bdc4b38e6f05d60e340008deb045e08a4116823b00ca07fc05b814515a61b122e5ce6f05ee01dc1c58393030618cc1c6879a85db109c2e582ed0f7e172c29c809b030612e42538dfa8f7f172c29c809b030632ec2e582ed8a72026c0c188b105da0f1450d45cb84860e2c1c985cb126d1e6e29c8243126e08ec06c822900ca07fc05b814515a62aba319c243012a14d46f58229045e01941c683930006000411d822d11e218cc17b8e6f0d261b1603182ad07ba09c497146338486025429a8deb0b9708b40da45a98bca18e22c2c1a703fd128e9218c0a8917091407543f994ca1812186c30d29250d0e0af8cb4861b0c34a488b6b16090c3657a9491167d0c0e5df8c7714f107de0168f69119906ee64290531cce546204dc6c507a606ec00086c51b0e255404d830303ee2c6c0118517248e0e341438e31085a0be4121900883ef0c0c0dd8bbb0d8a25543c4832b081a0d0c1e3855117ba09e430c89770fde0fe4216823304860c34547809d1aae07dc67f844f179206942c943f98d8a10343c481bb17761cc45ee8619117e1ed413c83810ece41f4369873b0136364c39f866317d2414c8198edf27690d0e362840d013606ec5dd8731073225543c4848b17360d0c5478621013a22fc4628863106a0fe426086db17b90d0e195839907d20d0c5ee448b8d8a10341958303013606ec5dd8731133a00046c389550f1215445ee82790c32122c12180e1059243b452c8bd50e76364c98f8d9e89170cac5dd8a8f013a346c543830d08590c0e04d81bb17761cc436280011b0e25543c4841317ba1864181837f16360fa42068a8f12ee027443286db09820b2478f848b17a90fe63c489a31f72342c5f4437f8046145c923838d050e1f841454303837609e4209809b17761cc400086c51b0e0dfc58d8023071a0a1c5f383030da616621bfc1bb17762f7430c841301361cc436280011b0e1e24206888f11c243b4844873b1b262fa482986630de6357a1a1c78917761cc430c840d118a20d445f87b513463ee45f483050cca3e5c6428d5f0e762fea04dc1bb17761b141cc80011b0e25543c4800517c60dfc2518b1b0136104c5ee82710e621e242a486190592220478f8bd5104e189431583b716a204cc83b90c9179226d4547409b97c61b143c489550002361c0dd800506fe128c58d827117761cc41cc855117ba09e430c88bf0b522204259889711c2209c5f383b702660d0c04d8be905124dac227827d20ca2d421a1cdad05923cdc1fc8bd516a237e43c5863304f9026e13883c521222f9c20d8731073226744cd899712aa061c3c485490c3222fc2d48881102e1ed447088270c5a0edc0998585060a172c1c084a50ece0d0c3cd809b1dee222a2e5c66b085a1a1412389f48b0b1f943828a8f012e4c0a251cbbb0e620e345ee8619117e16a445188e10b0a104c216824302060c1418c84a28b0b487c876908917ce1cec4e58be886ff2eec4ce899b132e00046c382bb12aa103c20683af151e2c6c121838d17ba10b452c83670826107c2108be706fe0d3c79d828504ee04ec11b8b7b127e2fa49b68bd50af2074c3fa810e86ff0c1418c837e837700043628d8712aa16140b581bb081e10345478b1b075b090c51041bb8d8a16140b5839917c61cbc00280011b0e25543c481bb17922f741d688bf1102234444788a3104e21f447085cb076e04cc82e8b5126d64b9c5f4873b11be) (q (ReplayFast.packedGroup 6 0x23a484444bb882e0e743c88797097606e47998839107e229447485810f42191461144bb80c210c4117806d0486282a25bd523045e10c403081d300da2e54121823d24724434696930701d5123e0cd8cdf230d0dde2478ba0852324c4215806c846b0184218822f02220f2c00085ea845f10c4030879316660a44564822f019a23b4595841708d21e3c11a8d090a820f4c6a9837715fd11a660b873b00dd10c69e2800109f50f2e613861718990ee65d1861717550dae47991a700690a465978617167507460e8857b20b1097e1aa834f01562ada11acb390c2e2cb2117cb090c2e2c2a037c797082e1e7c47088372936097c799406180de00041e98772802b01840468014843f134c7c6905283bf461c66e86048223044410f86892826453c295925d0162087c11a909b00da04846b484bb02221a24a09806d229e14ac06089310ab2077c216421f8522044411a821f178602c460c847519ea10ac84d806d024208bc5118d490d2211845b48035062a098437e836b1daa3c84930850e86d707344cf91ce852308d4234422fa13601b409080b1149228e465981d31985044611a821f01620a449ee93bb19920444117801b19ea4ff43498cfd0852292211ac095019e037411a422fa7763324117909b024201b2117c22f085624c2117c111048a4eec14993dd043e08bc074823509d6193450542358ab2461a117d3db085233f210fc0b10cca5404234822f27d61a34088821f217a10ac122823d12620c4c07584d31a823fbc829422f8cca489ca80822f213601b40908235183218ec18b83b8846b54043448b4f1ad108be2158245047a11d449886890626504c6ae914e843f540433280b127764fac3468111217a10ac122823d126208bc53d87a527590446121811083f74ea458b41dd862a0c7c07041639542398a0a7c1dd0aa2053c0b18baf06d6043c19e823503ba15040008b931552103c3c483cf15ee0e342168c510466172c44587990c4a087c31487f1188e423426181b9099630aa0eec163175e053c0fd83110796279c1b5810f03ba0cf4554800117261e24628861b081e08d41e88a4f118a38dc2168685048e03ac264879d043e18a48868c4683f70f2c0008b9318a2077411a814f06d6058c5d7840106a207ec21643cb829e00045c9838d0fc90cf68178319282a26a40a384010a6e39a42cf423586d6058c5d7814f13ce1cbc3938c5518b21994913902f0632051c67641dd829e058c5d7836b021e0e8c62c8c0b0e620cf40008b931552103c3c48c510a9222fc45182350466077444583ff080218943bf830526da1c443068c46846b043c19e8c0b0e6200045c987891552103c4628e37117e1ed46288549029e058c5d7836b0746316419589e3132213243a790890c5a1d9c6cd841b083a08d41e78ee887470c64a0a89a90a6e0acc7348b1683bb06e4087833d00022e4c554840f18161e24628897710ca1fbc2a4873106d6058c5d7814f0466087426581f1185604cc5ad90770b1e311c0ee844f074e48748178c58821f0dac0b18baf029e043c188838908022e5c1b5814f021e0e24216410f86d6058c5d7814f17ce043c07381cb080231444fb83190a961d4c0a78163175e0dac0e58401063238c462883ff0efe13246ea8e01079635ac116904b1c4e18a4623410f86d6058c5d7814f021e316481783190efa3762087cbe707460dac0b18baf029e279c6288da1188e1b5c0e9877f172a043c825863501d50e8e1b58163175e053c26089a91302316462384c51816461c2a08c510746105639386291db10e8e0a791bf0de22f0c57b436b82c62ebc0a78413083e0dac62a83a318b21324393908911c2239445387b518a2105418287c10ca62f9c2a5927b0ec620c457b4415829e3144393851715ee49ec5f343a3863231ca1b5c163175e107c20980011726053c4f3867506d60c643198dd90ef6194c3be87750ce6100c0dc83a30e761c8420a898f0c5e074c0e78c511aaa291c62385911ade30aa20ac72f0cea00045c98aa9081e172c27a43a3829e058c5d783190efa100c329872f082600045c9878913ce1e7c470889312ea2bdc3178aa9081e172c876436b8cea058c209800117263164264908911c2224c920800f211223943da87590e5e53141d18d0882c7058c218836b1552172c2058417082a1f3487687990e7620fc6a68c84882b0dac554814f02c61c9c3988c59181619944028415188d10c63c484b686d712dc1b58c2b18a22f9c2188ec10bb6293a218cc510b8230f21b5c4070f12314430b836b086231621b5c163029e17b46238c510c2e105c203878913ce1b14605873106d643b4312821f0e763eac084931f1ad11b1626c9187182e1f147f745ed882e101c3c48163073a158462882ed27f618a44708fdf106e21dca4d923d060a1c0c2608f9718b110c639387cc82c700045c9840718aa1cbc0b18c470f0a0bb46284415879a31420b1cc550f0a10c46158c510e5e1054554840b02c5105662a843118561cbc20a856d0f0a00045c9840703c623143df8b70886312dc2f68c550e5e101c1d584150f0a105c362883f08623ccc09989d329951b1647487990f3e1e8430e873b0c4a2f7c6054431880e31541ce8431029d17b662a872f080e15fc3c2839d029e2aa45ec861f0f3210c6415883f076e1b14a4d441598aa316439486570f0a) (ReplayFast.packedGroup 6 0x44499e442383fe369c0e7842285ab1034242425384a631b2108c2110f9e0b52404c80928b1230e1598c86915f0e0c78a488b90ca22aa059c6cf0baa11940ac90870165221e4458233040a164c04b8d3890d703745bd898a90a7214c16282cb1901214e63f82dd1aa120162048804908b01644d94029805e00a400d8dbe9073152c04d481f8b82026a0fdc6650e3e31cc15981fa8c73074c31c4809805e00a445b8f888fab2d6c2c644858caa12123ddc7ad14311b2e20686ca8f5b0f4c3d647b992aa1eb600087c88f57105c3cf46438f0a190a14ad501052919369e3864c846b0d9411a43f7825a0fda3c1c73715491d162b58b528b0f18742c345978c26165a394c7390f551c2636f8bb288730e9421c46dd8c223fa235ac61127c50b1e4a382c68d4b251c54646a384ee1ee2003c74b000d0a2633a82888637036c18d43858dc20e12321c7291ca1177639888448b2f1cac90e451b8c3225da0a9c66b02a511f63938d08887319bc35a43a3a0ea2b7219ec66327ba1d4c0fb87ca82e31cc40b842c38002361c55d417f9ac632fc1658dc482e3152446340ff80022d5c1e98be2819b0cf41d140798e621ed44318897231211544fc403b80f203345c38b8d01fe2afc653828700761d1472a92e281ff0f5c5c640cd819a2e3207ed09f0f7501e65c685dd00f22e2436e874316061ccc3c1895d12c229d40bf80fd118a43b4591864317e2221c1ae821b01fe146c3ea83c510a61a8c3528439093e165c23e40fd819a2e1c03c8a6f26662ffc16180fc80f31c243c18b0302e2166c03c87e50eab0e74396c417060d01e60b882c300f105c60b88fdb0de6207a07ec0fd0e1303345c340fd8fca2c0c07e870900ba4ccc2b68fb514dd0b0e02e817101c2421c999407981fa2c0c0b889630e121f942ee92e310121d54843906502e601e413d86a7058505c6435817081fb05fc07e80e114e905c62ee81708e13166c39687830f3220fc08c417180f2099c5b18b031072166c396844f0f0629d4537817f02e204c426287090e162dfc3d692e29073113c58187830cca177453a886b16c601e4133883890d711949714839826227ec0b843698ada41cc6bb836903fa41623d6c8c517e2222431287ad0e1920c63c4840d100b1ccc46847f58da62c8a353c39f02461df43bc877f12a630bc2c5458184662a0a153c7450b7d0a562c087e6833b199405e8255033a326ca358f451aed067626c8327109e0a540ce82a70d4e1fd430547e9a77633223f2c00116920f4c5d545d38ba62a7236cc5470db211546b684fe895f195c25747cd9a9644423e4c8c9142517be39f85ee89f735dc2b6907309f641623dfcaf9079e166a3d2c56d20bd1e460ec8d7c8ee700042cd4759879e2e123a9d39d0d191c5e6bc8ade85cf1a241738d688ccf199c34846d78f122a122e5c0010b7f172c2df46cb8e722202362ca3128c227ca34fc14f15ce11ec56a469b879e297a326c23707f9192665581a08c8b0d541a780af062a00d231cc96b0805047639f811c8c6742940a745cb830e00042e54617a03a0d421ecc18707b200041e88b5d0bb6185c1e883d91a01185e52583d300022832306c635219117b671789ca8bd7176c04d43eba7d611944a388f88477152c372823a860f0c1c1f589a28b970f544f78c108b7f27bc3658a1281e303c40798d8c8b031994064827f0526540c2708034883f0c4420f840081674a4405992a100b513ee027812103fa059227aca9d08f62a3a14fc033003e0a7a170c0ab06a10b6e0008efb16d90b3e3968307073a0b3a16ac2db05aa33641698db885ab0b8416a8c9885b737dc65c82db1b55023e010808f012632c4008895089d74cdc5c640c78c92031a261cdd31c521a7c70a44b79baa1a6c70b445d90d618e2218c5e509d50f2e00d83a7139e02ca1dcc5bf16310dde02b809103f2048467491a884971f2422e423594fa260a117c7850e5e231208ec657016254342a0811c80df13643cb841700de1cec5ef87210c4a0c143d081679e7e526a07ac5730d1d017602e843080c31364681405d80ba059c030822f06562b2411a84d901ea19ac5678573179508d611a80cd07720ddc12543b9846a000439f87e882cf059c1bbc05d046a00041e98061045e0cac5648b47082e11a41ce859b060e0faa0b3c235019a018402e822f06562b24476824b00c20174117832b1592059a125c06100ba08bc1958ac906ee105c3cf806f11c212dc41b811882cf1cec0b381d104962a2a11ac23500022cda11ac05d046a08bc1958061278a2b241dc423580ba08d49e283cb08d22f321e5c22f060e0e6c20b83ea846b08d41e543eb8f2e0fac41f84c2896f312c30b8c24846b0174030822f06564f145648235077208bc5e683070f2e12dc457883f293512de5e683b9092a08ba11ac06100ba08bc19593c51592092c030805d278a0744a9186bf22a21cec030805d278a08bc1958ac900de0ee202ec00114b60f4c02e422f886208bc03084b7046a13648c389592a46077c29880b11aee074425d80bd08fe0c5c07a84f51ab600041d444f589b2256c8c380b108ea48cc0328cdd142912ee3be87750ce61c5c6ad8c1883bf02c46bb81d109b2454447587210ef61df43ba831320b2077c6ad8354896f0184218822f022201740668bea846b08d40668bcd0cae12dc25d83b88987))) (q (ReplayFast.packedGroup 6 0x1f243c48027140e10343658831117e0f3c413886510fa1ed44fe821b04ce0a3496581330936290c4db879b110e28ea10dc7310cca18ec819844f0da624243dc41a380021f24503840d04ce1b1c09992ca827f04fc03483ec827f02345268a4b122220f4503873300021f2420683cf13fa04d46148465141504d600087c90f12234443e888f11c202345268665148626dc3cd9243147606fc0a7408d80021f24488846914620234206840f080e281c4f987bb0162236c21384ee811b0214397867500021f243c4890b06d627cc17984bb0a3602345eb8881105622d44708895259604fc09a8bf10f3e086c3dc8219034643fc0f087650a9a150c32d835d1df1146e1b583ec89770dac1f680010cea339c13387c904de27f41c691950f760bcc1b589f30e5e1e24a6342f386d627cc2348a310e5e19d400087c90f121cec179884f201e19ac52184c10e3e18541828881112a12ec6738319139a1eea25dc9f314861854046882b0e5e19d400087c90f124b2c0998139043219fc742876d089e392483290c286d71cbc2348a3100d22f5c470822f10ea00fc9df41d1909e1c745d48a42807f01a400087c90f122444525803f148626dc921814f03a215742b58e49147e130450092e683a3292c4888001007e26dc921814f0cd6290c034904103a21cec8cb871d098217e43f193fb03721eec2098cea83a300043e4878917e101a6000891100ba292c3078a43007f136427d81d10ada00fc22f806915d223645da836b04c202f2234c08500021f24488890b08d210342078407140e27cc3dd8319131e3cec13384ad029e42441528367149512b618c866b0bda02247bc446988d211be30c8a4a88d31cbc00087c90f1222fc33a87b9043201e21edc66b01790db63c38fbe86d32d9c53c809d1609097e14387e6842f134c52b871c83fb176401d408583fa0f4c04241fd800200ec04281fb8bb2026a0fcc319107a07ea0d7c78508dd02363c292188117054c0644089927e021e18c86e8810b07e40468089010a275c4e380871372407c43e88e7011606bc4bc879d0e764fec20981fd282a427c4f541fd929e02242068733004906be0468089010a271c04389b9203e21fc41f8e4303f1022e04289d70c52271a043c08513ae0f644878adb12da271c3078089011a411c314887f10fa20fc4738e4312f2427c4f593fb0f3a104c39d94151062253a042c08d011600044b6808513d6021c4bc8e431076228c3884087810a27ac0d7892113ae03840e98089011a021c045873f03fa48ac4d284130162260420087a71a0d0216000896d035e24844eb8085042e0ba40e98959134a186481188651062253c18c898f139e1d840288cec842f085c4ee800112da06bc4908087011625e47218407107620d440b88630e0a253c4eb8085045e408c02e89a50ada00141b481d103be12ec46c4217800225b40d7892113ae022404582170222009c4d289790c32439a10bc1af124200044b6878913ae0234043894f081a1ccc10b89791592269436d88650a35085e044808b2062186423489a483fb0234043808b0db6413c38841af835e07e6000896c835f275c30d8089010e1e2420781f9129e07f43cc88d10e821fc440c8865137207d40d785ce83fb1ccc4a741f9881e1e244eb861b042e26e40fc885f10c620d40fe88be842f022404386f90e821fb441a81fd9c8625e40fe89a50e561cd44f5829513b907f62af872713d507e63c489d7011a021c04586db134a07e481e89ea83f30224045855f06d225e423290310e5e27720d7c44f011a021c045870513ba1ca423289a483131dec2b8856d0ade20844c3829d006905ae12f8bd3145902fe2848513015a232202bc057222202fc26c94b082c3024c04a80db01ba26aa084d5011ad212b401a40ff88764442009c5b71e2616ca002d05d000a03fc0b581610ad62d942c581f9029a054c0d7878b03fa352c0098108800b07e4760816b0ad62d940c4858b01fe05340a983a117021de41b680050dea22c42e589350aa2085c498436d81fe05ac2b58b650b1607e40a68153035e05cc45c827f06fe212a0fec56b0f16331c38083a883f303fc2b5858b1d8205ac5b2818902c207e43678d4b08c610ec3c580050dea3b820fcc0ff035e05ac2b5858b02c205345b28ec1006a07e434790e906da1f3428b85ca83f31e2c2b5816b16ca053407f81af006a162c0fe81a503f107f63c5856b02d62d940a680ff035e00d42c581fd047a07e603681f883fb15ac0b58b65029a03fc0d7803503fa35f488680b11a5a23fa0fec78b0ad605ac5b2814d01fe06bc01a858b07b639843f981fc87b715ac0b58b65029a03fc0d78035172a162c73d8e7103fb461c0fccfb127ba1f8437e41af8ad6036448c85e103f21e2c90240ff8ad6162c0a6816b16ca3b045ca8a4501fe33ac4788f5f08424fb49e340ff8ad6162c2278ec116ca06240a6802d0d9e118c21d8b810ef21e2c0d78d130dea16dc29780fe81072e5420f808283f30f6c2f941899d2601f4080820082d741740fc81fd1d8224d4087c617085903fe45880ff02d6364c13c8189021d085e1898cc7042d2526213834e8e0339fc3398700926b0e342e548ff9e8e0d52410c0330ce60c5c41048fb989a31141768bac91e300d467694ac9193025453148218e3e2084391421984321ee2463c52327fe) (q (ReplayFast.packedGroup 6 0x2bec61783a880c70f541e787c905e642a40c2822d23564b8a024c3cf07ae00a415d83d50f920124031806b12de026c37f82f30cc615cc01d81b30a9601cc6e1841725c62d2c617908680e70aec16582bf078a36b499d8cbc80d70aec37e4063879e10b40d2905d25c501261ea83cf0f9200e415d8185008322143424039823e049c09483d5079e0ef43e4817902f60f541e787c905e62bbc1f8402980520b3416282bf078a00e4024804102fe39bc6f6404180520b3415f83c5007201241e482c50576010464e8d5900f6018c5948b9e80c700a41668041057e0f1401c8049193a0aec7e2804100520b3464e810d02da033c16283c91ab208ac15f83c50072012415283d7256e026c0a7849f0f161ea46f9910f0ebd010601482cd057e0f1401c804907920a9416583d705760dc444287d7196210941ca955701da04146448c750082047c7ab8fcb029e1e2c3d4800101ea0bca020c02905960b3464983d5079e31ec02081ef00c63234104811a80c700a416682cb079232240db938a80930aec16f82511b5e0dc476d403980520f2415f82cd07ae0f3c15d804905be09446a78f3100f60f0401c87c706a500e66988d89068e00e46874049865600a41e483c5058a0b341ea83cf057601241a28349193a37b46ac8d171e6201ec0788d35028640746ba404980020aec0248c9d0f8e0d42024c427079e00a41e282c5059a0f5c15d81b102fe37b4798807b0696363c69b8d1d007308142254029809201ac1718c9d005210ac6c5402980020aec1eb804900d625c464e806300520e4401c817f079e105c04f8b4a8073198400082991e8619943a94029809201ac64e897105c60aec039802906560d2c01c8d10805301240358c9d057625c4039839507ae01240358c9d0576018c1718373186207a44b8809f196222146dd81b107aa0f3c01f80290eea4ea494984c9077a35cc7e5402980521c84642871f222e0a64110877b0d1e0ef2014d29309920ef40148bf483d30dcc3be885b2752132204fd02b12760ff201cc049007201ac031817f041a0b8c0d8897107aa0aec8bf809f1a6607940f480551ae20244854900120560ff422886a7101d018e024806b084e3272024c00101360f3c1f68ca9009204346e9854b007501261f682bb19521f1c68883cf07ae3f1403f80630092362c1028d33089707bc53c43f1879e0ee21f6c3d7079e000463c42d9954e31341e68bac80c7094416f82bb084a3cc40d882d900c50f8671785ed284a530a1b1c26b115d0bce179835d879e0d7415d81390b8200ea179c3cf07ae0bcc53c8ec125c50bce1eb83cf12de0d7417982bb03ca18541b1836b02e6417445b8fed1722113c375803b07c20f3409f43e19722393c181830d1d090dae1e792e286c70aec1eb8717079e0d7401d82f30c2a07941e68b4b06c62c141b48801060600ec2a285510de20e0c62f8f6086c715141eb83cf06c623943da86f1082a24ac482859b1132053a1b1c62907ae0aec9fd879d08261ceca0a87bf0de210521aec2bb07ae35fa1a0c40d07065232179c3d700021d62153c92909c5089e95384e48433110c22586d083a31e2c6e841c18f5a00fa0d1cbb91585060e3ac8aec827f2d2c1e78ac68273089c0c1408d87b200fa034c73f155500fe00087c9007e282c034808d0ada04d4207840713e61eec8ef88d716dd04d6525806929d228c430c803f14a21cac00087c90f12223c45f88b511460d8c84a86d3026a13044d78ccd0e1a113c9808a4c826b00fc5288a4b00d228c439580010f921e2430c83631416023481d862517e102365258069146200fc528936d148501a601f8a5100021f243c483630e4e01a45268135011a27cc1f6840f21fe21244168ccc826b01a410c408d80d2293401f836314a2000408e80e119ce274421b4069807e294400087c90f1201a40888a0701c21eec1cd8d61060d01a601f8a510e4e292c50580010f921e244f983ed0baa103c2c28799026622d441587b925961c241338525029d018640288650db500fe52580010f9204fc3dd806104ce00fc03481390832209c4f98a3b0c3e101c0468a4d0cca1e241f885bb110214845218a3f0e62281c2b98a31052609fc82c8c6907c204b4061406980c2099c01f89f300021f2409f87bb011a29343c48069146211bc1538a070d8a292c402813110ca0c1433686da80d300fc4f9813f0f76023452680010f92119403a8a43038201a44118875106a40a41828f970982411c5254069800200fc0d0808d149a119403082670f9204fc3dd840712224b2c09985bf178e1642030ca4b011a293401f89f300021f2409f87bb080e19943c4861b043628c482b8a0a807f00043e4813f0f76101c0468a4d0cca1e2452581a31462044450380690e6620c4175887d11c200fc51d806120661b4c3dc8c090a96053c87f873b03a1018600087c9027e1eec203808d149a068c5188111140e1ccc0348a4b00c204d42df41a380021f243c4808d149a04fc3dd8407149611bc10d87311102209c2df8287118a20d427687fd0345086e2a487310c7640cc22786d3135e1edc87f413f827e28c4237873100021f243c48a4b05e627cc2c28cf3116a205c43185bf00021f244f9840f011a293409f8a3108de1cc412f821b140e1b1413386590d520d02179c13f29d2292c0468a4d146211bc39886650002) (ReplayFast.packedGroup 6 0x465c0a78007201e00242818001170a10341a28d5d274e3ad410281cf026600d45708a5500b90d1611e926c8013272409a85131d9e08dc0044339939204d43b185410a263b3c28480ad09ae134c11b830a85cb272409a8147013e1d8c2a085131d9e142405684d30ee1027e39d8743013d017e09a88b50e5e0ce400e801b003e2a245e980ad05ca01642a0805f03964a4428887631aba1cec3a19419013d0ce609a88e1116a19d44e4833901c234640a3830b19da104c20181cf1a2a1cec3cf43398e5e272409a80b1023a312418c88db028e0e046768765139e1cec530430d8a8e026a0fdc8b7005e00743678e5b062a23c44a287d4838b1b4c3c79033189104d604d81fd026a311439780010d6207ec372830d038a312456b9343117d071618681fd026a311437281c50e5e27240008b850d6207ec62193430a9622fc1e885c121fe01e401f8c330e7628445fe430d83fa04d462286e5038a1cbc0008b8503f62cd4138870705c707f49a141c583fa071209ac00103fa060c0fe81fb026a07f41868bfd01360b8c35283298246310a171c09b03fa1bcc0a782e318850c863a194c685c707f41718b350e66000435881fb26823022186c1fd05c62cd455180010d6207ec62185490c421ccc45f8d570f6a113c04d892b1cba053a171c30d05c6008c143851709e2491a171c1fd05c50c360fe934300021ac40fd830d18921c9c4628889036e060a186c00103fa272441e8ba7061a0c1428b8182861b105c5c28fb9107e060c47480231882053a0fec09b07a600040fe42f788b61a042c3413587b204d2179c5cd01350b8e0148aec83f70004171840f170a07ec01d42e395460f4c53941bb8ce600bc18f83a5035a02f4957407b95860c340dd830d0f1224cca80832b107a21a4013829515be1cec398864f21da0bcc5f8841d0836026c7b0807b21fd06ee0dd8af101361704573817325c106ee56f809b0a8e2ae439c8ac30f12199417b82f305c622fc87f814f10c61ed439d89092986113c229831f1a0a2b949e590730b221ddc0dd42f38136151c39886d3059a0bcc7ed844f00022b0c3c4830d111e22fc8768d43116a218c20b80970ece13e456383810982236c925430d881a101c2078ab9158e009c52f42f9823a038217bcadf0c322bc217ac66b000e465c38f945327590bce331873b0e7e2be4642832920a50b8e55c8ac3081a1e243998b2285bb10340008ac2859b1b7c376814e8597129c04d42c58972026a161c73f18590afe22b809a856f13cc60242a58672180a147c73f1761094e4a0830c84a30c4c9d48350838f0a3c0e3424b873e40ac2018413037235ba116c13318f908ae3c38629045508862a88789044231aa0fcc161004e07e2115c5611fbd08869cf803a83d31cfc0f4420d82aa25ca104c3eb20ae119437e828d04f60f0c5e041e99152238c96c8308836f008c28b8ca5029d06ce043866b127d028612580a0835b0e945c541978b8616e20c2cad9058505fe39889da82f72eb41388b4a8287050c261417984f60aa417c416d85ee10b20b5c2f51fb5029612280d3120634b405288ff02d5058e1ec81c0828712dc34c86971b9504a606c80dd0c81049e1528ac2824717642e68c1a81eb39bc07a411b8c521eba086c4630ccd03d6085869281e315bc79240ed9cfe2114568858e810b02141b3407b810a507a039c0851dd101c60cb81ad007d01ae159874f1fde14c4038895a8093074c5ca8111004e0efc28b9247050e0c5405588a10d2100e683b90872966048c5cc4029800200a41e782bb06d600ec01c87cf1e7219bc12e804880730aec1b583d5079e1f240148039048605547608e2300d610b42118da7030a53ba01cc3d7079e0aec1b583d50f9200a4a29931314f200e403980d501da01ec1a78351162e220c12940ed8e7e1d0c2cd809fa986053a03dc3cf07ae2c141c18029262629e401c8c6507da322a039c3cf07ae00a49898a79007200ec1b582bb28a60adc8c182b1069e0074017866f04ba2c1464a83031a2a23d41c1859b02721cfc3158c6517e100e615d94530e760df411a918315824a141a78038809323d4024406b86f60dbc216403999162c12014c3d5079e00043e482f300020f5c1e783d50f9201ac01c841300521b4c15d856d007601ec039809f0e2e1524398859908fa11e40a7859b0e76272c58283e907060c0c1b480bb20fa31740d98c5e813f0f3c000806b007615b401c841300521b4c486809b0b36152c23e407b879e000415d83d50f9201ac01d856d00520f5c989861902aa164438b84650dfd01ce00083d5079e1f2403582bb07ae04fc01c8ee500e6078c4b7822f00f62e4440e8c950e62058c38b407b80020f3c03582bb07ae04fc01c8ee500e6078c4598e8f007600a436988c5013615642a58c63058a1da2039c06b0ada0f541e780010f920f5c15d89010486055476085de80d70f3c43940498136170409c403987ae0f5401f8039057600a4024806b19a206d2035c42b009301ac15d83cf085a012474b905d10e5012601c885307920f1c024406b80020d72031c81f007500e600080388093327c16e8dbc807301243bc8777007200a41ea83cf0f920aec37f86fd05e610cc85483210309012601482bb0dfa012415d83d5079e1f24179803900c60f5c4b780290dfe15cc331843325c63ed49129087000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa482881230226074422e403980f603d4a8086650ea64f7447980231fb640cc09a80311d52060c01c86050c0e137c74a8d4680733eec46680050071060e03d80232066044c0e885510306067604d81371f8a22c20c1d5010cca1d4c03d93dd11e63f6c01181351d5218144c28606826b23cc01a8b9911ee527c0fb845c81eb157c14a407ba06619943a99501030604d49f4819d0226077466d80f5006a492c7a18a9b07fa3a9c9da841303a61cec01485a500f6294c31188d281eb540481986650ea6060c09a93e9033a07743d28fdb064e355407a878b1cfd03d681983270cca060c09a819d02264ed43a68e7d046a3cd483b8ff9013610b42a880f5116108d604d91ab0aae3a3483b88b11d2e39bc216422d872a10b20eec02f19222e7a0cec183026a4fa4a809323033a071664b8162833b060c09a87a52a0240cc9f48bc1038a19943a99323033a261419341c5a06619943a98183026a4fa49919501178206741938e7d09be0c3c2ab809b1d1a088c2168e6f11610676a80866519da1f2c95d949f12f9060e3328753206654049dd84d9033a0c9c9918a0511e6243209ac66520661e946af87c520a63e5c302860b064e1d2c4a183fb0f1625f2091c71915d61ae2089c2350d5d038e10083ef06a1017e36f809a801300241e9800106ad002609a89c900122ff402f8c450f0a1cd400080e30226060c1ec838d007e090c216841302463c7c87691c30e761d0c39f814f18921e2c0d9900f1d1e0a9a091c0010306044c1ec803f026a090c1c6842d18862e1402f8c451392101c1d78ba7152e053c0d98c490daa026a089c001170a017c6228b35081a038c0048bfd0e6a1e1444088950136115459040ad88aa026a02fc00100be00245fe8135015a009c62488c718864d542a48113050e008c92381b7029e025c45688a710ca22d427f873d089e2f12089c05f026a02b40138c4900122ff46218549118e044c84a88b31c6e4dac61980050246026a089c3ed15d902b60048bfd0e62060c5c28ba7080e1ac402f800917fa0a1c0568c49038a199448a809b089e280c071c00926a902b602f8b85174e101c35880ad118a22240db40ad80be008c0a7813500122ff42c180051866026c0718bf91255017e59a80ad174e044c62481dd0002017a0eec11318921cfc59a80ad174e10243b582ce82272cd40568ba7081200241508bfd18864d542a48113117e086c43187b51a061304455844f1fb61b4c59185dd029e1bcc576411380021ac2056c135015a038207cc0e3013502b659a800905422ff404d854700021ac45c2840d015a053c1669355164502b659a8001170a1ac40048bfd0136151c0568aed0de24d541a040ad815a104c59a8001170a103400482a117fa272409a94290de6099c1468fdb0616118c9328c1b0f8a3e5c829836d07a20c143a58819007e0cfc1209382815b2cd40008b85081a1ac400482a117fa060c3798fdb089e310c9aa89af0f6e43b202fcb8507361cb2004c009188a017c09a811101c2017c624873f026a00246228111166a2f445d3405f826a0024622805f0cca085c0888b350e6627240008c430d622e1420680ad1c8a2e3a056c09b0cca053c23f8c0909ae082402e405f8012311404d84650651002639780091126017c5d381dd01361b9407c844f0cfa1a0c3298267015a09d459a40f983ba017c5d3813501f22cd4058914f11b6044c19240f981361b940ee805f174e002440a88930e5e04d405690cb0d06053c22b800718364dc45c2835915960f64099856b007e03e45118e231452025c4e48135046e0c2c1d18147135a2e12102c3d1007d077602f8ba7026a31240ccc05905f1017e00488a7026a017c6248495166a052e02c811c80bf002441b882511261cbc09a809b0dca017c59a8409015a1a0c227845718364dc45c2835907b204cc01f89d31e6502b6138820480bf017c102826704de02b4576405f826a02c402f867f0d062e14329844f0832094411640ad826a02c493b405f8d06113c517400980120166372809a801322d4397813500122e9c02c805f023a504c2d1914f1892099c2a087630e76027c475831318fa04cc02a8a2f11922e140a6840700ba191a02fc009174e23843c28b3500022e141cd80ad0e5a017a056cba7170a2cd4204872f0f0a04d418283d9007e526c41d883f102e1e64382805d012e388a02cc009174e113c056830500b22cd410284092296224441a949a80b302b418288b505ca00245d3872f139204d408e91871892135c18b805908ea06641c6818280b304d4058844f04ce01643418891106a0e7420b8fb907e62e140dc814b0405054e47087aa815b113c45a872f026a02b459a80b1023a0d446248381013e1d92056c009174e23842f7805f9892027c3d54009916a272409a805f0012077404b80ad0162141459a80e1048a051c3918ced14ce054a122c44f060a1c54102c0011709077600482e5026a2724a86850f189207746a08205063a0d140754205826a0024172950d1892350428781dd042a2cd439786751392027c3b28381068a193400880eb0efa1bd43a6871e83bb085459a813501aa08140ee8673074a027c6ec931b16be2bb2102ceb5048a073c889820485cb113c39785411ca642543b1847718921cec807814e801304d439789c90b462cd407082e503ba0c7419c873b0e86) (q (ReplayFast.packedGroup 6 0x184000818d17622d0c204859b10a2020c138807b03fa2aac1cd878918a614ec3cc88c510560edc5ed83cd021d01ee0fe800100f61efa09ec243026901ee0fe8c530002166c5a1806110a21e240c68bb108120bb40048135027a30fc2ce805d00f60fa2030c1fd0002166c3c48b43031a2ec42048061031e0b9499e81d11e3d0b960fe8c5300ba183c30c8009245e3032030c061027b07f40c681d10002166c3c48b43176210241ec803f1d824cf402e8f1f027a189495e923680c307f4000859b00c22f6c28c818d17622d0c204833f18a501860fe82e5155600042cd8789031a2ec45a182e9181a0274629881f00c230fc260905d143a0be2174c17305d10b960fe853a831b07f4629877303fa0b94070853b031a2f6c19fc1fd07321e245a1933d11020f3c4138af9076e099c138808328520ce604d8c09029d0b960fe83990f120b94070818d155614ec5a1856b06521e64415905d02660edc138808302e63034417858a865307f499e42e583fa0b92193c5bb187d0c762de809a8637055401f430f8ae60c3c9668f32861f101c3b942f983fa314c00483cd15550ba60fe8c5305cb207c61f42d98aa60c0215ac487099e4f4a159c4610ccd0ab67d58008854f15b400442a3a8a60ad42f182a280971f1c737804b1e910a96335952501aa039418e89f485430e44696823703ae1002050c4f7014109d669f809a84c71e34494425184c60022126c3e5001108e68398008846b144451e851284574fd46b341fb862e08e20fbc605001106868d5800880af06842b684fb00ae07220f1d4e114f1048e229809a821f078c004408383f60eac09a8c4d0106207c61d4083810612f408782d9001200a457a94d70ae6043c5d681fb080e1e240f19077143a421c46288070292111c26c8b990a0a214413b92768107043c5d68417189a07ec1cd84070f12020c760800911f6309c11593fb0ac2194c470883710ee3ee467d83050e0613043918c56821f07ec11a8b3f03ee020c25e8aa7049a15cc4ef83ab021e443441883cf0fde2bd413a8c270282048c26c9059121a2ab40dc8deb241e2a0a091c1f701062a9c13a8c27028212f411a8b3f0756043c1e78af504a231344ef824529ea238441887ef049a443462b8123213a42243128413211a10b40dc858084eb07dc04184bd154e277c1d5810f048a33cc451823504a22cfc62694f511c2023412685731956237c00e802f074a315c5e78632846b07dc04184bd154e09342b989df00024a145c8810f046a103c8868c570a4622fc44788a311c21cfc3ce90890c4a104c846860503ae130426a8d2d0e22167c85041f7811a09340fb82ac84a326549428adb011909366578c3a8483159497387a311c206e443b89ff194508d62af810f826a313408782f3184d043e2b68083154e2e442079285180e12f46269077210e201c0998149089e08cc11a86b70f321fc42078029021e2bd211acb91081e4a144ef88d50a9226bc6ab84c101922cfa119c56d0c16210c0d68b98821f06e40fa81f1012e02741198b3f071a043a071c0d50635020e000808301c62b245d68b9107364a146268b3f06b61cb411a806f18ad038e04189df189a09045d681d301c20ba40d68001026a090c54882f10069020e07180010105038e000813500520eb457a40839722277c9428c0704da04d4121824d01c62eb40e9904b16de08247618bed01060a92071c243189a186420391e3118a218c41a802915ea0e34216841312ae038c0dc8097127a182a126c56d0ae60a92122c35b0a46157c1364241980e186459f8857046a26549428adb195908d620b840907c604f447d859d1e3e06e49de8c3a8413074c18c84011e76192c11b41fb80022e420fbc09b1d8207dc7608aa70ad64d2424689df167e10440fd8fed195650c44038809074a4a145e7814f191e06ec62b41fb891a08d40a7878b0d923b04553856b189a277c0fd866b198e0e941cf8cab250a301c2a282090912070c934817d1d3618fc2f684dd167e16849e941fb9d8212344ef814f03f60e9465581f7046b3134603854510ae1f42104c9df1956301c7608aa7130e23f42d08b3e83f715ac4ef878111aa16320fbc48d001207dc47082d90f421e74209873b282a427462b41f7989a00244ef800501360b640fb85db149a07ec1d28caa83ef00145538001250a2e44136858483bb074c126840083a3105c5d841c58bfe026a0cece9f2221060e01d8a791696257c5be41358ad20232091c3931bd60e2c11b81d70fa502ce44180b2817b1aec2968c3680fb11944a388f9042e082426b847e80f7388c0aa8ec104862b24839867b2076011c746842c8073002401c807b24c6321481993230cca3f6c04d806b05663f140ab407b80f61e9403e86650ea63f6c5cc83f880fb01ec3d2866500fa18148198fdb0c0e351c0178ea9006254040e2878c80fb00bc3fb9501206619943a980311fb601ec75480bd03ba048c017813521320acc3ab830100fa039464b8640826b02f4091807b0f4a199438f95011fb63aa40b18031005e325c3ed878d0c82088c40988588247137c44640bd8cca1d4c03d8fdb1d52529401780312a0232441d09033017a15440ce40bdaa02325c2df407b8cca1d4c819950109b2305c05e825511e6128482840398cca1d4ca80800900f64f7401188f30072001c26c8c17017a) (ReplayFast.packedGroup 6 0xedc11982710372020c0fa84631a920cec04d827919da1da447a82cc852b0c3c0e4837f0106091418d90771fda4c5c04d827922221b942209095019200fa122c62b25ce4dac1e9873b139600fa0e4c245072a0a54050407580520be2037d0830135015e807814e808b01741ba809b008a015c3698ce50599015e02282e306ea01742328075007e15b483381330f261e5c39f816302b6398c1d1826700ae1d8c45a88252595015e2b6906702b6026c48c85410a96354c22383e6808b000409a82e300ba41dc171805d06ea01bc0008045007e020c02c87930266056402b839d015217a4209849880af0b8c1ba806f00ba0004022803f0746020c02c879704e2457c44d882b259501162b689190abe41640e489bd008a015a037c39f01060dd4171806f007e105c04d87930dca1262223d0671cc605245e040a989aa541422f903b015239c49934435882e06ba14dc29b0135055e0ab809a879700a4046422b864e09c419c4121837602540578505006a08ac09083ca88573f8c03844258ad649a2211c18f0b3a057a20ec0290091106e1e681ae88330ba41e681d0870f00cc32441fd8c32167209dc13b070e19120f1c1fd03c510460fe94d8858707f4161440b83fa1af2041c1fd010509160fe8244830707f40c142dd83fa0b7204fc1fd013d0a3e0fe828e87f307f4392412783fa049a0bdc1fd02f506de0fe81b686d307f41b4413f83fa04fa1f9c1fd0e2d0fc60fe869a80e307f4038406983fa01a20d1c1fd03450fbe0fe88c687d707f42e9408f83fa023a1f3c1fd09d50f7e0fe869e87af07f427a43d583fa0f9a0a7c1fd029d0f4e0fe84a2845307f411443c983fa1bea1e3c1fd10510f160fe8c94878707f458743c183fa2f921dfc1fd176d0c0e0fe8302877b07f448043a383fa4c4a1d0c1fd0ae90e7e0fe8810873b07f4286427983fa09e213ec1fd04f90e560fe85a684db07f4136435b83fa0d6a1c8c1fd181d0e2e0fe84c8833f07f40cf438383fa26821bec1fd14690cde0fe833686f707f49a2437583fa4c421b9c1fd0a450dc60fe89a686df07f44b7436d83fa25a21b5c1fd12450d9e0fe894a86bb07f44ec435783fa304a1a5c1fd17490d1e0fe8c38868307f45be433f83fa2fca19cc1fd16490c9e0fe8b66863707f45fb430f83fa300a17cc1fd14bd0ba60fe8a9485cb07f453442c983fa2d2a145c1fd16e50a260fe8af0840b07f449941f183fa2cba0f3c1fd167507760fe895083a307f45ce41af83fa2e8a0d4c1fd1501063e0fe8ac6831b07f456f417f83fa2cc20afc1fd15cd04f60fe8b0481df07f455c40b383fa29e2046c1fd158501860fe8a9c809307f4572404383fa2a6201fc1fd008600fc5d8804905f1010e0fe809b00c2010c629403f83fa018401f8c530136010e2e68c2d000a170461f403f83fa314c01f9211185900fe0fe8061007e02840008523027a398c14387be807f07f462981fd0002166c5558789081e01249a183d1007e010c0dc800913da18a4164841307fe0e940468bdb03ce22dc0bf8c0c811b07f4000859b0f122aac207804900c24d0c3cc882b0fe20e641db87bf04ce0e342168b1524ed010e0fe80010b362aac207804900c24d0c3c48009011a314c02182c90f32104c3df87f1071a483c0f8404383fa01841958049001200042cd8aab268602346299237008630b40508523016604f2050c1fd27fd010e20783990ac24704012887910fe209c437871b0fe20edc35a8677086a132c0fa80430b9a0282046c1fd0002166c5ed808d1556103c3c480492686231443a81330012314c313905d187d02360fe93ff03fa00042cd8061031a148a03dc8751c6e2dd43d0404983fa02340fe83df03fa057c555804901061e14077807b00c227b456d859b081e063c6068c530a76026c01485c118122be461f814f0d4632aa0c7c1fd02be2aac56d859b081e061c02480830f0a03bc31081af035233cc415889510c61ed46298399031e07f42a4815f1556012404187850352215431080ef0bca0184195809b1386170422a8c09122e28dc4828f6706be1fec25f418f876e04cc839844f0511057e0fe807b00c227b40e98c53083e2e540c780ab068a41b4075815f0c1a0c9c616418f83fa01ec03089ed031e18e45b7831511e5063e0fe806100f6074c20f8375172a27b429a819b046e01b40ee842c809307f40c7807b00c227b40148af9071a012492382870a2e008c145418f83fa018462980ef02220004555853b0b361e2420787bf00460ce20c6c1fd022204cc1638bda81df07f400087bf03fa27b403d8061048a4ffc6299247050e026c05480af056617042f480ef187d04f60fe82050b3501ee0fe8bb1027a2aac205800100f6148c0fe8bb100c21efc0e8851700460c140a79223293501ee0fe807b027a2ec4555840b0a3230b43c388c51c6e20d43f18625061e063a09ec1fd00f630b43c38bb1118e0174172800100c202c4088859b080e231441a813d03190b960fe807b00ba314c4638c2d0f0e2ec4606854902c6090c000859b080e231441a818d012e08be0918d42831b101c3fe820080f707f45d8806100f6000400288c718a6166c61f818f0f12101c0c68c0d0c32152444385c506350636030810f80020444a85813480f707f45d88aab081614ec0008a0f0b3608bc3c48083118a0ba49ff406183fa))) (q (ReplayFast.packedGroup 6 0x7660ec800883a7074c00442f78af20022167c57b00110b1e2b98008853b1cd417b41b3924a06ca00ec01d1a890a5639390948477008c19e40dfaa02037a113c671161908262958226805b00b41c341f9924a17b2071c01d01c5077e2bf805c8227044c2e441c38f16070a078c46301e105ae332816a839b0e0c60041898f0a12ca0aed52514b9054e239846c82971024167411d812218ba07cd525144d03069bc84ee81534f1c27e40a5aa0220f203cc079158a030405280a9010600fc66684c10cae07ec94288bf1146223c470814b213a1eac31282c91b820b8a03cc1fb014a02a494280c1117e052c041811d0166026c3728079064e03e42af94c7059104760a5836f04120b240549285014a07ec06088c5106a04746a6809e823b052c1b78209059202940549285018207ec447815281830574022814b023a062439d80a9010607ec05884d91aee461c22785410a62026c3728763116a224c3418267018211d208ec11d008906260228189023b026c562803f0152020c3728375023a0c9a0c4c04502960dbc0ef815d864e186401d414d80b22b5a0a5c03b00120294054928503f605743078629007e223c4709243029e052c39d8bf0829702a494281fb13960bb416440a58152020c052800902960c9c0a683bd007605743148549007e1ebc410814f01360dd42e6873b0516403c14e8ce2829b052c19380a9052a020a0a5c0a5001200ec0ae814d007d02960528327029600ec0a6c0f50481052e05283270152020c01f814d02960ef20a6c03f014a0c9c01d814d039a0d042b986050c4a02a40c48082839b00ec05480830c56062611d809a829b00ec07c80a90106130452088a311ca4b9c1a0814d0a1642320a6c4d109aa1304041836f03ae0764696813b0c8a2b04133883281f31cec3a18ac5109e053a052c36f09da07e407c83bd0076062439d8ac5298623ac189900f09c2137c05284a901d60d0411e81cd05e207fc01a814d0b760a2a052c4df172a466405241898152062404141f9864e02a40fc8082852b0214562818883f3053c3a1818881f30c9c054808301f206261ba809a81f31cec4e58ac4815303e405440fd8c6203f207cc023079502a616380a9064e07e401f80f9011a00ec0a7865d0e860e1207cc14f007e19743a1832703120d0443d800901f223949218625052a0c741454295850e0a5481d8b13013613042a38a3281f3227407c4189807e0624143814f064e15cc1e284c116de00ec1c692470a2e06dc7189009114e0bf445a86d3108d0f168c988ad10ca491c4bf803a858f0b1c1de803b079a0f1414543cd8afe4b8a163c2c7031202a41939221051618740fd88c5106a223c470803b059216ec1a084170ffd0b1e01d82c7078b00149cb42c7807602a419385490312186416481fb0166207c1a0809b0aa2283c20b88b3118a24ac633814f084e3a3c7728fed0f162c5c6ca8d4b0b6106260048189007502a61b7803b0312002497194f9058e02a43ed816284a31b4c370833d029d08ce088808283f71cc440e832700760f141b7872f010620f40888665244e062440f8009068213640fd87c311e63e3c401823281eb00ec1e680f5078a1cbc0418465031209421e6c6250c5218ac00483e5068103d601d80f5103e05cc1a040f58076026c2a58083250a1ebc0a783cd07b600249cc803b0c1e0014059851d01e90f6e33584d90ada157c46c80050f1624b21e6c03b0136152c04187af029e19ac1e6800909b20f6c2b685f720b223643c58942879b026c2a580830f5e053c37292850c1e10ac2e090ff0682027c3a2878b0ad643a41e6442b8136152c372836f06060f0c755809f063e2cf21e6c36f0b820d042ed8c9703810e8e04d86d30dca4fac041439f807e2f44164436d8c320a220f6c0b3008a18a40ae8527007e03d607a82c88313057401f86650bca0dbc0f6811110420db41dc8189073b22e42c5436d83da001497141ed816607b41e682c884830bcc14541ed808a03d401f815da5c64db419386290136152c20a823b0da64e44672808281eb18a41b78319010a027c12083410f3a23844728bd70f6a020c41e81f904be0cf45fd8326810b0f2c18c8085013e03d400480cd0cd6032426081ed11c21e74314803a819b0e348ca82670632145c041814f02ba0332042c36f01ea002418c832b06da009c0418f3b131e00ec25682670c52053c2a7808483db21dc07a80090f2e4a541a081ed000a0a2c91e803a83db21dc430836f01ea002418c80b30076411c0dc81ed139e100420f86db0efa1084193893f1e8203aa07ac55f01e90dd637285470e62232c48288b31c6e1154240803f18c2099c32984ed06de0a843d582c885430c648ca893f131e0a844f882808583026c3ef86e5010507263c4836918bd03d61ba8215138208248049195020a0b0418c80f5127e4ea407581d7256210ac20040f58392011404b80f504da020c335814f0db2026a1bac16104120dd413380f50106072439890350e76318404d437584ce03d4041877d0cd640bc0ae814e85c719443e0429580621e420e4c1c900020c9a119c57326390726174804507560f641f981c103920cfc179830e83930e640e4840f0f120c3c45f85850f6a238414a8339081e1e243cc882b11a21fbc18788bf0f6a0dc411982cd903e0c6a119c40f20ee3fb4099814902b2) (q (ReplayFast.packedGroup 6 0xcdc4dd40478486058a020c0d7004e038426984dd0a5614cc6bd842906162e0c3d981c48007009c07080b101120254043820105e2010483f8003014e04046108443087a0712001c1ad000602dc68983a7017d0106013809501c202c404382f103fe080404480d10856034c07b8421278202dc18583a70d9e05a402080470859034601380e10162025404381ff05e208040d6808901a2029c08381050202036406d834305ae0494220843f088a071206dc02701c202c44d583f508260e54100809705e206b4044809501b6037652c816281b711cc01a88ef0d7e11fc38e878b0d721ab4360837b089a3274180844f051206343d0854923b613fa06cc027012a03840588087040207fc17880d1020a10b2068c027012a038405880eb016e344c11b80f7074e33b4367816904622f2a04ac16101c102260448095019e036406d80dd126e0f6a044c02701c202c4044838507b60f3429e85d68163506420184010efa53aa044c02701c201fc0d68087040207fc1788cfd19da00d420182ad023e29646ca81c102020602043c23d091501fe17b8375079901b60cf90fe80cb020c0a784850e0a0adc3c14027804e020c036803f0cae01940e98785083e2e54060807f0826021c1ed83cd0c4a04a42ae877f05ee0b3c7ef88f1038e0e6403c408780fe01940e9841f172a030404a82370a6a06845e5407f80ca074c9bc83ff0efe048a036c06503a60c646518401012a0e14043406581a20224058807f00ca54bc036408981a2009c0418473011200fc39f811d061e131407e8a41199a0d1c4548005112a21bc1d082db237a1ad41338133076a41bc03c411d807e009c04186570f0a18a49b6811d0636001419f856103160c14199418b8c5210042018413072e3f7a08ed36d0aca091447088a7118217f43e0408981a20c644e7816108021df404440d1804e020c04881b9033200a4144838d01a20c3c0c5803f0632047446d82e101121a74216418b8e5e195c0c5873f098a0dec927819681a306640148289071a009c041807f021e24c401f82db060a0e4415f80d08333009c04181b9033600fc0cc803f0c1e18a49b6873f213a1e8c470831b10ee00148e0833e833718a40dc819b13525054260873b208e21f4473879c8337104c0138083131e06cc1339423029d065e00282da8247107c5ca83cd0012066c29a8201046e4a2420040c1858e00cc004406d816200040368203083e2e5403282430852123c73a88ff07fe0c941d38d0d27ad01fe18c80b11262109c060403d847612241734027804e074c224841f172a00cc094803d0a6a0f343bf82f7059e0ffc6b488f1084e02ac1aa403d8892074c20f8b95006604a40758d13046e088c1a2877f0efa0e9c1d2840105e20d241e68b990d2100ce17e8313126d009e0888279006616a40028111004e00fc82a807907de00f4262873f094e053c32e8196807b00cc2d48005004e044431283ef007e00f497d814e807b008c1ce803d26da0b6a01ec1230dba40b42cb4033804e00fc088803d000a01fc10780230aa209e41bd839d098a387420483e505a603a401982b104310e7613c818d07da12ca169c5370811083e01e8111004e053c1c5874f041e145c25d420f804e1d3c1c5814f0222024c25d8287071a128a03fc03d000a1e343bc93c70eea1ddc21c839c807b0444013803d0ef24f1c03f41978f120c3c19f83990ac218a446088e107a501fe3ba8779007e09e40cb8cb313aa1a4434582930da61bf4466807f0966048c25c419784f215443ba803f089e3aa483d807f0f16053c1c5874f0976491ca52800d0da6388426284b280ff11cc0cb403d8222332c08882790aa212f40a78023004e00fc82a83ef03ca16fc0c3824314b212dc2278913173212fc919915d00fe1b4c25984c5096236c470e8d97199e083c01e82d31de112de13c85510046198c01f868b0da612cc25c84c50246382425b8d85081112fe7f98fb30d121b3225ec111004e1a541c5874f097a12ee2a88279097512f60138695071600fc32e811108e60fbc1438517248e0e3418280971b3a09e438786d3115a12cc432914489771a5437e805f1c51065e0cb8337098a165c42f887506f617d225cc41505b512de26289b11c12102429b82188967105418744b18da6165c43288bd0ed1128e1aa80ab069e0c540868cf08893074c1ed82ad001202543bd8449094512b61c084a980be1d92253c625004606341b885a904a209e475544a391e235a45c1869087b7074c1ed44a180520f2224fc0e701ae0374359449b83221c7a08cc17f02320d2a24cc4c12085125e1cf813c852b165c8ec82948347068c17c426b851607c41358048892b0164424448d9aca51ea0c1c18307321ec42b283f9068d121e041826f00f2094a23ec1b9079911ee6ab81e688f30634077808d124e0be223ac2a70b1911ce3078613061d0a0e1c38283079a07dc017945c845f03bc0c683c9030a1ce4117446f815a355a1cfcac5073d11a615381f688b30e1c1ed44578646053a04dc497013511562a1809a88a7116404d444b8962026a223c47b013511062f2857c8857179431f44098bca139a1f2c5e509d10026303800887b7182400443cd8c1600221e2c4d100110e1e26c8008870b137c00441d783ae00221bac4e100110cf626d8008863b135400443138c6a002217ec6370011) (ReplayFast.packedGroup 6 0x3fb4231856b192e2e64049837106d60f3426280b70502077205bc0770f1239aa058c11f27163d7c7ab91d101ca05140b2846b0c7641e4202404f823e251c73190571eae352402789f7267101b62278ea304f2072401483f307ce03bc3ee82f88017178408f856b1fda11942358463006a002c1dd806d1d82069c05880b7295210cc0a7884b0dfa017c1c5874f1a5208441e440b7a7ba34ac37e40b180163fb4232846b077601b476083bd008a047c23180b1050201e40848023060a1e240508064816306940588ee50ddd02c67f68465072a11ac00583bb00da3b04a5483bd008a069c05882d905fe0e043698ea304f2072483e40b188ca11ac0368ec1200205f42f0811f1a92118c01a825b05560aa463980eb0e9e16242d585ad03420f94751853e80db069408f938b1eae059406980b0801715ac7f6846508d6178408f8463006a1de46a480b71eae3b0457d8fed08ca09e475185e1041611ac231811f1a9202dc7ab8ec1077a01140d3803504ba09840d294a90392030c07480d71d1e08b41ca82ff0da61bcc639838b001601940368d27066a36d2061cfed08ca3a8c2f0820b08d6118c08f8d49016e3d5c76094a904f2069c22781a5018604546f5802908f1030e7f684650bc211ac231811f1a9202dc7ab81a7006a097413080eb01860376819849b1c5e4ea416c884a81873fb423285e1041611ac231811f1a9202dc7ab8fc90ef215ac2f383cd085615ac23282791d82113c2d7863d005250a423c40b78ef206942b580d3044a05f424680b1800a35ea017c02f074a3a9c12a894528e1029e01f813d059231bc0a540118786004418140959d8204d2043c0e9223a21aa03ec525037e2e7a032c14f00ca00fa02bd49b0f560c1404f4047917e086c43182670cb21aa4098404188f60c3a01bc1a9028206ba012c0210ab60d72001c03700024b8c05b8733016e10340438003006e011c03e804100ae009c04a8011004a20e49a640258372199430887870049021e13c8027072a004403e8665008200dc02b86110f0e025405b800310e606e4206802581ee0094260837b1f2e414c18f83fb0e7643fc369805f0ea623340a7407d804e0382032c38b18b500de0008011004e0254020800301c2072c332803708ca02c403e9057042e3b7455882a50a3e021c21580a714aa388c67681c1271634ac1bd8194806f009c0384011816e020c39b8011006e1034032804100060dec0dc802500ae0b040328041016e00dc206801106f6020c39b80030372009402b8027012a0eac07080c3053e16545118e2314d60c2c0538a168187019402080b7006e1034008837b01061cdc00181b9004a015c0e585a9004e025413880e11b6e1bd428f8007054a029c106859480e30f640384065804e00dc00883d100e22f2a01bc065006e4e3401d4037802200dc0008340806f00dc03280270b8a01c203bd07506dd01c61f481c080cb004400083b8806f009c070801b008e00041e5401b800203d2008c001026a004415d81e5030e3b04121804700ca006c00f803702a201dc038815304f2154413e8ffb1b223834a788cc480cb00447608047004e03844b382430186017405b80830e6e1e1406e867100ae000c43981b9081a1e6444080f7103222542608723060a0fec775806481bb00447608047004e03844b38243018633dc017867301b9030e0e9807f035a0bc467b4011804e03840b182430022074c03f81ad04020bc45f74011804e03f40b18ec101860404013945301c219ac7648299048602dc04187370f0a288c0ae80072a4a051c391800300ae0d941858771098206e421380a701ee00442068ac08187009c07080fd0cd6058c7648299085e04045119525000633dc06183fb028d040613c8939017d03f601382a3029e058c760805d1d92094c14c8083016e2bcc37b8da305aa049a07cc56b10cd03de308926681bb00d418f8d150e4614dc61040db8e92316c99690ec81b33b7415940d19072079a05bc02707ba009c05b8088817f000437f855104a60a646d940b7804e079c05b83e90bd6070205bc02701c2079c0ee82c10082000c41c8629039e02c4041835b02363aac0a7873b0cd60a9400380f9010e2952058c1bf00f9022601480ee80af015c0a7802701c219ac04480010515022602082db0c52017401380e103e21ccc3c4840d118a38dc04484c120d61c72044c02703e20174020883110fa0b6c82381b90005015e16d80410c52009c0f8805d0e661d0c0008873244210345f84047800606e443980012442017401380e10082025402381e705b620c420687330732158443e8881004a0f4445f88a50bf60dec0e087b50ca6130451182430e3a1c8c39d831f07f6429c466842d095a053a023c0410c52009c07081b910e60004910805d008e07c4418840d0e6621f45f890470e761d0c2608056808f0104314802701c2072c0dc80950d8621f447385d1248607040a78d6f0486147c20986ee8083074c0444003804e038405881ad0112025400180d70082011c0ff82f11af6001c0a782b9016e0ffc2018427017e058c0aa8a5919ee017435f82b508c2003c37a844f010634bc1ad82fb05be0c8c16e80ee817f009c0708007012a1e3406e86bf006a23bc21f8216816f001c0a78027012a1dfc1cb87790efa33b424f821714ca113c230845f001e020c1ad86550b5e)))) (q (q (ReplayFast.packedGroup 6 0xc41e781a28063001420887330f1201140188bf10c5200e2027c33f02820ba201cc83921fe1b4c01c804b80b2020a018c83110fa1ccc002873b0e86053c018808300b2020c1388acd03c209f43b6900f098233ec1c34031a24e19ac82986f30ea6499499187ca805b0044002841107560efc1818045079e068c39f87891942238484e8629058e1894399802d21da053c209878b26f207dc00484c1199a16bc041848903b2367a016c7890e6623144448ca111c219748c987eb0982157492186250c5207da015c0110f120eac18180451942238439388c511120084015802d029d00863b78020805b0114008878907560c0c4408827000a00a41db826704e2020c016801107560c0c3c4804517e250a41448629058e10cc1d3822f10722c1c87f402d84e2020c13383ab285209aa015c0450e4e00443c483ab0606220441388c51112328447088b518b600ac1db832d095100ae32e8021872e0b8a009c00507b90046000803b000a0902005c4af007d0016005808300b2058c7f680130022008413b905d029235542278285071a0004002804504ce002c041952f116e00ac3418893116a3a0c03c83bd081e022c17485c700d2156a010c56b0b1a004c0058001101e006400886ff000a020c0ac87db04b2095c12a88f5005a09d42278021007e1c7c0358156805b000402540118002002c1ad801304ce020c2b5801100aa3b0402280ed0f1609240a74021808a21247e783bd112a33b40f44013802609e441c83c680270004018802d002601547f685070a023fb4227905d008a002c041891f195600841a9804f062a00fc1de88488043247c65583c71fda113c82e80450016020c2b5801106b6212401f88d50e460c7c0104055801604d2018c551002500b600580948027002c0098001026a3fb4404844f0ad6201c760802d008a41740418031138232ac027803f10920ef4676831507fa109c322404f93820c5c46a804d86a6141439140318026002c00081351d8201147f6844f01060044424803f123a32ac2b5878506b62de40a7878b21fe43a404f4021808a020c0088849007e1e14141888f1d0623849fd83d5082e05ea009c1631fda00042278ec100560084009402b801609b2010c00b010600441de84ab090200fa009c44f1d820114009800b004200c4026842480433b04022844f0016020c424803f28b23ec43c2856b0c4a00847418e2d06461db40a789c50f16331c02685b5075205f425586ff085608ac15d907d21fe14546a180f30676064c1af8367037a01ca010c00b1f62210476082fd06264174010807f005640042d581a50956067405f83f71be1013600580ff20b900c622b80828057002c01081c30de9004e005856b1b66004c0b18ec120ba3fb4a188045004203fc227843d1f6238540fb83cd059646a466981a7096a019c041814f0caa133439781431c5a1d3c1d780850021004e005801310ba385414d82cb087a11c40268cd28027058ca1881631d82008400f80311b66002c0418013045612cc187803f01161062009c1631d8200840188db30016020c39a80ad1c1e10ec70a82cb19a640240099277040d004e7608e150596334c8048d25008a002c041856b06060da413882e5002634ec0d384b508ad008600580f8802707bc0f58d991b020874a38400ba0ba058c00580550ad63b040b981491fda113c231801304fe35a40848b99012200841b8803f079a0c3414a40138ad6002c02a8ec102e605247f6846300261a1c344815b25a62a6c7a1802b1f8a035406b84331bb21d5c0a7838b00be1284694402b80163fb4344815b0ad6015476081730292118c0098a9b25a610cc0a7805f094231d416282cb1a4a3fc4690401384f60a1c5e08b991d0e4b4c0ee8091019e54041b8836b0aaa0f3401f809d061a1314691400b909a0f640e08fed08c605240ac80010056002c2b580130ef250cc03393f10a72013c8049521006a09841a9942900d9013e00583d90382004ca1980670a7215ac7f684630ef24fc43fc814902b206d411f824706ee118ca9089371f2200d41578bed04c20372009c00b07b2070413c85511fda118c3fc814902b200ac2b58013036a08fc1238433009e0204a9080eb006a038c3008f9117da212c9d48178810314f429c853520a60e2c05b404f9fda118c0a4856b254a1fcc7b68f0b03ee1aac1c58e211b0617c4713401380160f640e087f904f215447f68463089e05240ac80010056011474990090026035c743898d06fe0c0c1ca81c9009e16dca6480811e1609941828064809f15ac312853d062614e429a84b520a62344447803f10ca23842cb83d28027402413c8fed08c6113c000856b0026548401a8029009e042c1aa8478809f1fe4168942926ca1a340b682ef1c763384132402b9d82058a005c00b0006002c08f856b016205647f684630056540401a8ced085e0c7c2198113055231ca015c00b01620564027811f007e00ac3348d490122024a015c00b01623fb4231817d02b2069c027811f0ad600ac0488ced152610cc2d585ad0d5613941048537071609e405bce1705963352015c03f001602c47f6846302b2069c0ad8045009e047c2b5809300560e9448388f1086616ac2d68303125e27a40a781a107ca02dc06d80c30dae02ca06dc3270f12036a061c4c5013a31c41658d1e816f04f436b83388127) (q (ReplayFast.packedGroup 6 0xfb440d406b880e0eac00480450f1201343cc882b010a099c1a98097069e0e247a080290f1201342038009008a23443f788c510ea0eac0d18049018a07d40dc80c080bb101c1d58009008a1e24026879910560214133888f116a1cec02e834f070220e43b3405d880e00240228789009a231441a8d4c804f07c42dd817e80130244013806f0012024402e87890756013420391e31146025403583ad026901ae3c48091004e0024203805d009a478c45180950106231441a838d05760cac02c8a0b00d609f423682790aa241f412182691092364407d880d071e10b204ac05d009a04441438023248e06dc0a780ab007e18ec01e89e50eb50026048802700ba1e241d5804d00520124144818f080e0bac2dd88c511c204e441a82ed001102463c48091012a00fc058875503e102c60488095007e1e24179875503cd0296026814f0147017c5914095812201743c4804d0756000c1e18093918a20d444788e100ad0246001806f835e0bcc3f2406b810601740c4814f009a1e2445f889700b2457c33f8683007e1dbc15f827d035e10d4035806e80130b1c79980090fc5022e01f8305129a053a043c38708b20f343bd8a6480df0e1c335900f0e461cec182891a801306e4312800880db14742e3406b809a0bb416d404d87061cbc0418727007e01bc61a806d009a01ac08880a505e6106c021406b8cca489c035406d80de1cc4179833e80d70e1c829872300d601b401a82cf025a07dc3c0853d08ba1e2c23f40858052068c965407f8c4a18a412640778e5e020c088802c80df00040fd806f07561c9c01f872f01061e5401680a50fca0f9c0118517029e0c140b38c4080df1ccc0f3404d8cca32cc13f8317009901b62308a9f056501ae03f83cd059e00d2034c1db0799012e187827908dd00f613c805f21fd00ce0d68cb4805b1cc4187402b9cfa142405e8550804b009c04080270b8e01a41b5803f000a010c0158305005a00cc00682c7052600943ce879f0c4a104c200845103ae07dc19e831d1a5a040c216402591ca1ed40124033860a1e1c39380271b4218a42b0824b0e1600ca016c03f004e01a40158305000a010c3c387270106195c01686290ac2092c019d09d093a07b2016c03f004e0dac00682670106012c41c87508057009c1b5801f1146229c47288b50f3a18a40068267004a020c02c8436804b009c1b58727050e0be412888390ec5007e1848711025e1f0404184c1029e194c11d878b0da620e420a800d058e01b41498a93074e00f200bc04506e20dac03b80250f6a33ca006c01f03ae034c0738d130efe00ac1c6842108020c6401f8305002e01e41d2877d03aa009c02283cd001213043128355001a1a440419021241a228c20788e500d21e72015c01f0842075c2008319007e039c9008305002e01e40698d130efa1de43bf80e5004e01141e6800900661304015808306e6195c810920d1152103c44a81e3078219fa015c6911e0e1f64a8c401f803e0e24188834e803f3a2c03c8027005a1df400f8085054201ac037877d010a0a843bf834f07f600aa037c0a10efa1de43bf838d1a5a1ef403780830f1201140fb86252aaa262c049406f810600fc02284c124b24ad4368838b0dee2bcc0488ccc80570f345f68008803f00b43be801f1a5a24fc043808b0141007e00f802d0efe3a2c0139195011600ac07580b5067a01bc1a6408b8566022a015d195007e01e40358083069e1dfc0138045060a0fec1e68009098204dc9069021000a103c45685c705d200ac4454087803e3a2c016807900d60e9c3bc877f004e0e34696833d01061e2402281f70c4a5554043809387161bdc5798bf1012336e420781e2811700b41d387790efe3a2c042801f063a0f340fb83fb2aaa0d3c7a0838d1a5a00cc0438539029e0e2c37b8af31c36111c09c4085874e1dfc6768645015e34b41a983c500df0fec1e6406b8efa01ac159922719d901ae3be8691007e0e941d3877f00d63c1c28b924707f600341e6406b8efa09e434686d300f21e240138045285201ac40d840f0b8e0bcc021406b821a3304676402d9d1601e4035803f004e1cfc393802d010a020c0458081004e001402181e9112a01ba045c6570e4e1e240138045081e33cc44788a311c20b8a042c789008a4574a1486d300da020420790ff10720f9a040c5c700e7207c030406d858e10ca016c03f004e053c32e802d00be053c01f87270e7e1e24022873d0eca0e041a7830500ca103c41c85c680d70c644a4902e80730c641fe83a5074e50544d485370802058401c806b03ae01b405788c880db02d400f8c2080d70c641fe83a7282a26a429b840103f251c47348387162d00e618c83fd074e10044d480d3014651c41ba8cec8063135c090402d916a22cc4538e3705c500ae021845b05d10046001801080270e1c2844011805a00441d583030f12011400280130e6620c4462888110e238dc4138031005600fc96583ab04ce09c4041863b089e1ad41359429029e490c31482da805700b401580128063004c014802d002200c401f802b8e7e00aa018c3ab060601143c48733118a38dc033826704e2020c31d8039089e0be414487dd006208a2033c78900ab220441392ca80731ccc3c4826704e2020c0189429206609e43fa814e806309341c38625189d00b600883ab060600141df802d007e) (ReplayFast.packedGroup 6 0x94c024808d0bba00ea024d34d0bba15241e486ff1a1e47346d940438012001420586e70782057c14480ef11ba1d74252403d80520db40c64039801200140318340806f00a4019c009000a108c14440278012001418d830f0b3a074200ac009000a0d0401d81fd0591004e00480050636207c187400f82c6004c3a7838b001e00540194025881e009200ac013001e028400a838b0e9e00240a78003008a009c000822106fe0c0c01e400f802a004c1c58009000a053c001803f0cba009c0078465128e398c2ea816f050e0a340a480350652016c18e84c106f6380a007c01500260e2c0018045007e009c0a7800101064a141b9800f006e01e41c6817719e6009201bc04506060cbc06890fe802b009c0a78013007e19740008009000a1d3c1c5803709da00e4041928506e6003c37a878d002a0eb40aa8a23014e34f41cc83b3119e36e42ae89b2802b0e2c0048005029e00fc32e8045077a0194468888f118a0c8c666920910fa227c22984c1049e060c3508015054e045c03440398012001423289471cc605bc143828d1ace05543ed826300b500de004801307161d3c013814f0002028401b822106fe0f0c1f48045007900de009838b0e9e00ce2a88279001e1bd4714401d800a0a9c1c3845d0071004e0b18027001200cc06f8005006e124437a800f0106053c0048005002600741bd85a91c32026c580401d801200141538087070e00e4854845d14ca007429e86730e420ae480e81b08027020c0a78009000a010c09b85a91ce2004c22784768087020c0a78009000a00e41bd87ae80730e1c2344033829e017c13c85510012058c013814f000200cc1c68393072a0fa405c83030392011459140338012001413c8551004e00dc248816102c6053c00080390066090c02280430dea0dfc4c48395060607245914043808a09e42a8814f0012001470a844707ae0d0418d840f0e621d0c60f403384f215440138009000a00dc2488163029e10b420980331c2a111c66b831a80673a3c07380e9001200143c686f5032231cc80e83f5063e1e043ed803328ca14a201cc0270012001401b816102c600e4123823f044603ac02182a708ea162c88887db035605e2021c2790aa200240028c2106f61f14588403984f215440138009000a00dc2488163029e10b45bb80cb0072031c70a8447068d00e67d680090dea126c0b59053203a0cc201bc009000a19c401b8227007203c438e847f001e002400285310a7a09e437a846906f6389201cc009000a127c2494037887a00242b7858a804f009c00480050dfa0af401b8029029e017c37e8009000a1d0c1ef81851c36230c70a403780121a940b140278002053c0418009000a00a409c83e707be120a00fc02f054e39fa008c01103cd00760728ecc802318ac0bf40098002004400483b880230074008801d00020f0c00482c9027a0e7c1459221009a077c049401d8012000403c4009803a01bc00f83b1004e00242078037071a01d201bc027004a002418c809f06d6010c1a891950072099c20984210f3e2384449886d079e0be412f80cd01060f8414e8f4105d1007e0138009008a1e241d5804d117e1e6444088a3105621bc00f805705b60d741cc83e7076e0e34133800d232a158435a803f0e3606dc33c8082803f00240228789009a223c45a8027006e007c18c8049013e2fc4876807f0826013c01c854921f6236a024c027003e058400480450f1201343cc882b111e23841cc83b704ce003410a803908264fea00fc037001201143c4804d0f3220ac3f888bf1146223c47088b500a6009c01f8021004a002402281cd001a099c1db81410052007c024830521120e34209837d06a207cc2164053801201143c4804d118a00fc39f9096806f00dc01f8009008a1e240268799105622fc451888f11c222d4013802500424dac0e6873f06ae2fc40a08629076e099c0064037801201143c4804d111e2384013831902c2027c9738bf106ae01843148141001a099c0334027806e079c0088026806f00dc20e8037003a0eac09f832b00a600dc1d580110271014e01b85bb269900de195803700222f2a01bc40d00a600740048037008a1e24026805480a700743f280090f12011420683ab02f6099c41c9429014900762038009008a1e24026801d118a20d444788e100a6171a02bc0090821007600e8789001201140268407118a20d444788e107360f8c17981f1086a0c1c02b803e803b1e240268407001201144628835111e238400e8bbd0b760184029c41706421eaca4d90890115007600e805301061e240048045009a101c4628835111e238441c82f300b243fc02b82c280a71e240048045009a101c011814f1072028a00ec009008a1e2402684070f3220ac4688871118a20d444788e107560214133805d00d6152400e8083090e078c13482730346012410289930b0e02642b18f330f5618b43a389e0803b101c0048789003a0d3c1a982810702014c5e28170803b1e240048045009a101c18288bf1146086c048803f003a26fc1634091860a101c1f18009008a1e24026821b00ca00743c5837902e901ae1d583f2803b0c1420383e3001201143c4804d241601943c591570cc600747d986d080bb101c00480450f120134462883500ba353420383ab001201143c4804d0f3220ac042806b05f2121c642803f1072))) (q (q (ReplayFast.packedGroup 5 0x51c7a08ced0062202a009c001002201e40018009000a004c20780808027004c008800f0cd603244e5873b02c2002400184ab000201e43c4801900060114004800517e243b41bd8413054e0dd4817930d19d900660048005005a1cc416640138002004403c803f0142004c00bc0010022009403c40138f12000c02288c51112223c470879910560024002873f0042005c5f8862506f611a40d081d9001a13041338a41076e020c099912d1ad1004601c801b0006011400c839500020c0c01588d110ca00fc1ca804500120014009873f01022fc4312837b002211a404e84988073006413c402b803209e400d8019072a00040018303001e00ac00980490de63f6c227801f803e01140048005103e0fac6a1402b8032012a00fc0410b8d006e0008046803300643ba87770006000400f80470035007e004800f00020d6c194801f133214940dd82968037003c0008009003600ec029934d037e020a00dc81f0006011400083030f3220ac015808300321dd40048005068205fc13883a31d0a006c227813300a900ae00480190eee00040018303001e1494833826702664b2c01c40198002003c00c801f0056020c942805100a600240018303008a001402681330036013a026c001001e00ac04180510012000c181804514fe01542278467092a00fc33581bb2a4a013200dc001250a0024041883900b243fc570801b158901562c9800880a700240018303008a001401d81e7072209c45668ae103c2231422781330eda164411c877f06f601ea028c02b0097000c01ac04b006a004a025c001250a020c0f3804b0b8d00d6004800500a200d4039405180120014027c81f02fd00d60009285010602b43ee402b801e006400f800100060c0c00480050cc606fc379802b051a09ec969868b27d2154413c844f14e2072401a8012809b32d46768780806b000c0228009000a223c4688d4311c221941f584f9098200d401f950120a632d46768576806b0024002936b00820202015c0192852003a00fc009072a06fc1ad4019800200240158049003e251c00c86ff011d00ae00480050e6605fc40f81e6803f00040018303008a003c00480050092007c04182530dfe24e4904803f1d060a940dd82f5000e113c158802b1f79007e00480490002000c1818045001e0014331852500fa03641d1801f006a4f2c4cc80510baa4f2410f801b022615041b087892955012600080030086011e3c4803880870fcc021830301120114004800500920d0401d80b311ba011c5624049808a223c470879910320024002934d07e20d8c023815f26d600fa021c303008a020c1298043281e22d41f980890532) (ReplayFast.packedGroup 4 0x1c4005c009000600040028079001a002c20380118fca207c1a5400d801e01140068011004600f2008c045001a09e400482a70b16113c00780831f62516402c8481007e00444038b9880230a9c0028469293e1172006c10f0011002e007800900160064006800706e5003600482a71f69002e001800100f21e24007800b0106008c01b400b800201e43c480030016009c13c80ad1a8601647428029012e099c93b80328017003c004800b000f001c00e400b800201e43c48003118a22243cc883f11020e6400482a7007e195c992826704de00cc1c6834f060a084c389828f098211f48144003801e000400480050006011400880790026247c00d801700420094006846904ce04dc7388eaf0a12020c1b9844f0015009601f80090f12000c02280250a4a020c1b9814d117d009601f8003008a099c017802501060dcc005844b24110096004829312f5008600480130d9e1304004800f00060044009891f0036005c01f800100f201140028021004a0f141bd802b0a4a020c9068305117500ae0048003008a099c0178cb51f6a00fc3c4800901060dcc32b8881265e3922012c009123e0084676803f00060114002843112fa00340d0826703ae076409d8d6912724824041402188ce02bc28982350a5637241aa401b8cd60c6449f80c90152)) (q (ReplayFast.packedGroup 3 0xfc470830f106e0b041e7935b29360a240dc8305037e3ad40418ab306b208f458e400b801200140018010800f000c00780010012002c1e1800d008a004c003803f002a113c23284950105005600482a70b15004e00680450006000400583c300120a9c00783950aa209e405d81c90f32009c415801500860e6400f844f047200d4095865e801b002c0048071001a002400180010016003c003803f092e0e6400482a7000a162c23280830cae13b422781e50afe0b048ea8643112220d408c85670902034441c845504e2131c67c400d80120a9c2c5844f0006000400583c3001e00342328083092a001c01f400d8012) (ReplayFast.packedGroup 2 0x400480050006001c005800d06820d1c1fc8789080e0bb400c87330e5e08cc0bf400d80160024002800706f600040318789080e003440f84170fc61b8c47085c7106e01dc799949b111e06e4182829108e5003600188ed00020f0c0058009000a001c1bd800f0f12207c0f38733082e1d543f1806d209a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41623 : (runProg 6 (evenMask 217) (s41623,get4 s41623 0) p41623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h56 h63 h64 h94 h96 h100 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41623 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4772 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5734 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z7790,Z2334,Z2334⟩⟩,⟨⟨(R Z191 u100 100),Z3742,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z899,(R Z4977 u124 124),Z899,Z899⟩,⟨Z1789,Z6753,Z1789,Z1789⟩,Z2585⟩,⟨⟨(R u71 Z361 71),(R Z4023 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1021 u92 92),Z5199,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1951,Z6915,Z1951,Z1951⟩,Z2719⟩,⟨⟨Z541,(R Z4474 u100 100),Z541,Z541⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨(R u44 Z2137 44),Z7390,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z739 71),(R Z4841 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1582 96),(R Z5770 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2368 62),Z7836,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z270,Z3787,Z270,Z270⟩,⟨Z916,Z5032,Z916,Z916⟩,⟨Z1824,Z6810,Z1824,Z1824⟩,(R Z2634 u59 59)⟩,⟨⟨(R u65 Z418 65),(R Z4115 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1070,Z5262,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z7020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z4532,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u121 Z1270 121),Z5545,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z7492,Z2226,Z2226⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R Z4876 u112 112),Z795,Z795⟩,⟨(R u65 Z1695 65),(R Z5817 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2452 u112 112) u127 127)⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z973,Z5082,Z973,Z973⟩,⟨Z1871,Z6856,Z1871,Z1871⟩,Z2657⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨Z1101,(R Z5305 u124 124),Z1101,Z1101⟩,⟨Z2030,Z7175,Z2030,Z2030⟩,(R u56 Z2829 56)⟩,⟨⟨Z609,(R Z4624 u112 112),Z609,Z609⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5665 u100 100) u112 112),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u44 Z2247 44),Z7586,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3672,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),Z4921,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6245,Z1744,Z1744⟩,(R u57 Z2525 57)⟩,⟨⟨(R u71 Z328 71),Z3882,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z989,(R Z5150 u112 112),Z989,Z989⟩,⟨Z1914,Z6887,Z1914,Z1914⟩,(R u56 Z2673 56)⟩,⟨⟨Z485,(R Z4287 u112 112),Z485,Z485⟩,⟨(R u7 Z1141 7),Z5365,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z7270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u56 Z2897 56)⟩,⟨⟨Z650,Z4696,Z650,Z650⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5694 u100 100),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u44 Z2266 44),Z7665,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z707 7),(R Z4787 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1509 62),Z5743,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7803,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3757,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z904,(R (R Z4995 u100 100) u112 112),Z904,Z904⟩,⟨Z1805,Z6762,Z1805,Z1805⟩,Z2602⟩,⟨⟨(R u71 Z365 71),Z4036,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1044,Z5225,Z1044,Z1044⟩,⟨(R (R Z1971 u110 110) u118 118),Z6937,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2735⟩,⟨⟨(R u28 Z549 28),(R (R Z4486 u100 100) u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1210 96),(R Z5398 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2171,Z7409,Z2171,Z2171⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z746 71),(R Z4845 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5779,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u63 Z2404 63),Z7848,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨Z289,Z3805,Z289,Z289⟩,⟨Z944,(R Z5049 u124 124),Z944,Z944⟩,⟨Z1828,Z6816,Z1828,Z1828⟩,Z2642⟩,⟨⟨(R u65 Z427 65),Z4148,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1075,(R Z5270 u112 112),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z7036,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2777 62)⟩,⟨⟨Z577,Z4554,Z577,Z577⟩,⟨(R Z1282 u91 91),(R Z5566 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2233,Z7520,Z2233,Z2233⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z806 u112 112),(R Z4885 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1703 65),(R Z5833 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u44 Z2461 44)⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z977,(R Z5127 u100 100),Z977,Z977⟩,⟨Z1894,Z6864,Z1894,Z1894⟩,Z2661⟩,⟨⟨Z470,Z4240,Z470,Z470⟩,⟨Z1108,(R Z5333 u112 112),Z1108,Z1108⟩,⟨(R u56 Z2044 56),Z7200,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u63 Z2836 63)⟩,⟨⟨Z625,(R Z4644 u124 124),Z625,Z625⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5670 u100 100) u124 124),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u44 Z2251 44),Z7607,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R Z4935 u124 124),Z873,Z873⟩,⟨Z1757,Z6681,Z1757,Z1757⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1000,Z5167,Z1000,Z1000⟩,⟨Z1922,Z6892,Z1922,Z1922⟩,Z2680⟩,⟨⟨Z490,(R Z4305 u124 124),Z490,Z490⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z7285,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨Z654,(R Z4713 u124 124),Z654,Z654⟩,⟨Z1464,(R (R Z5703 u100 100) u124 124),Z1464,Z1464⟩,⟨Z2297,Z7680,Z2297,Z2297⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z716 7),Z4795,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),Z5755,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z7817,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z908,Z5002,Z908,Z908⟩,⟨(R Z1815 u100 100),Z6790,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u71 Z369 71),(R Z4044 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1051,(R Z5247 u100 100),Z1051,Z1051⟩,⟨(R (R Z1975 u110 110) u118 118),Z6969,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2743 u61 61)⟩,⟨⟨(R u44 Z555 44),(R Z4495 u100 100),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u96 Z1222 96),(R Z5406 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7463,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z754,(R Z4857 u124 124),Z754,Z754⟩,⟨(R u1 Z1663 1),Z5790,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2413 63)⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨(R Z964 u91 91),Z5062,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u44 Z1832 44),Z6831,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2646⟩,⟨⟨Z436,Z4176,Z436,Z436⟩,⟨Z1079,(R Z5283 u124 124),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z7093,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4564 u112 112),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1300 28),(R Z5582 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2237 u108 108),Z7552,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),(R Z4899 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,(R (R Z5845 u112 112) u124 124),Z1715,Z1715⟩,(R Z2478 u64 64)⟩,⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z981 28),(R Z5133 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,Z6872,Z1899,Z1899⟩,Z2665⟩,⟨⟨Z477,(R Z4248 u124 124),Z477,Z477⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5354 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7216,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨Z632,(R Z4660 u112 112),Z632,Z632⟩,⟨(R u28 (R u27 Z1397 27) 28),(R (R Z5678 u100 100) u124 124),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R u44 Z2255 44),Z7624,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3386⟩⟩,⟨⟨⟨Z164,Z3713,Z164,Z164⟩,⟨Z882,Z4942,Z882,Z882⟩,⟨(R Z1761 u100 100),Z6725,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z336 7),Z3980,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1008,(R (R Z5176 u112 112) u124 124),Z1008,Z1008⟩,⟨Z1928,Z6896,Z1928,Z1928⟩,(R u56 Z2685 56)⟩,⟨⟨(R u27 Z499 27),(R Z4376 u100 100),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u71 Z1163 71),Z5378,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z7330,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z675,(R Z4744 u112 112),Z675,Z675⟩,⟨(R Z1472 u61 61),Z5713,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,Z7713,Z2310,Z2310⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z723 7),(R Z4824 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1569 63),Z5764,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2362 62),Z7830,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z262,Z3782,Z262,Z262⟩,⟨Z912,(R Z5019 u124 124),Z912,Z912⟩,⟨(R u44 Z1820 44),Z6805,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2620⟩,⟨⟨(R u1 Z389 1),Z4084,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1058,(R Z5253 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z6991,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2761⟩,⟨⟨(R u44 Z561 44),(R (R Z4506 u100 100) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5525 u100 100) u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u44 Z2196 44),Z7481,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z783 u32 32),Z4864,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1675 1),(R (R Z5800 u112 112) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2448 u112 112) u127 127)⟩,⟨⟨Z297,Z3829,Z297,Z297⟩,⟨(R Z969 u91 91),(R Z5071 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 Z1836 44),Z6838,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2651⟩,⟨⟨Z452,Z4192,Z452,Z452⟩,⟨Z1087,(R Z5294 u112 112),Z1087,Z1087⟩,⟨(R u71 Z2021 71),Z7158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2792 62)⟩,⟨⟨Z599,(R Z4583 u124 124),Z599,Z599⟩,⟨Z1322,(R Z5659 u100 100),Z1322,Z1322⟩,⟨Z2241,Z7566,Z2241,Z2241⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),Z4910,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1728,(R Z5864 u124 124),Z1728,Z1728⟩,(R u57 Z2515 57)⟩,⟨⟨(R u71 Z324 71),Z3878,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z985 28),(R Z5141 u112 112),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1905,Z6883,Z1905,Z1905⟩,Z2669⟩,⟨⟨Z481,Z4278,Z481,Z481⟩,⟨(R u7 Z1132 7),(R Z5358 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7246,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R Z2877 u127 127)⟩,⟨⟨Z644,(R (R Z4668 u112 112) u124 124),Z644,Z644⟩,⟨(R u28 (R u27 Z1404 27) 28),(R (R Z5688 u100 100) u112 112),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R u44 Z2259 44),Z7632,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3415⟩⟩,⟨⟨⟨Z184,Z3737,Z184,Z184⟩,⟨Z892,(R Z4950 u124 124),Z892,Z892⟩,⟨Z1771,Z6733,Z1771,Z1771⟩,Z2570⟩,⟨⟨(R u7 Z341 7),(R Z4004 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1017 u92 92),(R Z5188 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1945,Z6901,Z1945,Z1945⟩,(R (R Z2715 u100 100) u120 120)⟩,⟨⟨Z520,(R Z4415 u124 124),Z520,Z520⟩,⟨(R u71 Z1171 71),Z5384,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z7367,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z679,(R Z4756 u100 100),Z679,Z679⟩,⟨Z1487,(R Z5725 u112 112),Z1487,Z1487⟩,⟨(R Z2319 u61 61),Z7771,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4773,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5736 u112 112) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,Z7795,Z2336,Z2336⟩⟩,⟨⟨(R Z192 u100 100),Z3753,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z901,(R Z4991 u100 100),Z901,Z901⟩,⟨Z1790,Z6755,Z1790,Z1790⟩,Z2586⟩,⟨⟨(R u71 Z362 71),(R Z4024 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1022 u92 92),(R Z5201 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1954,Z6920,Z1954,Z1954⟩,Z2726⟩,⟨⟨(R Z544 u91 91),(R Z4476 u100 100),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u56 Z1195 56),Z5393,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2145,Z7391,Z2145,Z2145⟩,(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z740 71),(R (R Z4842 u100 100) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5772 u112 112) u124 124),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2370,Z7841,Z2370,Z2370⟩⟩,⟨⟨Z285,Z3789,Z285,Z285⟩,⟨Z917,(R Z5034 u124 124),Z917,Z917⟩,⟨Z1825,Z6811,Z1825,Z1825⟩,(R Z2635 u59 59)⟩,⟨⟨(R u65 Z421 65),(R Z4116 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1072,Z5264,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z7022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z4540,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u121 Z1271 121),(R Z5549 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z7499,Z2228,Z2228⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z796 96),(R Z4881 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1698 65),(R (R Z5821 u112 112) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2453 u127 127)⟩,⟨⟨(R u7 Z309 7),Z3837,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z974,(R Z5086 u124 124),Z974,Z974⟩,⟨Z1873,Z6857,Z1873,Z1873⟩,Z2658⟩,⟨⟨Z461,(R Z4226 u112 112),Z461,Z461⟩,⟨Z1102,(R Z5308 u124 124),Z1102,Z1102⟩,⟨(R u56 Z2036 56),Z7177,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z615,Z4628,Z615,Z615⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5666 u100 100),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u44 Z2248 44),Z7600,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3675,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z4925 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6429,Z1746,Z1746⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z329 71),Z3883,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z990 28),Z5151,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1919,Z6888,Z1919,Z1919⟩,(R u56 Z2677 56)⟩,⟨⟨Z486,(R Z4288 u112 112),Z486,Z486⟩,⟨(R u7 Z1143 7),(R Z5366 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z7276,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨Z651,(R Z4701 u124 124),Z651,Z651⟩,⟨Z1447,(R (R Z5696 u100 100) u124 124),Z1447,Z1447⟩,⟨(R u44 Z2267 44),Z7668,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z710 7),Z4790,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1510 62),(R Z5745 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7806,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3759,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z905,(R Z4997 u100 100),Z905,Z905⟩,⟨Z1808,Z6770,Z1808,Z1808⟩,(R (R Z2607 u118 118) u122 122)⟩,⟨⟨(R u71 Z366 71),(R Z4041 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1046,(R Z5228 u112 112),Z1046,Z1046⟩,⟨(R Z1972 u110 110),Z6939,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2738⟩,⟨⟨Z551,(R (R Z4487 u100 100) u112 112),Z551,Z551⟩,⟨(R u96 Z1213 96),(R Z5399 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7421,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z748 71),(R (R Z4847 u100 100) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5781 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u63 Z2407 63)⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨Z947,(R Z5052 u124 124),Z947,Z947⟩,⟨(R u44 Z1829 44),Z6817,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2643⟩,⟨⟨(R u65 Z428 65),(R Z4162 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z7038,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z2780 62)⟩,⟨⟨Z583,Z4556,Z583,Z583⟩,⟨Z1288,(R (R Z5570 u112 112) u124 124),Z1288,Z1288⟩,⟨Z2234,Z7521,Z2234,Z2234⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,(R (R Z4887 u112 112) u124 124),Z811,Z811⟩,⟨(R u65 Z1704 65),(R Z5839 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2463⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z978 28),(R Z5128 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1895,Z6867,Z1895,Z1895⟩,Z2662⟩,⟨⟨Z472,(R Z4245 u124 124),Z472,Z472⟩,⟨Z1114,(R Z5338 u124 124),Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z7202,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2863⟩,⟨⟨Z628,(R Z4650 u112 112),Z628,Z628⟩,⟨(R u27 Z1358 27),(R (R Z5673 u100 100) u112 112),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u44 Z2252 44),Z7613,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z875,Z4938,Z875,Z875⟩,⟨Z1758,Z6685,Z1758,Z1758⟩,(R u121 Z2544 121)⟩,⟨⟨(R u71 Z333 71),(R Z3927 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1002,Z5168,Z1002,Z1002⟩,⟨Z1923,Z6893,Z1923,Z1923⟩,Z2682⟩,⟨⟨Z491,(R Z4306 u124 124),Z491,Z491⟩,⟨(R u7 Z1149 7),Z5374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z7286,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2935 57)⟩,⟨⟨Z657,(R Z4715 u124 124),Z657,Z657⟩,⟨(R Z1469 u61 61),Z5708,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2299,Z7686,Z2299,Z2299⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z719 7),(R Z4797 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5759 u124 124),Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z7821,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z909,(R Z5005 u112 112),Z909,Z909⟩,⟨(R Z1816 u100 100),Z6791,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2612 u118 118) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4056,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1053,(R Z5248 u100 100),Z1053,Z1053⟩,⟨(R (R Z1976 u110 110) u118 118),Z6980,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2744 u61 61)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z4496 u100 100),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u96 Z1225 96),(R Z5410 u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7466,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z758,Z4860,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5794 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2423⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨Z966,(R Z5066 u112 112),Z966,Z966⟩,⟨(R u44 Z1833 44),Z6832,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2647⟩,⟨⟨Z440,(R Z4181 u124 124),Z440,Z440⟩,⟨Z1081,(R Z5285 u112 112),Z1081,Z1081⟩,⟨(R u71 Z2016 71),Z7105,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4568,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1302 28),(R Z5653 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2238 u108 108),Z7559,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z4904,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R (R Z5848 u112 112) u124 124),Z1723,Z1723⟩,Z2507⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z982,(R Z5134 u100 100),Z982,Z982⟩,⟨Z1900,Z6876,Z1900,Z1900⟩,Z2666⟩,⟨⟨Z478,(R Z4266 u100 100),Z478,Z478⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5355 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7222,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R Z2874 u120 120)⟩,⟨⟨Z635,(R (R Z4665 u112 112) u124 124),Z635,Z635⟩,⟨(R u28 (R u27 Z1398 27) 28),(R (R Z5680 u100 100) u112 112),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u44 Z2256 44),Z7625,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3388⟩⟩,⟨⟨⟨Z165,Z3729,Z165,Z165⟩,⟨Z884,Z4944,Z884,Z884⟩,⟨(R Z1762 u100 100),Z6726,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z337 7),Z3984,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1009,Z5178,Z1009,Z1009⟩,⟨Z1931,Z6898,Z1931,Z1931⟩,Z2696⟩,⟨⟨(R u27 Z503 27),Z4392,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u71 Z1165 71),(R Z5380 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z7334,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨⟨Z676,(R Z4749 u124 124),Z676,Z676⟩,⟨(R Z1473 u61 61),(R Z5715 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2313,Z7716,Z2313,Z2313⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),(R Z4838 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5766 u124 124),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u62 Z2364 62),Z7832,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z263,Z3783,Z263,Z263⟩,⟨Z913,(R Z5022 u112 112),Z913,Z913⟩,⟨Z1821,Z6806,Z1821,Z1821⟩,Z2623⟩,⟨⟨(R u1 Z392 1),(R Z4094 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1060,(R (R Z5256 u100 100) u124 124),Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z7004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2764⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R (R Z4507 u100 100) u124 124),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u57 Z1242 57),(R (R Z5530 u100 100) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2198 44),Z7482,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z785,(R Z4866 u124 124),Z785,Z785⟩,⟨(R u65 Z1689 65),(R Z5805 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2449 u112 112)⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z970,(R Z5076 u100 100),Z970,Z970⟩,⟨Z1837,Z6849,Z1837,Z1837⟩,Z2652⟩,⟨⟨Z453,(R Z4208 u100 100),Z453,Z453⟩,⟨Z1088,(R (R Z5296 u112 112) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z7165,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2825⟩,⟨⟨Z602,(R Z4584 u124 124),Z602,Z602⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5661 u100 100) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u44 Z2243 44),Z7576,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z4914 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z6029,Z1729,Z1729⟩,(R u57 Z2516 57)⟩,⟨⟨(R u71 Z325 71),Z3879,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z986,Z5142,Z986,Z986⟩,⟨Z1908,Z6884,Z1908,Z1908⟩,Z2670⟩,⟨⟨Z482,Z4284,Z482,Z482⟩,⟨(R u7 Z1135 7),(R Z5359 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7263,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u56 Z2884 56)⟩,⟨⟨Z646,Z4680,Z646,Z646⟩,⟨(R u28 Z1408 28),(R (R Z5689 u100 100) u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u44 Z2260 44),Z7641,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3422⟩⟩,⟨⟨⟨Z188,Z3738,Z188,Z188⟩,⟨Z894,(R Z4967 u100 100),Z894,Z894⟩,⟨Z1773,Z6746,Z1773,Z1773⟩,Z2576⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1018 u92 92),Z5194,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1948,Z6909,Z1948,Z1948⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨Z523,(R Z4416 u124 124),Z523,Z523⟩,⟨(R u71 Z1172 71),Z5386,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7369,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z680,(R Z4761 u112 112),Z680,Z680⟩,⟨Z1490,Z5728,Z1490,Z1490⟩,⟨(R Z2320 u61 61),Z7777,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4777 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z5738,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7798,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z194,Z3754,Z194,Z194⟩,⟨Z902,(R Z4992 u100 100),Z902,Z902⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,Z2589⟩,⟨⟨(R u71 Z363 71),Z4028,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,(R Z5206 u124 124),Z1023,Z1023⟩,⟨Z1957,Z6923,Z1957,Z1957⟩,Z2729⟩,⟨⟨(R Z545 u91 91),(R Z4478 u100 100),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1203 u32 32),(R Z5395 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2154,Z7396,Z2154,Z2154⟩,(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z742 71),(R Z4843 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1640 96),Z5775,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2401,Z7846,Z2401,Z2401⟩⟩,⟨⟨Z287,Z3801,Z287,Z287⟩,⟨(R u27 Z926 27),(R (R Z5040 u112 112) u124 124),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u44 Z1826 44),Z6812,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2638 u59 59)⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1073,(R Z5266 u124 124),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z7029,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2771 u125 125)⟩,⟨⟨Z573,(R Z4547 u124 124),Z573,Z573⟩,⟨(R u121 Z1279 121),(R Z5557 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z7500,Z2230,Z2230⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z798 96),(R Z4883 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1700 65),(R Z5826 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u44 Z2455 44)⟩,⟨⟨(R u7 Z312 7),Z3839,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z975 28),Z5111,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1879,Z6858,Z1879,Z1879⟩,Z2659⟩,⟨⟨Z467,(R Z4228 u112 112),Z467,Z467⟩,⟨Z1103,(R Z5328 u100 100),Z1103,Z1103⟩,⟨Z2041,Z7197,Z2041,Z2041⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨Z620,(R Z4642 u124 124),Z620,Z620⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5667 u100 100),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u44 Z2249 44),Z7603,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z4930 u112 112),Z859,Z859⟩,⟨Z1755,Z6529,Z1755,Z1755⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z997,(R Z5155 u124 124),Z997,Z997⟩,⟨Z1920,Z6889,Z1920,Z1920⟩,(R u56 Z2678 56)⟩,⟨⟨Z487,Z4292,Z487,Z487⟩,⟨(R u7 Z1145 7),Z5367,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z7278,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨Z652,(R Z4703 u124 124),Z652,Z652⟩,⟨Z1455,(R Z5698 u100 100),Z1455,Z1455⟩,⟨Z2295,Z7671,Z2295,Z2295⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z713 7),(R Z4792 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1518 62),(R Z5748 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2347 u125 125),Z7809,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z906,(R Z4998 u100 100),Z906,Z906⟩,⟨(R Z1813 u100 100),Z6777,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2608 u118 118) u122 122)⟩,⟨⟨(R u71 Z367 71),(R Z4042 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1047,Z5231,Z1047,Z1047⟩,⟨(R Z1973 u118 118),Z6941,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2740 u61 61)⟩,⟨⟨(R u28 Z552 28),(R (R Z4488 u100 100) u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1219 96),(R (R Z5401 u112 112) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7442,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z749 71),(R Z4852 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5784 u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u63 Z2409 63)⟩,⟨⟨Z291,Z3808,Z291,Z291⟩,⟨Z950,Z5057,Z950,Z950⟩,⟨Z1830,Z6824,Z1830,Z1830⟩,Z2644⟩,⟨⟨(R u65 Z430 65),Z4168,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1077,Z5273,Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z7059,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z593 u92 92),Z4560,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1291 28),(R Z5575 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2235,Z7534,Z2235,Z2235⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R Z4892 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R Z5841 u112 112) u124 124),Z1706,Z1706⟩,(R u44 Z2465 44)⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z979 28),(R (R Z5131 u100 100) u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1897,Z6868,Z1897,Z1897⟩,Z2663⟩,⟨⟨Z473,(R Z4246 u124 124),Z473,Z473⟩,⟨(R Z1123 u94 94),(R Z5352 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 Z2049 56),Z7206,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2864⟩,⟨⟨Z629,(R Z4654 u112 112),Z629,Z629⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5674 u100 100),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u44 Z2253 44),Z7616,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3384⟩⟩,⟨⟨⟨Z162,Z3708,Z162,Z162⟩,⟨Z877,(R Z4940 u100 100),Z877,Z877⟩,⟨(R Z1759 u100 100),Z6713,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2547 121)⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,⟨Z1003,(R Z5170 u124 124),Z1003,Z1003⟩,⟨Z1924,Z6894,Z1924,Z1924⟩,(R u56 Z2683 56)⟩,⟨⟨Z492,(R Z4307 u124 124),Z492,Z492⟩,⟨(R u71 Z1158 71),(R Z5375 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z7292,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z660,(R Z4716 u124 124),Z660,Z660⟩,⟨(R Z1470 u61 61),Z5709,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2300,Z7703,Z2300,Z2300⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),(R Z4814 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u27 Z1565 27),(R Z5761 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u62 Z2358 62),Z7825,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z910,(R Z5010 u124 124),Z910,Z910⟩,⟨Z1817,Z6793,Z1817,Z1817⟩,Z2613⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,⟨Z1054,(R (R Z5251 u100 100) u112 112),Z1054,Z1054⟩,⟨Z1977,Z6987,Z1977,Z1977⟩,Z2757⟩,⟨⟨(R u28 Z558 28),(R Z4500 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1231 u120 120),(R Z5413 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2189,Z7472,Z2189,Z2189⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,(R Z4861 u112 112),Z773,Z773⟩,⟨(R u1 Z1669 1),(R Z5796 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2438⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨(R Z967 u91 91),Z5067,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1834,Z6834,Z1834,Z1834⟩,Z2648⟩,⟨⟨Z446,(R Z4182 u124 124),Z446,Z446⟩,⟨Z1082,(R Z5290 u124 124),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z7126,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2789 62)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4576,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1305,(R (R Z5656 u100 100) u112 112),Z1305,Z1305⟩,⟨(R Z2239 u108 108),Z7560,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z4905,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5855 u124 124),Z1724,Z1724⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z983,(R (R Z5136 u100 100) u124 124),Z983,Z983⟩,⟨Z1902,Z6877,Z1902,Z1902⟩,(R u56 Z2667 56)⟩,⟨⟨Z479,(R Z4268 u100 100),Z479,Z479⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5356 u100 100) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7225,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z637,(R (R Z4666 u112 112) u124 124),Z637,Z637⟩,⟨(R u28 (R u27 Z1402 27) 28),(R (R Z5685 u100 100) u124 124),(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R u44 Z2257 44),Z7626,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3390⟩⟩,⟨⟨⟨Z166,Z3733,Z166,Z166⟩,⟨Z887,(R Z4945 u112 112),Z887,Z887⟩,⟨(R Z1764 u100 100),Z6729,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2560⟩,⟨⟨(R u7 Z339 7),Z3988,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1012,(R Z5181 u124 124),Z1012,Z1012⟩,⟨Z1937,Z6899,Z1937,Z1937⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨Z506,(R Z4396 u112 112),Z506,Z506⟩,⟨(R u71 Z1167 71),Z5382,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z7351,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z677,Z4752,Z677,Z677⟩,⟨Z1484,(R Z5718 u112 112),Z1484,Z1484⟩,⟨(R Z2316 u61 61),Z7725,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),(R Z4839 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5768 u112 112),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u62 Z2365 62),Z7834,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z267,Z3784,Z267,Z267⟩,⟨Z914,(R Z5027 u124 124),Z914,Z914⟩,⟨Z1822,Z6807,Z1822,Z1822⟩,Z2629⟩,⟨⟨(R u1 Z398 1),(R Z4096 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1064,Z5258,Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z7007,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u28 Z563 28),(R (R Z4508 u100 100) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5540 u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2200,Z7486,Z2200,Z2200⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z787 96),(R Z4869 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1692 65),(R Z5809 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2450 u112 112) u127 127)⟩,⟨⟨(R u7 Z304 7),Z3831,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z971,Z5079,Z971,Z971⟩,⟨(R u44 Z1838 44),Z6851,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2655⟩,⟨⟨Z456,Z4216,Z456,Z456⟩,⟨Z1093,Z5299,Z1093,Z1093⟩,⟨(R u71 Z2023 71),Z7172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u56 Z2826 56)⟩,⟨⟨Z603,(R Z4594 u112 112),Z603,Z603⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5663 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u44 Z2244 44),Z7579,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),Z4917,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z6057,Z1735,Z1735⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z326 71),Z3880,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z987 28),Z5144,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1909,Z6885,Z1909,Z1909⟩,(R u56 Z2671 56)⟩,⟨⟨Z483,(R Z4285 u112 112),Z483,Z483⟩,⟨(R u7 Z1137 7),(R (R Z5361 u100 100) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z7266,Z2083,Z2083⟩,(R u56 Z2885 56)⟩,⟨⟨Z647,(R Z4687 u124 124),Z647,Z647⟩,⟨(R u28 Z1410 28),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u44 Z2261 44),Z7659,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3425⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3739,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z895,(R Z4972 u112 112),Z895,Z895⟩,⟨Z1787,Z6749,Z1787,Z1787⟩,Z2581⟩,⟨⟨(R u7 Z343 7),(R Z4021 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1019,(R Z5196 u100 100),Z1019,Z1019⟩,⟨Z1949,Z6911,Z1949,Z1949⟩,(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨⟨Z526,(R Z4469 u100 100),Z526,Z526⟩,⟨(R u71 Z1174 71),(R Z5388 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z7383,Z2131,Z2131⟩,(R u121 Z2962 121)⟩,⟨⟨Z683,(R Z4766 u124 124),Z683,Z683⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5730 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z7780,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z705,(R Z4782 u124 124),Z705,Z705⟩,⟨(R u62 Z1507 62),(R Z5741 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7801,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z903,(R Z4994 u100 100),Z903,Z903⟩,⟨Z1802,Z6761,Z1802,Z1802⟩,Z2596⟩,⟨⟨(R u71 Z364 71),Z4033,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1032,(R Z5223 u100 100),Z1032,Z1032⟩,⟨Z1963,Z6931,Z1963,Z1963⟩,Z2731⟩,⟨⟨Z546,(R Z4484 u100 100),Z546,Z546⟩,⟨Z1209,(R Z5397 u112 112),Z1209,Z1209⟩,⟨Z2161,Z7408,Z2161,Z2161⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z745 71),(R Z4844 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5777 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2402,Z7847,Z2402,Z2402⟩⟩,⟨⟨Z288,Z3803,Z288,Z288⟩,⟨Z940,(R Z5045 u124 124),Z940,Z940⟩,⟨(R u44 Z1827 44),Z6813,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2640⟩,⟨⟨(R u65 Z424 65),(R Z4144 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1074,Z5269,Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z7030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨Z574,(R Z4548 u124 124),Z574,Z574⟩,⟨(R u121 Z1280 121),(R Z5564 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z7510,Z2232,Z2232⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z801 96),(R Z4884 u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1701 65),(R Z5830 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u44 Z2459 44)⟩,⟨⟨(R u7 Z314 7),Z3854,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z976,(R Z5113 u124 124),Z976,Z976⟩,⟨Z1893,Z6861,Z1893,Z1893⟩,Z2660⟩,⟨⟨Z469,Z4232,Z469,Z469⟩,⟨Z1105,Z5330,Z1105,Z1105⟩,⟨(R u56 Z2042 56),Z7199,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z621,(R Z4643 u124 124),Z621,Z621⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5668 u100 100),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u44 Z2250 44),Z7605,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,Z4933,Z864,Z864⟩,⟨Z1756,Z6581,Z1756,Z1756⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z999,(R Z5163 u124 124),Z999,Z999⟩,⟨Z1921,Z6890,Z1921,Z1921⟩,(R u56 Z2679 56)⟩,⟨⟨Z488,Z4300,Z488,Z488⟩,⟨(R u7 Z1146 7),(R Z5371 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z7284,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨Z653,(R Z4704 u124 124),Z653,Z653⟩,⟨Z1461,(R (R Z5700 u100 100) u124 124),Z1461,Z1461⟩,⟨Z2296,Z7679,Z2296,Z2296⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z714 7),Z4793,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1519 62),(R Z5754 u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2351 62),Z7810,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z907,(R (R Z5000 u100 100) u124 124),Z907,Z907⟩,⟨(R Z1814 u100 100),Z6788,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2610 u122 122)⟩,⟨⟨(R u71 Z368 71),(R Z4043 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1049,(R Z5233 u124 124),Z1049,Z1049⟩,⟨(R (R Z1974 u110 110) u118 118),Z6957,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z2741 u61 61)⟩,⟨⟨(R u28 Z554 28),(R Z4492 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1220,Z5404,Z1220,Z1220⟩,⟨(R (R Z2186 u108 108) u122 122),Z7459,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u44 (R u28 Z3091 28) 44)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),Z4854,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5789 u112 112),Z1659,Z1659⟩,(R u63 Z2411 63)⟩,⟨⟨Z292,Z3809,Z292,Z292⟩,⟨Z956,(R Z5061 u100 100),Z956,Z956⟩,⟨Z1831,Z6827,Z1831,Z1831⟩,Z2645⟩,⟨⟨(R u65 Z431 65),Z4172,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1078,(R Z5275 u124 124),Z1078,Z1078⟩,⟨(R u71 Z2012 71),Z7073,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R Z594 u108 108),(R Z4562 u112 112),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1299 28),(R Z5579 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2236 u108 108),Z7537,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R Z4896 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5843 u112 112),Z1712,Z1712⟩,(R u44 Z2472 44)⟩,⟨⟨(R u71 Z318 71),Z3873,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z980,(R Z5132 u100 100),Z980,Z980⟩,⟨Z1898,Z6869,Z1898,Z1898⟩,Z2664⟩,⟨⟨Z476,(R Z4247 u124 124),Z476,Z476⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5353 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2052,Z7213,Z2052,Z2052⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨Z631,(R Z4655 u112 112),Z631,Z631⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5676 u100 100),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u44 Z2254 44),Z7621,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3385⟩⟩,⟨⟨⟨Z163,Z3710,Z163,Z163⟩,⟨Z879,Z4941,Z879,Z879⟩,⟨(R Z1760 u100 100),Z6723,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z335 7),Z3978,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1006,(R Z5174 u112 112),Z1006,Z1006⟩,⟨Z1925,Z6895,Z1925,Z1925⟩,(R u56 Z2684 56)⟩,⟨⟨Z493,(R Z4308 u124 124),Z493,Z493⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z7298,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z663,(R Z4739 u100 100),Z663,Z663⟩,⟨(R Z1471 u61 61),(R Z5710 u112 112),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2304,Z7707,Z2304,Z2304⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z722 7),Z4818,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5762,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u62 Z2360 62),Z7826,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z247,Z3780,Z247,Z247⟩,⟨Z911,(R Z5014 u112 112),Z911,Z911⟩,⟨Z1819,Z6804,Z1819,Z1819⟩,Z2619⟩,⟨⟨Z387,(R Z4076 u100 100),Z387,Z387⟩,⟨Z1056,(R Z5252 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z6990,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2758⟩,⟨⟨(R u28 Z560 28),(R (R Z4505 u100 100) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1235,(R Z5522 u100 100),Z1235,Z1235⟩,⟨(R u44 Z2194 44),Z7474,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨(R Z779 u32 32),Z4862,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1672 1),(R Z5798 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2440⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨(R Z968 u91 91),Z5069,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u44 Z1835 44),Z6837,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2649⟩,⟨⟨Z450,(R Z4184 u124 124),Z450,Z450⟩,⟨Z1084,(R Z5292 u112 112),Z1084,Z1084⟩,⟨(R u71 Z2019 71),Z7143,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z2790 62)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4582 u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1313,(R Z5658 u100 100),Z1313,Z1313⟩,⟨(R Z2240 u108 108),Z7564,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z4909 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5858 u124 124),Z1726,Z1726⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z322 71),Z3877,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z984 28),Z5138,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1903,Z6881,Z1903,Z1903⟩,Z2668⟩,⟨⟨Z480,Z4274,Z480,Z480⟩,⟨Z1129,(R Z5357 u100 100),Z1129,Z1129⟩,⟨(R (R Z2080 u112 112) u120 120),Z7233,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z641,(R (R Z4667 u112 112) u124 124),Z641,Z641⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5687 u100 100) u112 112),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u44 Z2258 44),Z7630,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3413⟩⟩,⟨⟨⟨Z181,Z3735,Z181,Z181⟩,⟨Z891,Z4947,Z891,Z891⟩,⟨Z1765,Z6731,Z1765,Z1765⟩,Z2567⟩,⟨⟨(R u7 Z340 7),(R Z4002 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1015,(R Z5185 u124 124),Z1015,Z1015⟩,⟨Z1943,Z6900,Z1943,Z1943⟩,(R (R Z2714 u120 120) u124 124)⟩,⟨⟨Z515,Z4408,Z515,Z515⟩,⟨(R u71 Z1169 71),(R Z5383 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z7363,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z678,Z4754,Z678,Z678⟩,⟨Z1485,(R Z5723 u124 124),Z1485,Z1485⟩,⟨(R Z2318 u61 61),Z7732,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z736 71),(R Z4840 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1581 96),(R Z5769 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2367 62),Z7835,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z268,Z3786,Z268,Z268⟩,⟨Z915,(R Z5029 u112 112),Z915,Z915⟩,⟨(R u44 Z1823 44),Z6809,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2632⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1067,(R Z5261 u112 112),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z7016,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u44 Z564 44),Z4524,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u121 Z1268 121),(R Z5544 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z7490,Z2207,Z2207⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z790 96),(R Z4874 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1694 65),(R Z5812 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2451 u112 112) u127 127)⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z972 28),(R Z5081 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1841,Z6854,Z1841,Z1841⟩,Z2656⟩,⟨⟨Z457,Z4220,Z457,Z457⟩,⟨Z1098,(R Z5301 u124 124),Z1098,Z1098⟩,⟨Z2024,Z7174,Z2024,Z2024⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨Z605,(R Z4614 u124 124),Z605,Z605⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5664 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u44 Z2245 44),Z7583,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3671,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z4919 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6081,Z1743,Z1743⟩,(R u57 Z2524 57)⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z988 28),(R Z5146 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1911,Z6886,Z1911,Z1911⟩,(R u56 Z2672 56)⟩,⟨⟨Z484,(R Z4286 u112 112),Z484,Z484⟩,⟨(R u7 Z1139 7),Z5363,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z7267,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u56 Z2888 56)⟩,⟨⟨Z649,(R Z4688 u124 124),Z649,Z649⟩,⟨(R u28 Z1414 28),(R Z5693 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u44 Z2262 44),Z7662,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3427⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3741,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z897,Z4975,Z897,Z897⟩,⟨Z1788,Z6751,Z1788,Z1788⟩,Z2582⟩,⟨⟨(R u7 Z344 7),(R Z4022 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1020 u92 92),Z5198,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1950,Z6912,Z1950,Z1950⟩,(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨⟨(R Z540 u91 91),(R Z4472 u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u71 Z1175 71),(R Z5390 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z7387,Z2136,Z2136⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4768,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5733 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2332,Z7789,Z2332,Z2332⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41623 ok41623)
