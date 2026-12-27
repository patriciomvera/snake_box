import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s23760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015860944044043) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1053962166686400564) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 7010501413119470108680) (lf 13490512069) (lf 13490512069)) (node (lf 17114783975) (lf 91266847473702) (lf 17114783975) (lf 17114783975))) (node (node (lf 109960357789828) (lf 8633995046589074866204) (lf 109960357789828) (lf 109960357789828)) (node (lf 11068262641749675245580) (lf 9150485882748046737466) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679505) (lf 7305649320498383061004) (lf 1679505) (lf 1679505)) (lf 3195173)) (node (node (lf 12013756563) (lf 136347495432232) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8486457146985404858440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 7969741118750436147220) (lf 136904298930377) (lf 136904298930377)) (lf 3490139)) (node (node (lf 18143888236565) (lf 8043735273822407524396) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 9371999954911015813216) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 7969714100451206758426) (lf 125909316706469) (lf 125909316706469)) (lf 136348770959400))) (node (node (node (lf 1204359) (lf 954848888546983964) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 1144050653250650164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 972852292208689160) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114775774) (lf 855785088431358000) (lf 17114775774) (lf 17114775774))) (node (node (lf 112710479126669) (lf 8634085118581622439964) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 918844280247222336) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 5682272796012252938260) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3506477)) (node (node (lf 116558702747780) (lf 1026937269984591912) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953542185) (lf 9150620998433449492552) (lf 35737953542185) (lf 35737953542185)) (node (lf 69825498701915) (lf 7231979442191768993812) (lf 69825498701915) (lf 69825498701915)) (lf 3506539)) (node (node (lf 10805813397) (lf 9150620983040286703660) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 630578717843881992) (lf 5033746499) (lf 5033746499)) (node (lf 16711999689) (lf 7969732118148251156512) (lf 16711999689) (lf 16711999689)) (lf 116557561364532))) (node (node (node (lf 4630618117) (lf 1008892084880834588) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 8265042165009354391606) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (node (lf 3514795) (lf 972878681964478520) (lf 3514795) (lf 3514795))) (node (node (lf 1433739) (lf 1035922479140667432) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 981901273039798336) (lf 3691421747) (lf 3691421747)) (node (lf 14564253847) (lf 6789095454835348815892) (lf 14564253847) (lf 14564253847)) (lf 3277119)) (node (node (lf 5973155863) (lf 1117021358502264872) (lf 5973155863) (lf 5973155863)) (node (lf 34638576050203) (lf 8412697198885266473044) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 6789122477532624715798) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3219847)) (node (node (lf 10805829783) (lf 109955995140148) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 7453151213295266594824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 7969876233336327274528) (lf 129207784521898) (lf 129207784521898)) (lf 1144016568389681163))) (node (node (node (lf 188423) (lf 9371783744745506291740) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 9372062982216054931510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 6125012663782550487052) (lf 1695947) (lf 1695947)) (lf 3211543)) (node (node (lf 9731940489) (lf 1144014369366392872) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1144037459110920256) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 7969714097152671875092) (lf 6510288981) (lf 6510288981)) (lf 3244363)) (node (node (lf 32437539397651) (lf 9371783753541599313964) (lf 32437539397651) (lf 32437539397651)) (node (lf 12483657884) (lf 9372062998708729348180) (lf 12483657884) (lf 12483657884)) (node (lf 15369789635) (lf 7305739397988488773654) (lf 15369789635) (lf 15369789635)) (lf 3489988619)) (node (node (lf 4362346513) (lf 1053952271081603124) (lf 4362346513) (lf 4362346513)) (node (lf 12027628456416746422278) (lf 6789095448238279049224) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023635) (lf 972867685371478052) (lf 2023635) (lf 2023635)) (lf 128649974513675)))) (node (node (node (node (lf 155659) (lf 1117018059967332363) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1035951066443415604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 738665113061720072) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781943) (lf 7453313359374526644262) (lf 16577781943) (lf 16577781943))) (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 8265096210403906191418) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1008919579920498832) (lf 738667312084975628) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3309863)) (node (node (lf 1946329107) (lf 981894675969933352) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 8412697192288196706376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 7969759133148945661972) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342687)) (node (node (lf 10477894764999764770828) (lf 9150539918246993887276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019321196232862) (lf 9150639028225121796196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029808136231) (lf 7969732114849716273178) (lf 61029808136231) (lf 61029808136231)) (lf 900814492534374444))) (node (node (node (lf 1335435) (lf 1116978477548240924) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8486340043499488362550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 7305739390291907379208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140204243140798) (lf 101162452189232) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7527046280383705464964) (lf 9150611967044938924060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 1026930672914726976) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 6789077440436839301140) (lf 119311307530389) (lf 119311307530389)) (lf 3244337)) (node (node (lf 12282159251) (lf 1026940568519524392) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 9371900864724097204300) (lf 66524279119913) (lf 66524279119913)) (node (lf 12913288357382577569822) (lf 8191237155624174780436) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309935)) (node (node (lf 1302559) (lf 100059853537332) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 7969624018563054534664) (lf 15235326147) (lf 15235326147)) (node (lf 2040009) (lf 7969741125347505913888) (lf 2040009) (lf 2040009)) (lf 136347495333899))) (node (node (node (lf 9463472261) (lf 1116978477548339228) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 8634031089679745056822) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980293) (lf 7010429357724455305228) (lf 13758980293) (lf 13758980293)) (lf 3293449)) (node (node (lf 1695879) (lf 100059182432296) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 1053958868151468096) (lf 3959873587) (lf 3959873587)) (node (lf 14161600663) (lf 7453178241490100633620) (lf 14161600663) (lf 14161600663)) (lf 3547567)) (node (node (lf 3825377289) (lf 981879282806980652) (lf 3825377289) (lf 3825377289)) (node (lf 12819325107) (lf 8486511196778003169364) (lf 12819325107) (lf 12819325107)) (node (lf 6510288929) (lf 7969714098252183502870) (lf 6510288929) (lf 6510288929)) (lf 85765396856843)) (node (node (lf 12819095707) (lf 123151745286196) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 5682272789415183171592) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 8191246169420499304480) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116553870213131))) (node (node (node (lf 1237127) (lf 981870486714056732) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 1008908577555349562) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 7453178237092054122508) (lf 14966972619) (lf 14966972619)) (lf 3408153)) (node (node (lf 1187977) (lf 1008908577555300392) (lf 1187977) (lf 1187977)) (node (lf 101717107957927) (lf 1144039658134208576) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 6789140490831622602772) (lf 66526963769417) (lf 66526963769417)) (lf 3440973)) (node (node (lf 85232590831888008332066826) (lf 981879282807078956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 8486529214475047567450) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 7969876227838769135638) (lf 15504007331) (lf 15504007331)) (lf 109960223064104)) (node (node (lf 123156108132508) (lf 1117004865827602484) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027736546106338197510) (lf 6125039683181291503624) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1728691) (lf 7453313358275015016484) (lf 1728691) (lf 1728691)) (lf 136348770959424)))) (node (node (node (node (lf 548883) (lf 1144040758250029158) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1053967664244621364) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495625) (lf 7453232278088559411208) (lf 13490495625) (lf 13490495625)) (node (lf 16712130777) (lf 7969849215037097885734) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269899) (lf 9150539909450900865052) (lf 1269899) (lf 1269899)) (node (lf 11611185293) (lf 8412724206189379584058) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 7969759128750899150860) (lf 14698586323) (lf 14698586323)) (lf 3522857)) (node (node (lf 46732801187861) (lf 1053952271081603112) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 8412724213885960978504) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066955) (lf 972858889278455828) (lf 122610245066955) (lf 122610245066955)) (lf 3424613)) (node (node (lf 1279039888305586188) (lf 9150566939844758159404) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 9372063008604333998182) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577781959) (lf 972862187813339162) (lf 16577781959) (lf 16577781959)) (lf 1053936879865249836))) (node (node (node (lf 1597603) (lf 7822194192156302082076) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 954863182198341686) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314784459) (lf 828737105609293832) (lf 129207314784459) (lf 129207314784459)) (node (lf 991329) (lf 7305793459875714990136) (lf 991329) (lf 991329))) (node (node (lf 647185) (lf 9150638988642703196188) (lf 647185) (lf 647185)) (node (lf 104465350082726) (lf 1144024264971190336) (lf 104465350082726) (lf 104465350082726)) (node (lf 117112082825364) (lf 7969669061156398088212) (lf 117112082825364) (lf 117112082825364)) (lf 3424565)) (node (node (lf 1543675913) (lf 1026943867054456872) (lf 1543675913) (lf 1543675913)) (node (lf 8120705081) (lf 8634103159368411021388) (lf 8120705081) (lf 8120705081)) (node (lf 17114603743) (lf 7969903248337021779988) (lf 17114603743) (lf 17114603743)) (lf 3539315)) (node (node (lf 6375612447) (lf 1116992771199516724) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 5903624711100845686792) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 7010591498306157215776) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 900819990092513334))) (node (node (node (lf 10000375941) (lf 8633895967397272535068) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 9371927874227233570870) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713499443340) (lf 7969660049559096819724) (lf 112713499443340) (lf 112713499443340)) (lf 3293453)) (node (node (lf 7600842271574581133446) (lf 119852807651368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 1026940568519524416) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568621060294) (lf 6125039689778361270292) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227975)) (node (node (lf 5972959241) (lf 1144008871808237612) (lf 5972959241) (lf 5972959241)) (node (lf 12550824091) (lf 8634103163766457532500) (lf 12550824091) (lf 12550824091)) (node (lf 15101272225) (lf 7969732112650693017622) (lf 15101272225) (lf 15101272225)) (lf 85766202163211)) (node (node (lf 14966841503) (lf 136347495432244) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 675614714117668872) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 747687701318516772) (lf 974947) (lf 974947)) (lf 123154362794048))) (node (node (node (lf 2751537157) (lf 1053928081825726492) (lf 2751537157) (lf 2751537157)) (node (lf 8633913991695816810634) (lf 1116994970222854202) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695949) (lf 6272613637970259607564) (lf 1695949) (lf 1695949)) (lf 3195163)) (node (node (lf 1812127763) (lf 109955995140136) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1117021358502264896) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7969732111551181389844) (lf 15101272277) (lf 15101272277)) (lf 3391829)) (node (node (lf 120409073901723) (lf 1053936877918748716) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 9371981937213971415130) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 8191327228716233981974) (lf 1876069) (lf 1876069)) (lf 123154362794024)) (node (node (lf 2617548835) (lf 1026937269984591924) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 7231844327605877866504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147447) (lf 8191237164420267802660) (lf 8121147447) (lf 8121147447)) (lf 1035937874518523976)))) (node (node (node (node (lf 1138821) (lf 1144050654123114616) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 1117019159478976564) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270217) (lf 6789167505832317108232) (lf 14564270217) (lf 14564270217)) (node (lf 2089087) (lf 828755793683021866) (lf 2089087) (lf 2089087))) (node (node (lf 42334217805837) (lf 9150566931048665137180) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 9371972912422530613306) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7231952416195958210572) (lf 14698569923) (lf 14698569923)) (lf 3326251)) (node (node (lf 954848892909928580) (lf 1026932871938015272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 9371954905720602493000) (lf 4362543159) (lf 4362543159)) (node (lf 122060489244826) (lf 7305739396888977145876) (lf 122060489244826) (lf 122060489244826)) (lf 3424615)) (node (node (lf 86322065875085) (lf 9150593961442522431532) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238511067168) (lf 5903588682303826657288) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892581) (lf 7969903251635556663322) (lf 1892581) (lf 1892581)) (lf 9060220980))) (node (node (node (lf 2483101701) (lf 819740897712701468) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1035927976698970166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 5534689831825006821388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3195139) (lf 7969885253729721565240) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 900814488306286632) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 1035940071326974016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352151) (lf 6051225691885624573972) (lf 14564352151) (lf 14564352151)) (lf 3359031)) (node (node (lf 3825475607) (lf 1117018059967332392) (lf 3825475607) (lf 3825475607)) (node (lf 16644513974) (lf 9150639015030982262860) (lf 16644513974) (lf 16644513974)) (node (lf 17114587355) (lf 7969687076654419230742) (lf 17114587355) (lf 17114587355)) (lf 3473785)) (node (node (lf 4228112407) (lf 954865381221548084) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 666607514862911496) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772434634) (lf 7969822190140798730272) (lf 15772434634) (lf 15772434634)) (lf 1008908580172857402))) (node (node (node (lf 13221666949) (lf 7822257242551085383708) (lf 13221666949) (lf 13221666949)) (node (lf 10920724719606218129416) (lf 9371972910223507357750) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7449731147) (lf 6272568601973985820684) (lf 7449731147) (lf 7449731147)) (lf 3244303)) (node (node (lf 3288473613) (lf 139646432870440) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 1026943867054456896) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568620961942) (lf 7010483405318030360596) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3408201)) (node (node (lf 10330573028833030733832) (lf 9371765739143089799212) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 855786745484361882) (lf 9150621005030519259220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 828744798566744086) (lf 7181475939) (lf 7181475939)) (lf 1026906483658555403)) (node (node (lf 4362346525) (lf 981894675969933364) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 7305586267904576503816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811059) (lf 7969759141945038684196) (lf 811059) (lf 811059)) (lf 125351036977163))) (node (node (node (lf 79791760605864921497911300) (lf 8265042150715703230492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 8265042167208377647162) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679561) (lf 6125057699778824273932) (lf 1679561) (lf 1679561)) (lf 3440925)) (node (node (lf 14161191059) (lf 123151745286184) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9150503904843137646664) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 6789149498030877360148) (lf 16711950553) (lf 16711950553)) (lf 3539285)) (node (node (lf 8043618172539944263818) (lf 8265042159511796252716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866551) (lf 9371972933313251541088) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603336999258325028) (lf 6272613645666841002010) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 126452897726504)) (node (node (lf 11476967587) (lf 1144030862041055284) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 6125057697579801018376) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114800375) (lf 6789167522324991524902) (lf 17114800375) (lf 17114800375)) (lf 1117009264881107028))))) (node (node (node (node (node (lf 155653) (lf 1117015862219309152) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1117012562409111604) (lf 15235080355) (lf 15235080355)) (node (lf 1646791) (lf 7305649318299359805448) (lf 1646791) (lf 1646791)) (node (lf 2089207) (lf 7010591501604692099110) (lf 2089207) (lf 2089207))) (node (node (lf 109960827576454) (lf 9150503880653881835548) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351106279510458404) (lf 9371846811632964010042) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1843401) (lf 7453223273088327909388) (lf 1843401) (lf 1843401)) (lf 3162407)) (node (node (lf 14161240211) (lf 139646432968744) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554312) (lf 747678909386244116) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3539291)) (node (node (lf 18143888236557) (lf 8265096202707324796972) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 9372063005305799114848) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369543845) (lf 720660610156855322) (lf 15369543845) (lf 15369543845)) (lf 139647037456424))) (node (node (node (lf 1335431) (lf 981870486713860124) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 837769590544482358) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 74774173057032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114775742) (lf 882806686598234160) (lf 17114775742) (lf 17114775742))) (node (node (lf 112710479093893) (lf 9150593952646429409308) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 954873077803057216) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 5903633724897170210836) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522861)) (node (node (lf 1237015) (lf 1117009263874179112) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 9371981927318366765128) (lf 4362543157) (lf 4362543157)) (node (lf 12913153249393756454942) (lf 7969849205141493235732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3539307)) (node (node (lf 10805813389) (lf 9150638997438796218412) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 6789032397843495747592) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 747685502295261216) (lf 2040037) (lf 2040037)) (lf 123154362794036))) (node (node (node (lf 2483200005) (lf 1026906483658752028) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 9150485880549023481910) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (node (lf 3383707) (lf 7969885257028256448574) (lf 3383707) (lf 3383707))) (node (node (lf 1695883) (lf 1053936877918584872) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 1008922871206674496) (lf 3959857203) (lf 3959857203)) (node (lf 16577667223) (lf 7010456383720266088468) (lf 16577667223) (lf 16577667223)) (lf 3309887)) (node (node (lf 2214764553) (lf 1144050653250650152) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629418) (lf 9150566961834990714964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 7010483406417541988374) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 12819112095) (lf 112155286831156) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 7969660047360073564168) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438324327) (lf 8191237162221244547104) (lf 69826438324327) (lf 69826438324327)) (lf 1144016569262653498))) (node (node (node (lf 319495) (lf 900805692213428252) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 900822184887844922) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 6272586616372495335436) (lf 1695943) (lf 1695943)) (lf 3227927)) (node (node (lf 10805715085) (lf 102258876825640) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1035953265466703936) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 8191075026037589147668) (lf 66526426865737) (lf 66526426865737)) (lf 3260747)) (node (node (lf 50029725442067) (lf 900814488306450476) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7969822184643240591382) (lf 15369789603) (lf 15369789603)) (lf 100064618266664)) (node (node (lf 6510092321) (lf 1117002666804314164) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 7969687068957837836296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 7010591500505180471332) (lf 2023603) (lf 2023603)) (lf 128652189450304)))) (node (node (node (node (lf 286731) (lf 1117019160485757030) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1053965465221333044) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 6272640657369000624136) (lf 13490512009) (lf 13490512009)) (node (lf 2023607) (lf 7969822193439333613606) (lf 2023607) (lf 2023607))) (node (node (lf 352267) (lf 8412670146501176623132) (lf 352267) (lf 352267)) (node (lf 11611234469) (lf 9150539925943575281722) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 6789149493632830849036) (lf 1728595) (lf 1728595)) (lf 3326247)) (node (node (lf 3557007381) (lf 1008916274136809512) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 8634058121173113978952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 828743699055116308) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 9371900847131911159852) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019320927797406) (lf 9371999957110039068772) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13208400242012121219110) (lf 6789149501329412243482) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 954857684640038923))) (node (node (node (lf 1597579) (lf 1144000075715117084) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9150422830154240180278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 7453313342881852227592) (lf 120410416455883) (lf 120410416455883)) (node (lf 1040505) (lf 972881979022753840) (lf 1040505) (lf 1040505))) (node (node (lf 7527046286980976582794) (lf 9371972895929856196636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1035937872303685696) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 7010438369321756573716) (lf 119311307415701) (lf 119311307415701)) (lf 3309873)) (node (node (lf 12282224791) (lf 1035947767908483112) (lf 12282224791) (lf 12282224791)) (node (lf 8120639541) (lf 9150566957436944203852) (lf 8120639541) (lf 8120639541)) (node (lf 15101321435) (lf 882786898207604756) (lf 15101321435) (lf 15101321435)) (lf 3342703)) (node (node (lf 2214846491) (lf 954863182198259764) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 630578722004631560) (lf 13624729795) (lf 13624729795)) (node (lf 136354878750920) (lf 7969759139746015428640) (lf 136354878750920) (lf 136354878750920)) (lf 136348770959412))) (node (node (node (lf 10000343173) (lf 1144000075715215388) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 9150539923744552026166) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980237) (lf 7231790286609372577804) (lf 13758980237) (lf 13758980237)) (lf 3178765)) (node (node (lf 1433759) (lf 4295393320) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 1117009263874179136) (lf 12550856883) (lf 12550856883)) (node (lf 16577716423) (lf 7969687075554907602964) (lf 16577716423) (lf 16577716423)) (lf 3342661)) (node (node (lf 5972860937) (lf 1008900880973856812) (lf 5972860937) (lf 5972860937)) (node (lf 12819325099) (lf 8634085149367948017748) (lf 12819325099) (lf 12819325099)) (node (lf 15101321433) (lf 6272631657866327261206) (lf 15101321433) (lf 15101321433)) (lf 85771235524636)) (node (node (lf 14966579355) (lf 125351036977204) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 5903633718300100444168) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584176538449985582) (lf 7969903254934091546656) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 116557561364544))) (node (node (node (lf 1368199) (lf 1008892084880932892) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 1026922976333267002) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 7969687071156861091852) (lf 14966972615) (lf 14966972615)) (lf 3424537)) (node (node (lf 1319057) (lf 1053944574500093992) (lf 1319057) (lf 1319057)) (node (lf 101717107957911) (lf 1053968763756265536) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 7010501419716539875348) (lf 6510288969) (lf 6510288969)) (lf 3490125)) (node (node (lf 85232590957989897410068490) (lf 1008900880973955116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 9150612001129799385178) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772442819) (lf 8191237156723686408214) (lf 15772442819) (lf 15772442819)) (lf 116557292929064)) (node (node (lf 1008894837821505680) (lf 1144026463994478644) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503794375) (lf 720650710391455752) (lf 15503794375) (lf 15503794375)) (node (lf 135255098540210) (lf 828752498772082724) (lf 135255098540210) (lf 135255098540210)) (lf 139646432968715)))) (node (node (node (node (lf 548899) (lf 1144040757645852683) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1117018059967332404) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 7969741112153366380552) (lf 14564270277) (lf 14564270277)) (node (lf 16712130745) (lf 7969876236634862157862) (lf 16712130745) (lf 16712130745))) (node (node (lf 1400971) (lf 9371900838335818137628) (lf 1400971) (lf 1400971)) (node (lf 95119165653132) (lf 8486511182484352008250) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794259) (lf 828739301008605196) (lf 1794259) (lf 1794259)) (lf 3195179)) (node (node (lf 117108525670547) (lf 1117002666804314152) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 8486511190180933402696) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 81371242823700) (lf 122610245066907) (lf 122610245066907)) (lf 3457381)) (node (node (lf 88521223397525) (lf 9371927868729675431980) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 9372063010803357253738) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 7305739400187512029210) (lf 15503777959) (lf 15503777959)) (lf 1116987273641295883))) (node (node (node (lf 7158066364012550996100) (lf 8412490002516081475612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 981884780365217846) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314800843) (lf 7969876220142187741192) (lf 129207314800843) (lf 129207314800843)) (node (lf 991297) (lf 7969876246530466807864) (lf 991297) (lf 991297))) (node (node (lf 81605370723245044590002182) (lf 9371999917527620468764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 954875276826345536) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761551593620) (lf 8191029990041315360788) (lf 118761551593620) (lf 118761551593620)) (lf 3473717)) (node (node (lf 3825393685) (lf 1035951066443415592) (lf 3825393685) (lf 3825393685)) (node (lf 8120639529) (lf 9150611993433217990732) (lf 8120639529) (lf 8120639529)) (node (lf 15101321375) (lf 909808495971876884) (lf 15101321375) (lf 15101321375)) (lf 3252619)) (node (node (lf 2080595991) (lf 1144014369366392884) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 6051198663690790535176) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 7231952427191074488352) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116992772475125814))) (node (node (node (lf 11074117765) (lf 9150404801462079504412) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 9150593966940080570422) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 8191020978444014092300) (lf 1695823) (lf 1695823)) (lf 3326221)) (node (node (lf 1187857) (lf 123151745187880) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1035947767908483136) (lf 12550824083) (lf 12550824083)) (node (lf 999917878626533526) (lf 6272613642368306118676) (lf 999917878626533526) (lf 999917878626533526)) (lf 3260743)) (node (node (lf 5973155873) (lf 6863008545114027376684) (lf 5973155873) (lf 5973155873)) (node (lf 12550758555) (lf 9150611997831264501844) (lf 12550758555) (lf 12550758555)) (node (lf 123709958062240) (lf 6789149499130388987926) (lf 123709958062240) (lf 123709958062240)) (lf 900805696441352220)) (node (node (lf 1318945) (lf 139646432968756) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 6789077433839769534472) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 6789149506826970382372) (lf 974931) (lf 974931)) (lf 123151745286155))) (node (node (node (lf 4899020805) (lf 1116978477548437532) (lf 4899020805) (lf 4899020805)) (node (lf 8633913990596238000266) (lf 1144016568389730362) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695945) (lf 6789122472035066576908) (lf 1695945) (lf 1695945)) (lf 3244315)) (node (node (lf 10134659219) (lf 112155286831144) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1144042956669141056) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 8191093040436098662420) (lf 14564368585) (lf 14564368585)) (lf 3424597)) (node (node (lf 120409073868947) (lf 1116987273641459756) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 9372063002007264231514) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 195719848542276) (lf 972859990266806294) (lf 195719848542276) (lf 195719848542276)) (lf 123151745089547)) (node (node (lf 2885984291) (lf 1035944469373550644) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7305631303900850290696) (lf 1646665) (lf 1646665)) (node (lf 8523800679) (lf 7969885242734605287460) (lf 8523800679) (lf 8523800679)) (lf 1117002667811340360)))) (node (node (node (node (lf 1204357) (lf 774704900767809564) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 1144040757645852724) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646729) (lf 828737101985349640) (lf 1646729) (lf 1646729)) (node (lf 8523735135) (lf 972870983906361386) (lf 8523735135) (lf 8523735135))) (node (node (lf 80999653353768227677749252) (lf 9371927859933582409756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 9150620990736868098106) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 7305739392490930634764) (lf 14698569875) (lf 14698569875)) (lf 3375405)) (node (node (lf 116558702747794) (lf 1117004865827602472) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655849) (lf 9150611991234194735176) (lf 3825655849) (lf 3825655849)) (node (lf 122060489179290) (lf 7453313349478921994260) (lf 122060489179290) (lf 122060489179290)) (lf 3359083)) (node (node (lf 10537361557) (lf 9371954890327439704108) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 6051162634893771505672) (lf 1597507) (lf 1597507)) (node (lf 16711999717) (lf 6125057710773940551712) (lf 16711999717) (lf 16711999717)) (lf 4295393291))) (node (node (node (lf 4630585349) (lf 85766202359836) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1053942375476887606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 5682263784414951669772) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3252619) (lf 8191246182614638837816) (lf 3252619) (lf 3252619))) (node (node (lf 1433745) (lf 954857684640038952) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 1053954470104891456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054535) (lf 6125012668180596998164) (lf 14967054535) (lf 14967054535)) (lf 3359035)) (node (node (lf 5972959255) (lf 1144039658134208552) (lf 5972959255) (lf 5972959255)) (node (lf 16644513974) (lf 9371999943915899535436) (lf 16644513974) (lf 16644513974)) (node (lf 14967070879) (lf 693636813369327638) (lf 14967070879) (lf 14967070879)) (lf 3506553)) (node (node (lf 6375596055) (lf 1008908577555300404) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 6789068426640514777096) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772434602) (lf 8191183119025716002848) (lf 15772434602) (lf 15772434602)) (lf 1035930178205564986))) (node (node (node (lf 13221798021) (lf 8043618171436002656284) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9150620988537844842550) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 675616913140924428) (lf 6375989319) (lf 6375989319)) (lf 3260687)) (node (node (lf 2214731785) (lf 837769590141796392) (lf 2214731785) (lf 2214731785)) (node (lf 11363446580124630417428) (lf 1035951066443415616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108007568218308758) (lf 7231844334202947633172) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3490121)) (node (node (lf 1269787) (lf 837764092986343468) (lf 1269787) (lf 1269787)) (node (lf 1532077) (lf 9371981933915436531796) (lf 1532077) (lf 1532077)) (node (lf 7181492323) (lf 972859988790083606) (lf 7181492323) (lf 7181492323)) (lf 94567060045864)) (node (node (lf 6509830173) (lf 1008916274136809524) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 7969669054559328321544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 679987) (lf 828752495148138532) (lf 679987) (lf 679987)) (lf 126452897726528))) (node (node (node (lf 79174032212100) (lf 8412616103305648078876) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 8412616119798322495546) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758963857) (lf 6272631652368769122316) (lf 13758963857) (lf 13758963857)) (lf 3473693)) (node (node (lf 10403111059) (lf 125351036977192) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 8043735289215570313288) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 7231871355800711905300) (lf 16711885001) (lf 16711885001)) (lf 3359067)) (node (node (lf 8043618171440365453450) (lf 9150485875051465343020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866543) (lf 9150621011627589025888) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848296484) (lf 6789122479731647971354) (lf 195719848296484) (lf 195719848296484)) (lf 128652189450280)) (node (node (lf 12013838499) (lf 1008926169741606964) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 6272631650169745866760) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130791) (lf 828753594659766310) (lf 16712130791) (lf 16712130791)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 286725) (lf 1144037459715145824) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1144034160575987764) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 7969732104954111623176) (lf 13490512009) (lf 13490512009)) (node (lf 17114783927) (lf 7231952430489609371686) (lf 17114783927) (lf 17114783927))) (node (node (lf 1138699) (lf 9371864809538799108124) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 8265060181606887161914) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1646737) (lf 7969732107153134878732) (lf 1646737) (lf 1646737)) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 918844280247222312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371900862525073948744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 7231889370199221420052) (lf 1794139) (lf 1794139)) (lf 3277151)) (node (node (lf 15944730714125) (lf 8412670155297269645356) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196298414) (lf 9150621013826612281444) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 125909249589412) (lf 6789140494130157486106) (lf 125909249589412) (lf 125909249589412)) (lf 94561490010123))) (node (node (node (lf 1597575) (lf 1008892084880736284) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8264979114614571089974) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7010591485112017682440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140204243140798) (lf 891813885987192880) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6346382602072256233604) (lf 9371954881531346681884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 981894675969933376) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 6124994653782087483412) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178801)) (node (node (lf 3691241495) (lf 1144030862041055272) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023605) (lf 9150639012831959007304) (lf 66524816023605) (lf 66524816023605)) (node (lf 12913288357932669026334) (lf 7453367392674450538516) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3260783)) (node (node (lf 10537312397) (lf 9371999926323713490988) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 7231754255613330292744) (lf 13624713411) (lf 13624713411)) (node (lf 1876169) (lf 6789149504627947126816) (lf 1876169) (lf 1876169)) (lf 125351036878859))) (node (node (node (lf 4630683653) (lf 1035913683047710748) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 8633995060882726027318) (lf 22542605918217) (lf 22542605918217)) (node (lf 182524098199620) (lf 666609713886167052) (lf 182524098199620) (lf 182524098199620)) (lf 3178761)) (node (node (lf 1302663) (lf 1116987273641295912) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 1026937269984591936) (lf 3557187619) (lf 3557187619)) (node (lf 14967005383) (lf 7231817312605183361044) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 3825475605) (lf 94562295382060) (lf 3825475605) (lf 3825475605)) (node (lf 1414164371814629402) (lf 9371927890719907987540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 7231844335302459260950) (lf 53332690018337) (lf 53332690018337)) (lf 3383707)) (node (node (lf 14966595743) (lf 116553870213172) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8191020976244990836744) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438291535) (lf 882793495277371424) (lf 69826438291535) (lf 69826438291535)) (lf 109960223064128))) (node (node (node (lf 581639) (lf 918820090991345692) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 954865381221597242) (lf 129204361732267) (lf 129204361732267)) (node (lf 1827023) (lf 6789095450437302304780) (lf 1827023) (lf 1827023)) (lf 3277079)) (node (node (lf 1187981) (lf 900822184887795752) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 1053967664244621376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 720657311621971988) (lf 5973385289) (lf 5973385289)) (lf 3293515)) (node (node (lf 50031738724379) (lf 918828887084367916) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 9150593986731289870426) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 8191183113528157863958) (lf 15772475619) (lf 15772475619)) (lf 9060220968)) (node (node (lf 88521290514576) (lf 1144024264971190324) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736542807803314182) (lf 693629116787933192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859795) (lf 7231952429390097743908) (lf 1859795) (lf 1859795)) (lf 136348502523968)))) (node (node (node (node (lf 548875) (lf 1117019159478976523) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 1117015860944044084) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 747672308155727880) (lf 14564270277) (lf 14564270277)) (node (lf 2039929) (lf 8191183122324250886182) (lf 2039929) (lf 2039929))) (node (node (lf 614411) (lf 8486457122796149047324) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 9371900854828492554298) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 6789167508031340363788) (lf 6107603027) (lf 6107603027)) (lf 3408169)) (node (node (lf 5704491029) (lf 1026930672914726952) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 9150566955237920948296) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 882786895388868628) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375461)) (node (node (lf 1279039888305635340) (lf 8265123224305089069100) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9371806279240076607646) (lf 9372063007504822370404) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007367) (lf 7453250302382673575962) (lf 15504007367) (lf 15504007367)) (lf 1008900880973791243))) (node (node (node (lf 1335443) (lf 774704901304713244) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 9371783759039157452854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 7969822176946659196936) (lf 120410282221763) (lf 120410282221763)) (node (lf 1040481) (lf 7231979461982978293816) (lf 1040481) (lf 1040481))) (node (node (lf 7527046286980775231620) (lf 8634112140179386712092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1053952271081603136) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 7305586274501646270484) (lf 118761551708356) (lf 118761551708356)) (lf 3375413)) (node (node (lf 819742003734659206) (lf 1117012562409111592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543145) (lf 9150593979034708475980) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 7969885233938512265236) (lf 140202833862875) (lf 140202833862875)) (lf 3482023)) (node (node (lf 2214846487) (lf 981884780365135924) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 5534689829625983565832) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 828750296124882976) (lf 1925227) (lf 1925227)) (lf 139646432870411))) (node (node (node (lf 11074084997) (lf 819740898383806492) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 8412697182392592056374) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 7305577262904345001996) (lf 112713566560397) (lf 112713566560397)) (lf 3195149)) (node (node (lf 1695903) (lf 109955995041832) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1144030862041055296) (lf 12282388643) (lf 12282388643)) (node (lf 14966907031) (lf 693635713857699860) (lf 14966907031) (lf 14966907031)) (lf 3162439)) (node (node (lf 5973155861) (lf 1053936877918650412) (lf 5973155861) (lf 5973155861)) (node (lf 12819325083) (lf 9150593983432754987092) (lf 12819325083) (lf 12819325083)) (node (lf 123710025179297) (lf 738672805482364950) (lf 123710025179297) (lf 123710025179297)) (lf 837755296490422279)) (node (node (lf 12819095703) (lf 126450682822708) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 6051207670890045292552) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503584176538181550126) (lf 972865487824945184) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 119856096297024))) (node (node (node (lf 1630343) (lf 1026906483658850332) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1035930175722225722) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214409) (lf 693631315811188748) (lf 13893214409) (lf 13893214409)) (lf 3490073)) (node (node (lf 1204243) (lf 1116994970222805032) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1117019159478976576) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 7231862348601457147924) (lf 8120967257) (lf 8120967257)) (lf 3539277)) (node (node (lf 120407060603027) (lf 1026915279751872556) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 9371972930014716657754) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442787) (lf 7969885235038023893014) (lf 15772442787) (lf 15772442787)) (lf 116553870016523)) (node (node (lf 123156108132496) (lf 981901273039798324) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503777987) (lf 6789122469836043321352) (lf 15503777987) (lf 15503777987)) (node (lf 8523817079) (lf 7969849213937586257956) (lf 8523817079) (lf 8523817079)) (lf 954873081225707592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021359777448042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1144039658134208564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 747672312316477448) (lf 119310502109321) (lf 119310502109321)) (node (lf 16711884985) (lf 7969885243834116915238) (lf 16711884985) (lf 16711884985))) (node (node (lf 1663115) (lf 8265123215508996046876) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 9150593969139103825978) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 972854491231944716) (lf 1728707) (lf 1728707)) (lf 3260715)) (node (node (lf 117108525670533) (lf 1144024264971190312) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136309) (lf 8634085142770878251080) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 7010591491709087449108) (lf 122610245001371) (lf 122610245001371)) (lf 3506533)) (node (node (lf 88521223397517) (lf 8412724198492798189612) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 5460866824533992112136) (lf 4362592289) (lf 4362592289)) (node (lf 127008828350631) (lf 7969849208440028119066) (lf 127008828350631) (lf 127008828350631)) (lf 1116987274916986924))) (node (node (node (lf 872488965) (lf 8633850931400998748188) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 1008906378532094006) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 7969885227341442498568) (lf 129207314768067) (lf 129207314768067)) (node (lf 794689) (lf 882806689416904760) (lf 794689) (lf 794689))) (node (node (lf 1187979) (lf 9372062967922403770396) (lf 1187979) (lf 1187979)) (node (lf 26941055115281) (lf 1008918473160097856) (lf 26941055115281) (lf 26941055115281)) (node (lf 14967054547) (lf 675621315348185108) (lf 14967054547) (lf 14967054547)) (lf 3506485)) (node (node (lf 5972877333) (lf 1117015860944044072) (lf 5972877333) (lf 5972877333)) (node (lf 1515702) (lf 8634112166567665778764) (lf 1515702) (lf 1515702)) (node (lf 140202833862815) (lf 8191327227616722354196) (lf 140202833862815) (lf 140202833862815)) (lf 3408249)) (node (node (lf 4228112411) (lf 102258876825652) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 6124985639985762959368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 7305739403486046912544) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 102258876825611))) (node (node (node (lf 13221601413) (lf 837755296893321244) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145828) (lf 9371954895824997842998) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302214727) (lf 666609718046916620) (lf 5302214727) (lf 5302214727)) (lf 3162383)) (node (node (lf 1140957193) (lf 125351036878888) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 1117012562409111616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568621060246) (lf 720657307461222420) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3293511)) (node (node (lf 5973155849) (lf 819749694476828716) (lf 5973155849) (lf 5973155849)) (node (lf 105015911276715) (lf 9371972926716181774420) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 7969741119849947774998) (lf 1859683) (lf 1859683)) (lf 954848892238331932)) (node (node (lf 2214846493) (lf 918844280247222324) (lf 2214846493) (lf 2214846493)) (node (lf 8412670172896167502018) (lf 7010438362724686807048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974899) (lf 6789167521225479897124) (lf 974899) (lf 974899)) (lf 123154631229504))) (node (node (node (lf 4899086345) (lf 1144000075715313692) (lf 4899086345) (lf 4899086345)) (node (lf 8633913991695749628042) (lf 7822320309438543102010) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843407) (lf 7453205258689818394636) (lf 1843407) (lf 1843407)) (lf 3277083)) (node (node (lf 10403094675) (lf 116553870213160) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1144050653250650176) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 6272640663966070390804) (lf 16711885013) (lf 16711885013)) (lf 3473749)) (node (node (lf 6862900449933387776138) (lf 1144008871808335916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309487) (lf 8486529217773582450784) (lf 105015911309487) (lf 105015911309487)) (node (lf 195719848542244) (lf 6051252716781923729434) (lf 195719848542244) (lf 195719848542244)) (lf 125353386082344)) (node (node (lf 2886000675) (lf 1053958868151468084) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 7969714090555602108424) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800631) (lf 972867686848200740) (lf 8523800631) (lf 8523800631)) (lf 1144024265575612488)))) (node (node (node (node (lf 1335429) (lf 85765396955164) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 1117021358502264884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 891787497708060680) (lf 14564270217) (lf 14564270217)) (node (lf 8523604031) (lf 7305739408983605051434) (lf 8523604031) (lf 8523604031))) (node (node (lf 81000833945388945089052676) (lf 8412724189696705167388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9371981919621785370682) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7969822179145682452492) (lf 1744981) (lf 1744981)) (lf 3440941)) (node (node (lf 116558232961156) (lf 981901273039798312) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136297) (lf 9371972920119112007752) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410617757850) (lf 7969822183543728963604) (lf 120410617757850) (lf 120410617757850)) (lf 3441003)) (node (node (lf 10537361549) (lf 9150611975841031946284) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 6124949611188743929864) (lf 4765294659) (lf 4765294659)) (node (lf 2040039) (lf 738678303040503840) (lf 2040039) (lf 2040039)) (lf 109960223064116))) (node (node (node (lf 1409392645) (lf 900805692213329948) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1116992771199598646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 5903624713299868942348) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3318163) (lf 891813888671662136) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 981879282806915112) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 1117004865827602496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967054487) (lf 6272586620770541846548) (lf 14967054487) (lf 14967054487)) (lf 3440955)) (node (node (lf 3825393673) (lf 1117019159478976552) (lf 3825393673) (lf 3825393673)) (node (lf 2031801) (lf 9372062994310682837068) (lf 2031801) (lf 2031801)) (node (lf 17114587343) (lf 6051252714582900473878) (lf 17114587343) (lf 17114587343)) (lf 3539321)) (node (node (lf 6375858207) (lf 1116994970222805044) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 7231790284410349322248) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772237994) (lf 7969849211738563002400) (lf 15772237994) (lf 15772237994)) (lf 1053944576715079738))) (node (node (node (lf 1105927) (lf 8264979100320919928860) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 9371981917422762115126) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 7969669056758351577100) (lf 7449731143) (lf 7449731143)) (lf 3293455)) (node (node (lf 3288473609) (lf 100059853537320) (lf 3288473609) (lf 3288473609)) (node (lf 1387137825643986964) (lf 1053965465221333056) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 7305631310497920057364) (lf 1777753) (lf 1777753)) (lf 3162443)) (node (node (lf 32437673631771) (lf 8264979109117012951084) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532061) (lf 9150639019429028773972) (lf 1532061) (lf 1532061)) (node (lf 15504023779) (lf 7010591492808599076886) (lf 15504023779) (lf 15504023779)) (lf 94560953106443)) (node (node (lf 53328528777233) (lf 1026930672914726964) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172896167501956) (lf 675614718278418440) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1666396739890462770) (lf 882795691481890852) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126450682822667))) (node (node (node (lf 900799099506311300) (lf 9150485866255372320796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8486403096093294919738) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843405) (lf 6789140486433576091660) (lf 1843405) (lf 1843405)) (lf 3490077)) (node (node (lf 12013723795) (lf 126450682822696) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 8265096218100487585864) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 7305658332095684329492) (lf 136904298930389) (lf 136904298930389)) (lf 3440987)) (node (node (lf 8043618172539877081226) (lf 9150503889449974857772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866527) (lf 9371981940512506298464) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789637) (lf 7010483408616565243930) (lf 15369789637) (lf 15369789637)) (lf 136348502523944)) (node (node (lf 15235063971) (lf 1026940568519524404) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061188648968) (lf 738665108900970504) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2040055) (lf 909818389160394790) (lf 2040055) (lf 2040055)) (lf 1035951066443415563))))) (node (node (node (node (node (lf 548869) (lf 1144037459110920203) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1026943867054456884) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 8191093033839028895752) (lf 14564270279) (lf 14564270279)) (node (lf 2023655) (lf 7305739406784581795878) (lf 2023655) (lf 2023655))) (node (node (lf 106507) (lf 8043735265026314502172) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 8043735281518988918842) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1843345) (lf 8191093036038052151308) (lf 1843345) (lf 1843345)) (lf 3260711)) (node (node (lf 1220629) (lf 954873077803057192) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8265123239698251857992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 7453250299084138692628) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 18143888187405) (lf 8634031084182186917932) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196298398) (lf 9371981942711529554020) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892455) (lf 7453223280784909303834) (lf 1892455) (lf 1892455)) (lf 94562295316491))) (node (node (node (lf 1204363) (lf 1026906483658653724) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 8412553067204515938358) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 7231952413996934955016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114579134) (lf 909828284765110320) (lf 17114579134) (lf 17114579134))) (node (node (lf 7526974222789667537028) (lf 8634103132980131954716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1008916274136809536) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 6272568606372032331796) (lf 119311307530437) (lf 119311307530437)) (lf 3211569)) (node (node (lf 10256632915856606773254) (lf 1008926169741606952) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3825639465) (lf 9372062992111659581512) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 7969876226739257507860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3285391)) (node (node (lf 720662262378037388) (lf 9372062976718496792620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 7305541231908302716936) (lf 14161584323) (lf 14161584323)) (node (lf 16711983305) (lf 7231871362397781671968) (lf 16711983305) (lf 16711983305)) (lf 136348502523956))) (node (node (node (lf 4630814725) (lf 1053928081825628188) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 8265096208204882935862) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495237412451287052) (lf 6789068428839538032652) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227913)) (node (node (lf 1433735) (lf 1144008871808172072) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 1035944469373550656) (lf 3557187603) (lf 3557187603)) (node (lf 14967005335) (lf 7305604288900155785236) (lf 14967005335) (lf 14967005335)) (lf 3408193)) (node (node (lf 5972959253) (lf 954857684640104492) (lf 5972959253) (lf 5972959253)) (node (lf 1414162721943142426) (lf 8412724220483030745172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 7305631311597431685142) (lf 6510338081) (lf 6510338081)) (lf 774704900767711243)) (node (node (lf 10671579287) (lf 119852807749684) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 666607519023661064) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438291503) (lf 7969885240535582031904) (lf 69826438291503) (lf 69826438291503)) (lf 109955995140107))) (node (node (node (lf 1122439) (lf 954848888547180572) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 981886979388473402) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 7305604284502109274124) (lf 13893198023) (lf 13893198023)) (lf 3326231)) (node (node (lf 10805715081) (lf 981886979388424232) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091763) (lf 1117018059967332416) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 738671705970737172) (lf 8120901717) (lf 8120901717)) (lf 3342667)) (node (node (lf 85231410240267290920763402) (lf 954857684640202796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 9371954915616207143002) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 7305793441184017317910) (lf 15504007363) (lf 15504007363)) (lf 4295294987)) (node (node (lf 1008894837821505680) (lf 1053954470104891444) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106405347334) (lf 6051252706886319079432) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859763) (lf 7305739405685070168100) (lf 1859763) (lf 1859763)) (lf 136347495432203)))) (node (node (node (node (lf 286739) (lf 1117019160754192486) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1144037459110920244) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646789) (lf 6789149491433807593480) (lf 1646789) (lf 1646789)) (node (lf 1693419988264353848) (lf 828753598283710502) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1155211) (lf 8634031075386093895708) (lf 1155211) (lf 1155211)) (node (lf 11611234445) (lf 9371927876426256826426) (lf 11611234445) (lf 11611234445)) (node (lf 1745107) (lf 7453250294686092181516) (lf 1745107) (lf 1745107)) (lf 3457321)) (node (node (lf 5704687637) (lf 1035937872303685672) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 9371927884122838220872) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558295504352788506) (lf 891794094777827348) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391845)) (node (node (lf 1279038238836817932) (lf 8486484153190006341676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356228145) (lf 9150639029324633423974) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504007335) (lf 7969759136447480545306) (lf 15504007335) (lf 15504007335)) (lf 1026915279751708683))) (node (node (node (lf 1597587) (lf 774704902110019612) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 918834384642506806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 8191183105831576469512) (lf 129206375243971) (lf 129206375243971)) (node (lf 1040449) (lf 7305766438277950718008) (lf 1040449) (lf 1040449))) (node (node (lf 253969) (lf 9150620974244193681436) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 1117002666804314176) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708308) (lf 7453160227091591118868) (lf 118761551708308) (lf 118761551708308)) (lf 3391797)) (node (node (lf 2214780949) (lf 1144034160575987752) (lf 2214780949) (lf 2214780949)) (node (lf 66524816023593) (lf 9371954907919625748556) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101321423) (lf 8191246162823429537812) (lf 15101321423) (lf 15101321423)) (lf 3359091)) (node (node (lf 4228128799) (lf 1008906378532012084) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 5682263782215928414216) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 972865486348222496) (lf 61030076604459) (lf 61030076604459)) (lf 100059853537291))) (node (node (node (lf 13221568645) (lf 7822239228152575868956) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 9150566945342316298294) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758931085) (lf 7453151215494289850380) (lf 13758931085) (lf 13758931085)) (lf 3244301)) (node (node (lf 1695919) (lf 116553870114856) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1008926169741606976) (lf 12282388627) (lf 12282388627)) (node (lf 16577519767) (lf 6051252713483388846100) (lf 16577519767) (lf 16577519767)) (lf 3211591)) (node (node (lf 3825475593) (lf 1116987273641361452) (lf 3825475593) (lf 3825475593)) (node (lf 12550824107) (lf 9371954912317672259668) (lf 12550824107) (lf 12550824107)) (node (lf 15101321377) (lf 6789140491931134230550) (lf 15101321377) (lf 15101321377)) (lf 837755301926486044)) (node (node (lf 14966579351) (lf 128649974513716) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 6124994647185017716744) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361574202983892762670) (lf 6272640672762163413028) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 123151745286151))) (node (node (node (lf 1122313) (lf 1035913683047809052) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1053944574500143162) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101190349) (lf 6051252709085342334988) (lf 15101190349) (lf 15101190349)) (lf 3522841)) (node (node (lf 1543675923) (lf 1144016568389681192) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1144040757645852736) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 7305649324896429572116) (lf 8120901705) (lf 8120901705)) (lf 3375445)) (node (node (lf 120409073885339) (lf 1035922479140831276) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 9150621008329054142554) (lf 69823216705591) (lf 69823216705591)) (node (lf 8634112179769926238370) (lf 8191246163922941165590) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 119855827861544)) (node (node (lf 123156108116112) (lf 1008922871206674484) (lf 123156108116112) (lf 123156108116112)) (node (lf 15503843527) (lf 7010483398720960593928) (lf 15503843527) (lf 15503843527)) (node (lf 8121147495) (lf 7305793448880598712356) (lf 8121147495) (lf 8121147495)) (lf 1008916276754251848)))) (node (node (node (node (lf 1106053) (lf 1144050653250650123) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 1053968763756265524) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777865) (lf 765686706665242632) (lf 1777865) (lf 1777865)) (node (lf 136905708208312) (lf 8191327237512327004198) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1155085) (lf 8412697168098940895260) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 9371954898024021098554) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 7010591487311040937996) (lf 1728659) (lf 1728659)) (lf 3309867)) (node (node (lf 85771907383428) (lf 954875276826345512) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 9150593976835685220424) (lf 35737953558569) (lf 35737953558569)) (node (lf 122060489244874) (lf 7231952420594004721684) (lf 122060489244874) (lf 122060489244874)) (lf 3539301)) (node (node (lf 10805813403) (lf 8486511174787770613804) (lf 10805813403) (lf 10805813403)) (node (lf 4362477601) (lf 5682227753418909384712) (lf 4362477601) (lf 4362477601)) (node (lf 1108012517094375590) (lf 7969885237237047148570) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 102263909990452))) (node (node (node (lf 1409359877) (lf 9371720694350722990108) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1026920777310011446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 972852293685411848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3187075) (lf 7453376419664914595896) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 94562295316520) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 1026932871938015296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564352199) (lf 5903651739295679725588) (lf 14564352199) (lf 14564352199)) (lf 3522869)) (node (node (lf 2214780937) (lf 1144037459110920232) (lf 2214780937) (lf 2214780937)) (node (lf 16644513974) (lf 9150621000632472748108) (lf 16644513974) (lf 16644513974)) (node (lf 14967070927) (lf 972858890755178516) (lf 14967070927) (lf 14967070927)) (lf 3449251)) (node (node (lf 6375596059) (lf 900822184887795764) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 6272559592575707807752) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 7453313356075991760928) (lf 129207851638955) (lf 129207851638955)) (lf 954865381221548043))) (node (node (node (lf 11074183301) (lf 7379535384781250838556) (lf 11074183301) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 9150611981338590085174) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989323) (lf 6051207673089068548108) (lf 6375989323) (lf 6375989323)) (lf 3211535)) (node (node (lf 2214731789) (lf 136347495333928) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869924) (lf 1144034160575987776) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108004269683425430) (lf 6789122476433113088020) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3342663)) (node (node (lf 10330573028833030750228) (lf 9150404810258172526636) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 105015911211163) (lf 8634112170965712289876) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 765694403246637078) (lf 6913040483) (lf 6913040483)) (lf 1008892084880637963)) (node (node (lf 4362346527) (lf 954873077803057204) (lf 4362346527) (lf 4362346527)) (node (lf 7822338331541218279556) (lf 7231799291609604079624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811091) (lf 7305676355290286866468) (lf 811091) (lf 811091)) (lf 125353386082368))) (node (node (node (lf 4899282953) (lf 7822320292945868685340) (lf 4899282953) (lf 4899282953)) (node (lf 1417261) (lf 8043681238323460374586) (lf 1417261) (lf 1417261)) (node (lf 15101173961) (lf 7969714092754625363980) (lf 15101173961) (lf 15101173961)) (lf 3375389)) (node (node (lf 12013707411) (lf 119852807749672) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 8265060189303468556360) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 747678905225494548) (lf 15101272265) (lf 15101272265)) (lf 3490133)) (node (node (lf 8043492070650799079562) (lf 7822320301741961707564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309471) (lf 9150612004428334268512) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603336999258325028) (lf 6125039693076896153626) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 125351036780555)) (node (node (lf 11208532131) (lf 1117009263874179124) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 720650714552205320) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 765703199339659302) (lf 7986798647) (lf 7986798647)) (lf 1008922873824018516)))) (node (node (node (node (lf 1597573) (lf 85766202261532) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 1144042956669141044) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 909801896485978120) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 7969849217236121141290) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81000834017446539126980612) (lf 8486511165991677591580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 9372062984415078187066) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 7969849200743446724620) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3457325)) (node (node (lf 954848892909928580) (lf 1008922871206674472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 8634112164368642523208) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 8191183112428646236180) (lf 1826911) (lf 1826911)) (lf 3457387)) (node (node (lf 88521223348365) (lf 9371972904725949218860) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 6272523563778688778248) (lf 5033730115) (lf 5033730115)) (node (lf 1892553) (lf 6789140497428692369440) (lf 1892553) (lf 1892553)) (lf 116553870114827))) (node (node (node (lf 2483134469) (lf 981870486713958428) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1144014369366474806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 6051198665889813790732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3350935) (lf 909828287181176888) (lf 3350935) (lf 3350935))) (node (node (lf 1302667) (lf 1008900880973791272) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1144026463994478656) (lf 1466419) (lf 1466419)) (node (lf 16577667271) (lf 693635709696950292) (lf 16577667271) (lf 16577667271)) (lf 3506491)) (node (node (lf 5972877321) (lf 1144040757645852712) (lf 5972877321) (lf 5972877321)) (node (lf 1531963) (lf 8265123246295321624660) (lf 1531963) (lf 1531963)) (node (lf 17114587295) (lf 720658406972850198) (lf 17114587295) (lf 17114587295)) (lf 3187075)) (node (node (lf 10805829787) (lf 1144016568389681204) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 7305577260705321746440) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207784521898) (lf 7305793446681575456800) (lf 129207784521898) (lf 129207784521898)) (lf 1116994970222805003))) (node (node (node (lf 73735) (lf 9150422815860589019164) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 9150639002936354357302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 6051225687487578062860) (lf 7449862223) (lf 7449862223)) (lf 3326223)) (node (node (lf 3288604689) (lf 981884780365135912) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112755220) (lf 1117015860944044096) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53332287332425) (lf 7453205263087864905748) (lf 53332287332425) (lf 53332287332425)) (lf 3195211)) (node (node (lf 50029859676187) (lf 8486340038001930223660) (lf 50029859676187) (lf 50029859676187)) (node (lf 1417373) (lf 9371999948313946046548) (lf 1417373) (lf 1417373)) (node (lf 15772459235) (lf 7231952421693516349462) (lf 15772459235) (lf 15772459235)) (lf 9060122664)) (node (node (lf 53330676293661) (lf 1035937872303685684) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 5903651732698609958920) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023651) (lf 891802890870849572) (lf 2023651) (lf 2023651)) (lf 126453166161984))) (node (node (node (lf 900799099506311300) (lf 9371846795140289593372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8633977048683239768122) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 7010501415318493364236) (lf 15101173905) (lf 15101173905)) (lf 3522845)) (node (node (lf 14161207443) (lf 128649974513704) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 8412670170690432434248) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 7453232284685629177876) (lf 136903762026697) (lf 136903762026697)) (lf 3473755)) (node (node (lf 1286173) (lf 9371864818334892130348) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 9150639026026098540640) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789605) (lf 7453205266386399789082) (lf 15369789605) (lf 15369789605)) (lf 136347495235595)) (node (node (lf 11476983971) (lf 1035947767908483124) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 6789140484234552836104) (lf 13490512069) (lf 13490512069)) (node (lf 16712130743) (lf 972868784883105830) (lf 16712130743) (lf 16712130743)) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p23760 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c03c41678112059a114c0630451027e043809e84c3022c1304169811205a20b5c08902d50f9603283e487c701941f1409b810e026a212c08d08490f8603283e087d301941f443e780ca0f9a117c063045d08ae031822a845b018c116412780c2049a211c08d0845109e0468426813b021c04e42638116098a214c08d085101ee034807a8e231cdc38c466b8e6e19aa385c7370e211b7639f8ea28d931cfc36e46b78d921ada351c6c90d451a4636486908cff1b2433f466f8d9219ba380c70b0e011bde38586f68dd71c2c37546db8e161b6a33ec70b0cf91c7e396871e8e271cb438946398e8a18e238dc7450e351b16362872a8e131b1438446cb8d8a1b2a383c7070e511c163938704802b1d0400a46818e821a022eec7310bb918e639785dc802b18e400a4371868206d415083709d43018c7504e938bfa3a4a73dc0931cf539f60498e7c9ce3015c738428b81260a2a21bc095086d02b604780ac8153023c054423780d608da21cc095087110f604a843c847f01ac11f423b80d608ea11cc06b047108f6035823c84eb024c13a426d812609b2137c09304dd09c604982709c9b024c7264273812609ca1f8c06d07e104b6034812c8107019c04140a7811e029a052c08f014902ae04780aa80ff019c03f4e4b8122392a0bbc09102ed05d6048817482f702440bd4ec181d23b02723c06b1c8d3c2e0e0868780d21a1a784c56b00653c1e359869f8e5a1a7a782c069038204b263acc75030606046274c7598ea061466f4f038a823c06249851c8d871c1c3614c1f848e092c60f46e78d8a1b9a77fc08701b209fc01f809a96cf2d9c3178ace8d271a4c1314efd80ce013403f465b8c5a21d2059c65b01653aa602480671d513bee23280d08c7f18fc04f4ef98842242277bc6cd0c891b7e33886ce8caf02cc36f86569deb0e847764eb79d6e02ca750c29f1d413bce36786df8e821b7a21dc0950875195602f80b30caa1cfc3228079000a1a22778c61f0a5110fe04a843e9ddf06d404480f105c63ae232cc035013d191e05986590c8e01e232fc65f01653bb62d784288c77017c31d4ea38caa02ca344cea304551946328868891b70d9c46d42bd87220af275bceb704591b0639386c08ce7198c3394eab802a02cc75586388d2f1c1c34b46d78d8a1b5a746ce8d1db918fe31f80b29dd707e410c4ee98cae02ca773c3411d5b02cc75681669d6b07dc75a4e9d81e601a474e425f8682097a772c08b04bd223e30a833c8ca31c1c3284847911e27d40868846911f042c087888e9dc71acc347c72d0d1d2e0605c80c500f51d0e31a8b808cbb197405946f18e861bc2770c2c305b13b7e16183449dbb0b0c16b4edb8c662e4a76cc1651da93a9603481cd1d493b561618ed48d2702cc75586929daf18cc4ba473380ce03a420d80828d0b1ccc34246478e66191a739c067009639ca75cc06101663ae40934ed585ae3a241a246bb8e8a1aea769c0eb0aa207b2768caf10c562bca75ec6931d7a0ae2326c7410c993a7e74f82b89d9f1d043494eb79d6e1a12763c0631d8d3b360d581830d0702cc04e863f8caa1cfc325463d81b209fc15c46378dae02cc31f865e800f1a0c34486370c7a191436a80068da31964059463b8166195432c86370c7619143688007800e01e2765c7330da13b2634487070da93b1e0fa822a9d8b067c0f24ec387420fa2760c04d1cb93afe3268ebd8e821a9a03dc04b00f53aee04a846101a1198e39986629d73198c75bc7330cb11aae31e86aa800f001c1f14eb5855e01ac17682368ceb1c9c33a43ff87fe0f62759c2af060d3ac639f86828ce31d0433846cd8e7e1b32757c0b31d5b19c4755c7410cad05e604881789d53038403d468781e604b2332c6650e4e1a1a111c0930445399604a8e649d4f18f43444ea585de04b2751c689016618f432e4223855a09c210dc21b003a088a20ac415010105f6048817c9d4307d4114417d81f605f274fc0b30d4a1cfc32a4e9d839a04b2040c06701013a6e03582af03ee08e274cc01f1d2f00c410c4411809e10421c3c09102f90e161c380cb07093a56066838887970f2c2564e899d121aea749c4f50c2d3a4610082030bd53a3e0b2818a9d1b1cd4357c7430d5d3a2e0fe80328d731d1435c4e898e8a1ab2743c48d09410b96160822705c91bee33c86f38e6e1bca336c5f90c451906320866c8c87190c37d85089d0b142c1a287010e161afa741c7450df53a0633c86b18e6e1ac273fc02d005e15ba73ec2ad04d939ee155826e9cf3006c01783d6851707e4145826c9cef133426281049ceb019c739c41d010139c607b81169cb30eac72c4e6f812a119c1d5843e9cdb03cc08b4e6b822e00b410f4e69817a03340f3407d80ce039c03e46d38da61c9c3324e6787e216462c685910bd507f60fd81fd0bd5134e30384d300da119c1f84e6588d210fa731c5df0bca13520f7c0b7018a07aa0f4c1ef017207a2730c97506b629ca72fc97306b629c272ec067083601fa72dc5f90c2d396604a8467086d136626c85e109a5395e26a84d30c0e3952727c095074a393a72ac4631ca701b41ff83a307e139460e2854f08ca1502202c06708c610141f8441180ce03a4208807c9c9f112423084369c9b07fc136470f8e861c3a725c10302ed392616483650685391e0ff82ab047d3916113831704a9) (q (ReplayFast.packedGroup 6 0x50c654503da07a335c09e8ca2a07b04c40a48d408ccb08bc332812699c704c409b8ce2a0771dc40f187649acb30bc6b281311a3d40e630a876aa06f3f3c770476b8b521daa81ac0c5016e07b23b5ce930ed53716036806900ce35846148da7826e36d23b5c75f002e008c2d1821f0b3a019c3b58da70eea2ffc1208c1a9b4f01ac0338c0f1bf6093c6e9476b818a02dc0f6876a8eeb09241228dda8ed7009400b83db00da01ac3b887690ed61dd43bc8765077a078c6e28da70b1236fa3afd0350eca0c8c3af5035865a0c9c3cc503380da019c614903184923892817c0170046087a816c7710c6a1d92815c2990d11001e003822aa05309d47f9c35b04dd1ef60f880e1854e08aa024c04901c1105602784148f77025404985af1fe61ef43dd85650b81409e1d28436a04b18143115023853a036436845138a260e1a810ce91046d1b9621285c90e0e1b9280fc50702d53c860d980f1024d3c7e24a83b30bd514de0cc8120856b10ac29b40e181c201fa130c0650b1202342d781f504c23c841154261856a098478f8698856b0ad47edcfdb0b914076196832311ad1bfe38f86fea0371c6c35650198d6e1cf4307488ba032042c087888aa033210c08689f0a02f009400b848308fa0f6280ac6010c41404e24790118c1617aa807c04b01010f2e27f83ca85b70ef425286f50df21c4c35b85790bb20b6a806c5590ae5402e2e985d51fa5402624985171f1a136a803c43108a140162ab8573088a400e3758714a003083c15982889fff38d461883f71c793ff66078e0507ee381a7fdcdf91c1216bc7074ff98ab23fde2ba881390261c5a7fac0d5006a18fa700c5af1c013fce04a80930b8616f43de4ff18c02188a7f7c20f0af53fb61d08eaa9fd713e47de4fe984263b727f3ccd71982060c6234fe58aea3f8e38986b29fc30b0408582d89fbf0b0416c4fdd89e23df27edc7070cb93f666678183187d3f5e1078fc29f8b024c7e28fd7030606146694fd79f8a023c0498c43030231c27e6c55904ba16ca3d0c4f51ef91d5604a80911f991d2e3a5810d02161e823a5c74b021e1d527eac48d09c2043c7e9c4a11fa30b647e7c6b70df13f36248851c9f97147c3124fc98e2615ca7e3c20f1f293f1604780930122318c6bc818719793f0e2ac85749f83025404985bc993f348c0c28c9e9f7f14c42a947d58c621f52401c7e90c6a200a7dec5fd0c2d327664e81831b71361663e81831b093eee0c28c769f730aac0ff8238922f248448b83bb120d3ede35d8342840b081410385ea9f6b022c14b865c9f6707dc11c40a981520d7c0534ef388aa0e841f48ef308513ec622c83a10b120fa27d7c58907cd3eb60e4835702e93eae24a84cb075e17aa7d2c0691f493ea62ac85789e6b3cd419d4f9b8de61c7279ac5fd1f36070c79a4fa798a204fc61c4fa580da13627d1c299053a340a211c50708453e8602b811c9f37070c1c18f9b017607b20b3c1b301e2059a2e5c5af0b953e7e04982ad01a13e7602d80329f3739ac1c24f99852e07cc13c82609f1b119c7c64f97844e0c5c7014f958aae15d27c9c4930a31048607a81748237048400d811a9f231bec0c74f8f892212b27c6c3ab07e10f763588ee087ab0f5400f83dc815303940544f8b8582204e35b82d68fbb1f744094f8988623d327c3c6f10e1e15cc2eb849e9f0b12442584f83879e12c27c0c60b09b53dfe30583049efb123c2574f7b879e16127bcce891dc13dde2af85b89ed31bf437984a0901b0ab41c447fd8ac6158401947dd9ed21ff429886210bf2203431987dc9eeb04440c74f738d460a1a7b8c2c3068d3dae046808b1ed53dbe044808703be06327b6c465090e03427b5c5590b693da631a87dc9027204c31787dc8a1f123428746d580c61b547658ea70da2002c1154f67811e038c0684f65803608627b1c055014d0dce1a083729ec3015c10f4f2b81d63caa367c64d0d9d3bde1f18ef700f13d7e0e280eb1df51b4e03087270da6049a7aec18701353d6e2b285b89eb303ec78245378a6e3d5e24985169eab071c07d81749c97144c7254f538c06188a7a8c4b90a2d3d3e0e3812c9e9b124c2958516832703d40df819302e93af613c8ebc883310640414f098ada3c227a5c6050c410eb61d783ad0bd53b9e04582a11dcd1a4e04582a106821a4a7a4ceb707ad3d1e23183f09e8b106c0414f43891e12b27a0cf0705053cfe2a781ec9e7b00b408b4f3b8c0614c43124f398b460cf279bc1a103c93cd61ae81e49e67006c72e4f3181960792797c0cf09113cb6282816a9e57153c0f54f2983a20e0a793c4f3091e0f2a792c39d07c13c8e7638f218d163c7e36285c89e3b3adc1ed42fd85fa0bd42f54f1b8abe16fa78cc2c306853c5e0748e5c9e2b185419d4f138062087a788c46309113c3e2d1821a9e1b00c41ec4ef5834a0292778c6390d593bbe30186209ddb160c1ed4ecd867e0e0a761c0e5089e02a275ec29703e63af41304eb787520e9c2f54ea38c0639ae29886209ccf012c72e474588163bf23a0c60b06050c260d180a486030c042f183088c7f021c31f468980c61a2239fc0631d6d1cde06b8ecc8e6301b4733400780ca001a269c4d309a9097e045825e857b0a6c15e472f811a3bb2396c08d1de91cae22f8ef08e530a94777472788ae3b0a38cc0571cd51966043865880f3) (ReplayFast.packedGroup 6 0xfdc03483df0dca370409b8d688ef307d434446e5854e1fec10a868107f201ac03480230ef2356c6aa86e50492354465a864f18ba09fc3ad4779854e1fec10a868107f20f7c3bc81371b5d1de615387fb042a1a041fc83df20a21fec10a8681049233443bc480b84260b7c3dccfe30af51de61fc83f3004a005c1ec85990ef2162409b8dcc853f0a7c7634681842a1fec034806d0d0235b43dc82a7195e153c82746818f720a9c3fd8caf0a9e371410a83fb0f720a9c3fd8caf0d023ce480b46818a9e01b40348dbf026e359a1efc021002e068408b42158f720a9c3fd8caf19a230cc1f9806d00ce08541ef8cd5174e0fd45d243df80da01ac0338025002e008c1ec8cd5174e2e74372859917422eac8258b9a842b30cc2a7806b00d2019c10a8bcf02762fa210acc3307e6153c0368067004a005c0118bd707b215c41ef8bf301ae1b946018c1d03e200fc120827f0532085415c86810d4d0f7e1f98017004a0f642a780230dca16642d18bdd07be202c298862b10210f7e043806700ba0f7c2c48bf7184630240d680d70532090413f8e9e97af153c0348067186e2f5c09d8bf0986f019c036806907ea2f6409d8bf29867153c036806b00d2019c02e8c3517b6304c5fa81ad19aa2ea404380d719be30cc1ce8c21205a30dc14c845d19c71b4476583e899bf019c1f9806b1826009400b802307b21b942cc8c05184240b48244cd5816e005c054463f853207c413f863e8c9f02dc00b8ef48c7f18fc04f83df0c9e1a141154cd3848240aa668c47d0f7132d6010801706be045a657c0c5016e3cdc2a947fb8f72019c3fd854b111e30ba5dec06d111e30a23fdc7b90ff60fdc03680690a9615446b781371b911fee15387fb0f712016255903e8ff7008400b87fb095604723fdc0690a9615446b581371b851ee665787ed0ffe2ef43fd880509ba17bc30787350d5e0a9c01080170f46045c770835d0f712ef66578bbd00d6019c65a8c0f0b32306c3b88241205e2ffa65ac7ed06792016402903f054d32ce31987fe900b32bc3f687ff20be18ac4024637826e3372153c06700da0a9c5df8d2f00d232b431b854b027e34b25e2c44f015118de65782a700ce01b45df806b19fa2f1468742a7854e0fdc1f9863703dd2f161248770977b01dc3b847378b0640ba31bc2a707f201a431b8d3519661544671463780d2152c2a78cb1026e3382153c067178a18dc3f684f917860fd41538737177918de0338bc5195e019c31b83f5177a0a9c39b84ef0ffd1cde03383f300ba009400b852b1fba153c7278eed07ae2ec45e08bb30882113c831808d08aa2e5439b8bae8c6f019c5e1854b00ce18dc5e142a780ce01ac5da82a7178d18de1f980c9016e1224033806b176a01a45d6806d177e0174281848f206a12c45d88449089e06b45e08b95011a115406b8bb9178e3e8c31b8fb0995f150c82e4737807e1cda653c5e50bbe135a3c8c1371ab51b962c18f608cb31abc16f41ef819202dc244844100d6005c011879119f634ac686845d0cb21b94692844b18960d741ad808703de32d413f821919d91b960358cfb0b120a9c22e80c9016e122422080c700460e8437285ad0b5e3fcc682465980d633ec6958589054e117422080c70046196469283a10dca16b42d782751a0919660358cfb1a1a092406e8d2b054e110406380230896312c0438cd104da341413d8ec70ca219623c8c4410892113c657879119a6313c699808708ba329a669ccaf011a1154653ccd1206a329a668c0c5016e0174010827706be05d40f58cb519aa31146898cbf006a0a9c39b4cb580d2017406e824905323a7c15c86a70c9a1964652cc3d035a30e23c8c0c5016e01ac034805d004233dc6528cff188203747d18455006a1e4413b835f0c7e05d40f581b3035a35da3c8c06b1a0633fc063802304da16f467a827b0b5e1e42657c0c5016e01ac034805d06ba0d6c0f58ca719a233dc6528cff1882036c0d68fa3011a115401a863f0e6e09ec65d835319e9329e0348ca7196a04dc6724ca780d2329c66f8137195d329e2c482a708ba031c034802307421b942d685af04de329c09b8cd2a0d7357c834c1371b653bb601280171dd940ce036806b2066381a833c021002e066c08f4d4780da01a46a3813119b93e0e2478f82a0cb10c42dc5063818a00840bb906186ba0e1a82fc603209941763f6905b8c6218d43f24b9984223b725cbcb97173206145ef4b97830e06045cb5059818a02dc0f69040a0af0a9c6184763865a1d8a002c013000a3bda82ac5570ae54106034806720811b3e367809ca09f04dc6e347d78f3208443eb503b842240e64098f94a05b01b40338c370b1230d23f6c5a3018a02dc0f685fd2072019c00b8023043e413c3f69055205a2fd481d8241184140b6122902ca0ab01a40338d51180a04dc6d047eda0a616a43f650538bfa4132827c01700424144827904d02394146035806900ce304c6aa81371b51413e035806900ce413c5e7814b1949413e0358067027e04d45da504d80da01a424784d68fdb1fb427284e10fdd1fb63fb84eb0fd92f76036806900ce2f645e68bdd17a2412e2c4904984821de2822cbcb02822fb2820d03d208241145dd904782722eb2822c06900ce0514821c12f17a54106034903d00ce2f2c5d8813317d940fe0108017023940f681e814f026e))) (q (ReplayFast.packedGroup 6 0x3b9650e8ec78c66273a762c02f003e047274fc01f043d11ee23d80d0819300940644e898bb60b5a064c0c9087d39ee27c8e4d8bfa1342725c6f70e2938de30085969b93071c07d81769b8b1cd4378c6af0de20b646e1c5db0941370678f843e9b7f18545f64d93876200bc2fe84db1e3e0b2c0964d778c5621d26b9c49702523e026b8c0cb03d935be6b7862f0c6a2de26b7cae90c5a2b626b6c62f0c662a7a6b5ca730c5a29a26b4cf711d123b726b3cd67169f18bc31a8b4e9acf2b0c6adc62d159933f631789c483f307e42c24a0f99fa283c31789c89a5f34bc3a1c62f0e85351e06380329a5f34bc56e4a0b939e18d45054d33861e3f7a697c62d15e534ae18a8fde87bb0c341ee4d258d620b62689c1bf01a1343e5a68633158534363198adc902320442524d058c6a18c45654d038c562b2a67fc62b15d133f631a862d13a533ee0ff82ab04e933de2fc862499eb18ac4e94261852e0982676c1b51dcd1a4e0da869299bf021c81146d38776401231bc1bb0da50dce1508372807f00fc31b477584961dd266ec1b7203d3356198901c978f11747d7403d807a3d7212fc2a104bd0af606f82bc8e5f1164397472d88aa1cb2395c1bd0e551c9e0328726840308045e3444d807a1132054c0e50151334e07d8f4e99a307147954cb38b121f72289c1cb0a250a2e156828a995f13d48294cad8396392a64fc2ab1c9931ae1d284b0986f16240024c338112022c7b84c1d84260a1a0b7c16f0f792fde0fb82368e473dac1098f730e451a765fb869c981308442ba475d84221d725fbc70b0ae92fce27984ac97e30d8c8124bdd841e095c7ca8bd98e1e1a325ebc02d0036087a5e7c02d06b23a441ae849302ed0c260718308978f0ba411d4bc583ee08ea5dfc5e9060d001e07280aa800b00140034bbd8c06124c29c84d0976b015c08f4905877e3ea2421cc9f1b291dbe3b78fbb1b0105360a68bac90670cc419589c0904f0efc1de89048a27040c289481b80ee250a3dec4910a3104860e581208eb715a4019473783fe39ea384c0e708311b960e080e31d8919461c48f4b070512a62b5842f0b710a9e15384a9105a084441944a9841a083c42142a79036209c109881c842b03cc175812c81c32f0c09e8cb080bb16240704037819202dc035806907e6017410a87090dca0a9c1fc803707ee35546b484a918ba356c06a82490eb612242208d730b121cdc6a886370ca21ef23adc0690dca1c2410a805d054e0fe43ad8d710a9e2eae0a18d488eb7147c2a982a707f201a41fb8d6900d635546ad82490952317406280b70e6e354413f81e506be1d6a153c06900ce041c5ed82a71f4a01a40338bdb0a9e2e9e0a38bca974b14c480a4b9d891a127a402c1f119a51c2638486e5911e1b92145c34b05151fde10c85848fa33b9434b8fb48edf061c0c08c6a8e130174098805d026a1c22153cf7d0fda0a9c26f84e30ffd1c26033805d025e2fd481a854f1f491b9602e80670dca1c24098813518591c26372821500d2019c5e983f91ac51b9602e81070dca4102254c0b7002e2f1210ac4a9042a017403680690dca052c0988d6c8953017425481071a8e0852327ccb30fa113a600b8023043112a610a814300b911360c380d701390a9e3fb84e90ff1085602e806700da01a45ec8215026a30d210ac0671779017610a82a7089a1c2402e83f30a3e185425485038a0607be24784b080bb032438480b707e612240f7844d042a01b4035806900ce01745dd8c29181e2f4c613845b03760e7482b8fff183616241f486d70ede2e8c2258c2b0c9e09841478c188e130a9c44787088edf021c14c80d90cbd1c2638481ef054e019c2a88bec8e131c240f7844d042a01b403381b10ede2eec6148c2708b60e745ce8ba5100a2e8a5d2c06700ba021c06b90570cbd2e76033806d1852116c36b83e90b1230c2402ccb50c9d1dbe44782a68e1307bc153806b00ce223c60741ef83de0a9c03680690e1215443b7888f026e35823b7c06d111e36d2384c1ef054e085428f83f30e121dbc0369035095233723b7c1ef00da40d46da470987e607bc153821503a6371403680690e1204dc65647098a3e12a2340c60709b518de13f809e83df07bc23e863683df0fdc22682a7042a147c1f98681095207ba340c0691abe40d483444a980da01a430a85030952136c30583388c7f1c243334637854e223c1fb844d054e0fcc06480b700d2357c24481370aa236ca226c2150a3e01b403482a707e6009400b844d07ae129c26d860b1e2a18fa226c2a7100a11f410a863707e60edc0f7806708b601a45d6844d0892113c0dd8bc1172a019c0358bb500ba2f1c5dc8fb11d96408a226c087011a2e542268bc08a47197c3848522845307c41144637854e1a04402806d00ce15440348bbf0c6e32b2340c2a7100a01b40348cad00ce2efc81a86368c7f0fcc10a806d004a005c34083d7089218fc68c906700da40cc71b851f1b26146c283876e90231be435b82de8c7f019c153863f100a2eea31fc63f0d0240fa31fc3f3004a005c34083d7089e110410a806b00d201746548cf9188e06ec01a80d51dda33a4122863f1a151fee2838cc08d030a9c255868119ae1b962a890348d0301a46548067026e2eea1efc3df18520fec71843df87f20fd461342a7842a147c7d24215854e1fec10a868107f2) (q (ReplayFast.packedGroup 6 0x3f0a4d1c2c105ad204e7f182de815b02b423e8fbb015a204c1ae847d0cb7261c32d886a930f18bc31a88a4929b15642ce8575113e1c3438d906c902702b4409847d1a5d22066e182dc90270d6c05684471026219441a8881042611f408888a705ba0b0451f862d146920d63178635106a084c23e86350c5e04447a78a550d661c4c7d483bd1e3d21962ac811110ca2204109861b0bfe3f9445649058b3e2a9a456c2df05ba0c342ed861709ba12847258574914f15647f24881867e3984316847d12d521963178635106a11f4109893706420b7c35987131f523f1c1de8b7d0b3e2c62428c321128520d623e899a902711f46b7461b88fa3d3a2eec6f90cde05620abc6f90cde055a245c5e906b1111e23e8a0e8767084c2ad85dc815b0d6c0569071088e401480a848b0766261c5ab8a4916a22b2410985570bbb3f9437443b3a00a0ecc56289671462084c160861b0d660b5c18888f48767401431983b30bba084c30d86b30dd22c1452546e985820c3c16b461b8ab241d22eecb0513110ece1d98b5289170d6c0569071088e271431983b313ed111e1ad80ad06ba401480a8447091617744408835115a21444538871077e084c2ab82c1061e204c2bc45dda00a0d742ee861b021e279a30dc35d160a22a22eec63310da20bc4328a1f1099122e1ae883b0c662c144244447815a40541ad841f0c3624142458abb12e22b9457583bf042602642ab8447200615e2245c41f129a044452b848b077e1ba458289a28917401480a8a45166a2ce41608d330bee155c67b86b70bba122c4f54a57960a2e224a6c94d0c662aec4b883bf0dd30264374494d8c662b92482c35b015a186c0889005083e253448289e79fe6279c1df8a570dea129426e8bbc94af1c4c80649e792fe3a8c5964905883e02b480a900506b6186c4a689e7156e02641d9811120e62e1452b855b0bee0b044828fde956f25fc4ce49e7966625fe2fc8620929b044480a8633129a15644bf83bf0dd202644aa8d2b1fc640324bfca2f12ca34ac1098fe4929b044451b896d156e2b8c16085f11a5602642ad89058d5a1ad431c867d20f1186e80a841f0c36279c4a68a11142e0efc04c8557203d186e20f890512fe2ca41df8b310132186a598cb05129d2ca64f48b0588c233dc21c83b113d70d3428c497f94260ece23085f919ee10e41d883b3069217aa482c6331386272c4a28099077e186e2239003201902b61ae861b015a0886449862f10cd02b630d86ed0c3608845af80ad13e9088630d82210ddb168c68142218c3620dc37680ad8c5e0d741ad896708c22acc56284390132084c018801f076202b41108519190e0d3430e8c7e8ddb186c20f835b0dda20dc5948b6113162d5404c82130b522c141dd90351f5120de67e89f88ddb1834681461b86ba25fc30d88b30c5e21c230dc35b20e20d6c1ae897f13d62cc441b841f16761bb4317886d0ab2084c1df8461120a10e43868031003e0e9438d82211be2186c2d846ed9fe622d443a84610c6a10e437688a4967722143178864906f20dc317882e96630d746bb4a1f84260b0418a8813120927ae42589a58c5e20ea4bfc9eb12fe168c768497f86b627ac4e7811102fe107c4bf89a501322cc43178a1f15c92cc65c58a1f877e1ba24d2c9a50c5e25c24bfc35b12fe2cc46758b3a939f287c31789ce93d70d6c83889eb1a5218bc690841f022205fc679809920921ba41dc8d6f09062aa2679c62f156e33ae109901d06b6118421c8031003e0ec408f82210a3233cc1a6861d19d534a6690841f06b627ac83b8d290132412437483b9163a120c6b74d299fe62cf455f84610c6a10e43768b2e917f084445f4d2186b627ac20f907712fe04440bf8e7b0c5e25b41df901d08c210e400f83b1074a047c28c8d29069a18746904e7b86b63fcc4d389750c6a266c23084390ddb0ec473d46e98222111c37486ed0de619fc25190799eea122c0ad851892ff25fc3178964a0ef18cc3158ed7157e0264574904984260efc82450758e2615d276bc62b1dad41ce52b830f15cd27ae1ad89eb20e31fdc837c46108711fde018801f0fed41b62ad85c30b6127ae1ad841f20d215644f583bf20da026480f506d92a218bc4a249eb93d618bc4e15069939618bc50a501f888e407c37448a18c5a2282833c8ab0c5a2272831c6b705b91fde1d983a50fed417e2c285a507ad1d4e01b8752a06740cc82ec6310c6621aa816d02d1aef18cc6bb50578e2a1c5c35b86f7209e0b72829c2111205413e2ed84a2a0971bdc2525049920a40d6801844694ab18bc6998a549a1b0c444804b7f96fe18c46865033914618d44394b2d957a18d4596502d916a18bc4395023957a18bc59e501f8e1615ca80ec49b02e6146280bc2111f2940161bc86050c493fce1d5846708713eee2d18f4e8f4f18cc3d34fb58c6a18b43f54faf8c0617aa7d2c6070b2d31ae04a8033022e31aa7d1c1db10d93dce00f83a5096203d408b41938326154a7b5cd0f1db718bc3158ad49a1f2b5c3198b729a07343c3178d029a1f2b343198b609a0b34146874ed19da218bc76d4f4f9e9e3d8631886331ebb18ac5704f4f9e9e18bc31a8b829e9f2bd43168ade9e57168c6b74f1f8b522c625bfcaf10c6a2dfa77acef51e2b18cc67a4ef5944218bc4e84ee79dce3bb6318863313913b9e506863513a1) (ReplayFast.packedGroup 6 0x2e2a21ec43d0ac20e942c24fd385863f4a82fc01d0062417a5d5cbab19c22f0c09b8cb0a1a3247c1138b48a19f157c2dd50cd8fee10da856d0ad16792eae8658bab17b5432e097813117e943261d88436a18f0cac19988caa18b11ac1f84b939726269a861ca9f06ca2982722c2b31c8942ce01b87750ed1429630490b70bd533de8528cf6a14f274c76e8a7291c3238447783651205236e85988db11b91dd68538bff0eea374a860c20d1db942fe05d80b907112e4e5c9825d153d42de16690b6a13301ac06390989d87015476150bd85d617aa85dc4c3097217aa85cc8510c56412a858c62f12e5429e85890a6a16f0b3c01950b588ca1222859c36906de238a84ec0370ed1392e27384ed15f933de538836f14792d3667b8e4b1699321e643909ca163093c1208c0ea15f182c24b82cf0bd542b659383b916c142ae5588abf07722b32428d0ad2156214451050ad95ea0cac4e950ab864a2e2a854cc251a2a050c6d850a79bf61dd460d504ba09633541938900a14b0da41b38a2aa1472b542908ade91932e244648319119503e607b80f90bd542860e18388a13f0b0c1608a24990f321c56f832911f1427650688d3065e272284dc935044e2dea84cc069018a0e24180509789361462833d0671a1b0cac686509589ca2c3a849c4e5164d42463dc82d6a11f420c4ba4789806e1e22846c62f1441422e05d80b9071542264d082131431421e1098211118937a66ea8deb0b5e37a2842cbff1a9e04dc6cf47f3806e1fca841c2c11f75420639a860e95f30efc57c48bb842222ea16dc10f05b541fe3178abca0fb25cc31789a6a0f72c9c83cc62f155d41de19a8feaa0eb3f44144501f9f8e3f448004af9877a2be23e2c3bb1fdd1d6e1bd862288ff00dc3e2446f88fe11bc06846ffa03e0b5a2d8c5b10dfe14322b3c6070bd6159c3ad50738bb6142a428c85115e9204e1868812a0e32b54190892ca0cf2d4c825ccd513a11b26364864aa09318d44b947d1852e1f427e9c48d1fa540d67e784a2948b084c5224fd3821e13947e9501f9fc63ea27fbc5f90c2e0c347fb46438c861c3280ec07704b12ade0878ab68e2308443884ef180ee3bc47f74a45948a2542801c21305660a0a7f9c4f502de3df41db810710252e261918b889fa31a8c38b4fbb84263fe25eec22717b934ae1de8d2a9f0f1abc334447b803a00b408e446d88da11ea7b9c2c106263f52695cd2b1a413c7e21084449e17084c4d14ef18e2a1b6c1fe4e7b956a18bc5974e618c662ad2726c0510239392e2758b029be303342444dc3892a3eba21dc4690875364e24a85ea9a571bf43798b9c96670b041068b329a53147c4bf4d21891a142a686c31f11920cbc4d44cf789c2139458b4cf39e16395a419c83319d7278c1918aae990f0c94190893498ff00dc3ce4b5386560c8c5a94c6b88762ef6234897e9717274c19788d885a70b4416980328413158c1044b8986260c9c46e4b539a1a28f25a8c3350c2d229e1d284388797083416b416f891e13d425640c9891e229a056c35b0fed0096056802501920d742308b53087d009605684910a3200940b78f7320dd0096012859d015a009424883cb1f1a229a45fc213117d229e27a8e4c804b00944538b5096bf24045abc63512692d4e1d8801f005e00c46354b519dde3d3a59dcb650c6a2b52582c02f003e045a2b4c6090ad217aa55dc07702b11c4610988bc8e170844358870b05ba1c442bc49eb8c6a228a4f3c6070bd5204e4098fa8804b0094110861a804b02b4248816f203a118421c8031004a007c6354711876e041c25846e99fca0b7a2c5c71d0e22162a223c49100b6015c25840ad888e1ba40568ac9114e27aa12acbd904a91ba63748447015a229c230843f1cde359c67b837d1b2526265a389831f8e247a490c2cb0bfe17aa0fcc1f904dd20d610689208dd3111c0568abb16761ba45658835088e401480a835b16091ba6056883515762cec802844706b6279c3198b531312084c3748fc2969718cc31a8b4c9677111c6814b3985960d6255dc44715752cd631989f6929b084c10888b6888f3bbc22348a18c6218cc56c4447815a229c4a68447166a0d744504b3586ba22ca52ac10f094107e62b181f8929b02b44538a55088e02b420f835d06b6168c4a64b3386220b5a4a6d0670ab216a415385750e2a1bdc599862d12992cce452889b10fe1234598c4df077a127a41ac35b10692956223835d2059266e3178ae6915b0efc7c34447888e02b469788a788c211f421d48658b522c1a223c35b015a111c41ac7f708c210fa223cb3106b6111c08888350c5e18b423e8d6f1e9e25ac2ac8213114e0b7445682c10bfe28d241acb3106b6111c23e84791ade266c4328213106a29541de8ab0933725d431a899a888f111c598c0ad1653118421d4b058c66259c5628ac71462084c160831520712aee4fb863313891ba67f186e8956f139416d4a579fa2129252ac11120ae3ea2524c10f20961c52522c211118d287e1df857293d718d45a549e78c66292a056c221015920de35987131f291bb62fb82c11de234ca31cc2c10bee18e2110c6270c4217844f540ad815a1bb41ae82208ddb02b437680ad06b6107c681883713ce2b344b38ac5143e2b224f3c62f13cd287e1098fc30e1a167438d906d158d279e5af898b16aa084c08583231026)))) (q (q (ReplayFast.packedGroup 6 0x2e5e47c81d91049150631a862d1205030e2a080c301a12e4e0a58b9693cb232c4a688fa828b279431789c0826740f45c98145176204cc5e54b199e062ac431a8b189e0718bc3168aa69aff007401883da93cf123c4f34c65891a043425047d58c661f523b7c76f18c91f8e3198fc10fc531d604a808f012231d47818d7f030e31a2781c095011e024463a8cc897e70f345f940c3818602fc04a80911e0535d66d881371ab932e67ec8cb898df31bc6ba8185199d3fb60ec810b199d3aae22a8fec974343047838282973f05740b08eaa97372e7c8998b9b04f22e82899c27b04fa2ff260ac095012616fa605cc0b0b5e3052898c48f09e2135a5fdc4ab07b51c9e35d8ede8dbf1c9c36f8cdc973f2e7c5fd827f182d44be018802f05a905d601784990a3a05d428b4c099076302440f4f1b8126025478d512d8a723bba895c0e71df944a64698a07041e252a789c05b1e260f6a45fc8bf132a083449851278bb20b5a892c20f128d448e009822aa2432bf40888878a23f113c7b1511d8a7a188288dc891021e212288cc63516f54086529863514791826304830a8b6310842d8459784220c441608ff885e7165c81082f30bd54086157902087630ec4288843e8243147409085169e1b007478651178c0614fc31242c5858a0b6288ac1b303562f2a889c60709724082349c34108b216bc34981e114dd44462478f7d095a01647364643891a15641df85730842190a887cfdd09e2443602c84aca21715942dd4c21a21630840c28d7a97e7123c5f9510b830e30826b1caef14da0dbc51c4c3788ba30da639c0eb0aa531966288ccb03063382610cc73030231925edc93911ae084c4624a13841a083c5094bd197a22f6c09d813918592f6e5e88bd302a62f6a5e8c151029e04dc6b1479197a205443c84bd198422f425e7d10b02a22f3a610c13b1841442e602813b1799442607c8116a20f14140bb4e7d840a39f2880d10117c604dc69c51058b1e17aa881c3d9005e045a880c15102762f2287fc461114d411e164834482eb072c0ba4145828a074c81e90471725318e045808918c543f6018802f05aa3ada365c12f0272311a329c6cb0ca510660748418913f227c0f1886ea1f707fc1558236970303cc5c0812ca1f302ec72e50f7a1c208f407f80cb025943d636a83e321e700340098688914b229457081db10e922960f181d9114943c622f85cea1df10c428e45198a5a1462876c10d094917762ee84a4a1d7180c310853921d311a421b50e78bd2178c26a4f5788c216e2756c49709ad000e29c8f568003022400080031d5943960df8174a1c706640bb464780be191a870ce910475437e2c98e52a1bb024c15580d0a0b711541d083e0840f09c413682070b713f2e0dd81269aa30394230844b014e007c21b4bcf826e35423ffc3631f951fbe06e807889ff008400b84ff02391e8e740818a8ee301ac03485e70bbe0c1a327cc0f0b1230a206bc77101ae1ffc32780370b521fba06bc60d01ad193e19387a286e706d41b940d7a0b6193a01fc0d9007d00f606b803c85a30b445e74ec98b123ec4764822ca033406477050d583b21bea863c10b1dc1430e025807ea1731c3c2bd50b182223b82856ce8f1d023b8237dc48d021a128437d8e8e947718cc51d50ab81c2347461681311ac5015602a8059034d429e047809508a141c604880950a39417e09484d72097431426a504382520c1a6a3c0c11a8d1fce31987f2a0371234251414986be05226b8c0bb1ae13d0602c811c9dd7430c57a4e979c0609146124e1b8ac6417a6c9c60b1b2533568258cd5218d269e18f88dc829342e40a44447a0e2280a0fdc9c7065223da0a4c5991e9e11f474b8f4f06ba07ec0a48e1b134d05267a781fb09ba376474b835d0292111a74bc1fb0c5618cc2778ab09c3713746ec8148850709741414dd98a5632540cb8552992b14ac7c941fb8b3207ea5c9d03d17da410c5dd41fb86ba07ec6ec8c95134f2bd44d3894314422a7c5c982b3041a3d048604dd983f60d743158447a1623b4477a862f15da29c4480855b0b860974860901b0b6507ee7a7847d1bb207ec0a4833d088e0f4c70d8081134e250c5938a21103608342c18bfe888f157c2c284471dd616ea70dc1fb06ba32526eccf4f08fa07ec1ae8dd9215618cc8564dd99bb23a5c64a8af5134e250c159833d1c45376664a8af5134e250c51082b3041a0cf46ed4c958c662bbc85385ef203107ee7a7847d1bb205241ae862b192a111c10c855f03f6082c77a862f14e2386c1b79011147932563f987550abe16141e483d321623bd43178a71192a386c1b790dd1479386e76e86ad0d763c6412d85ba9bb3157c7a78e1b0b0a11f41058dd90c5618bc5658aaf07722af26eccef51bb2340a70dc3b71dea340c315862f12e632546ecc10f102132564e8820d1201323670c8dd504fe3232648c09521a932166428e1b192a09f46f04c85990a09e413f8c90990b321413d8dd892a70da41b38952a1bb42dc80849b386ca26ca853c9d3120625d410690a6a12f05b484b501189264042781cf030a3510e63fb8438a1b7013c0404df1817237c2866c2b304b13a5e02d8e9707ad05267bb8149219943663158b8a829311847bb40e181c205240998bda9e5f02ec79750d783920e1a7b2c02d1ec943561d28032a1a7118421b4b8b8656) (q (ReplayFast.packedGroup 6 0x3ac61e81ab0166197422987790cea1c1c6298c4319ba41142e744278852186462a8459004e00841b981dd01a2034c17c8c4100c603ec61d808901fa199473b8c53036e109a214cc5508b2009c010837303ba034406980b118920be4620806301f630ec04480fd0cca03b42148c4d025239dc1c68c53067e06dc7578cdc8853315417c8c410b1209d4013802106e6077406880d30162312417c8c4101f630ec33280ed08aa10a46298453035611ae0758c3c88a7022439f90f505c23532214c063011206dc39f80b305c219d41c6833f19b9109e28380b30e0a14a21b8c151187909d617c914283bb0be46208c2104c60774621845305f2310407d8c3b0cca118c2328c4d18aa314c2c481b70ef1098e13186c11729098e2e58c3d01be31120eec0fb187607740db826283bb114c0588c4905f2310403180fb18760224332865d0e0e31540ee8467189a162413a82ff8b5a172213ac02d069609d20eec0fb18760224332845305f2310403180b30cea03b40168c4f03ba09d419f8cdd04c7119462941dd989e315422980890cca018c32f86e70cba1c1c2d68f7703ba141c629846b189a16242e441dd88a600bc00d8429084e0e841cf8441189a0ffc6254169899a3132058c0fb187606d417c8c410cca03b40108027005a0dcc62a826301a60344231846508c231346298c4f0b12187c28380b10e4a1b8c878872d0b5a40a462140b188ca314c2308c4f0a0e02c433a870502d2149c0bf854303ba39a461e426398aa03ec61d81b505f2310403180890cca098c1b880b30da21c1476582ff189a162454e8bc707d2312c1f980130d12436c03b8b9485ff03ec61d802f0042009c1b984cd18a61cac2828507189e3d1c2368e5884c7181c2c38c5501f630ec0da836305f23104031808901fe03f433280ed005e006c01685eb0aca15748148c4306b207d41a082ff04be098c13b85af189e0dc405987790cea05ac10e8505187e39941078c530c52187c54c437181fa03ec22f845d18a639dc62642ff8112199407686951d9e19d4774816b08ba11642828c4d1cde313a17cc0fb1876022407f80fd0cca452417082ff05f20bc42f58c49188e06d42ca8c4d00ca45142b28c55228e33ec22e8c43068223ac32e86c306e20e3c62248eb99f6310c00d8021004e0dcc06980d11cba11845ca8c4f1efe16bc4754595a29203f407f82ff0bd600b42ca8238a08b0cfc822514b8c0e4412332c66518a9451601682388ccb451414a802d046e0aa4624914505f20bb461c8c47027a19945ca5149805a08da8a3c2cf01f60be41ad873706b14516620829918891fbe12487ee87eb0fd48a1cc4118433c1462243f5873a11741fa858707c63b2c03284dd188a03741278c3f1f4e3ad41788c4921f630847ce8c42a2830814814441b9ca6312a1b9c373172a106c05c808286e70dcc62a4f2d84ea10fc19f8f2ca247037c06e9113987a172c5ca4729826e30e21b9c37318a23e9c0a881c118790dce394837318791ca60658137029e30e4623872918820bc4889823c8e53450409b8c390982313406d81a900be073462482a9038e30ec04486d10d0a3b2c3948bc707d201dc89147298b1213046264373a28207040df81c3187230ec624837318821b04394514188be44fc62981cf1f4d44fe22e845f189a12ec6294373826e30f403083730d83037462243738386312415481c518a6187c22f81bf187602240d480cb0166197c36086c50b9a161c11e8fb905c20dcc621513d801a310c1f485871f7144ee1708236876316ec1d84b4d8b06087a332c5cb027230f2117c3ad07e1002e5a68c3c801306e403082e300121b4475c8685001e08ba004c00900161992815c08b03ea20148158c3f04923bf45ca5139852609e412788b8a26f30e417c8c48a1ff04dc845c12d18713d660dd81b7036230e461d8f59187941ae61c813d188d41262668c52a08b16b413a4b4d82763142202cb4d08093f9e1fc854b18a106be0d7829b0db93e7604582a10da13dfe1298c449d6f3adc7ce46a7871e06e462382f118711a6625e8c508b97039c7a2407d803601f215dc5af052e022c7cc82790d323b3c36286a71dd2172c1b682ba9e6b11a41d8477981161de2782c241049230fc7608b949dd7162422e8ecb0d0a0f8c009805c9c97112487f4db98892312a6b1c1bd036a314c28a8c3a9a9b073409684bd003631441fc8f17172930860d48c21187a3c1407d8c3b036e06d46298c491e6a02ec84583830a620d740f44c218356334c61d4b4d803e3c5a54ec589073a11741f446739ef23b7a0b3cf210ce6059a52ecb4d09de392a52ccacd14e62b5c37d8874933341244cc4a2998423f9a513cd63153a0d9452e496194b22ba41b28a9886df258451b836f14d525861b48367144d256e6b1836906ce28a24acc4bf096e17aa4a9c95312aa256c1b7897492a7254c4ac836512c135066a08bf51b7204f46a44d41a08a04fc0aa8d40994733dc7754c5b827e052c0a88ca298af315c13e827918b5315e62b827b1a99251e565887302222742267c4cf0bd520c685b8f7e905b251c418810f1059251e085810d128d3516835814f027a351289ac01f07e144ce22f86dca07b016408f4fd983823b4a446c33d1efd172e15185ca908b223408788449ed3043c086884a9e0712347b48508972f2e5c0f181db103d) (ReplayFast.packedGroup 6 0xabc6248295188a448c3998b950b0e163c11983e3189e109c625803b073a0fdc02e8ef6884f442c72543e398aa310c0458733172a107c2d783a10b82017448883f7189608fc61f829304c709e4461405d8b0e11748918733172a017c0058373049e094c61f8c47047e312c1fb83f507c63144765805d0da206e461c423f80b62d320b5c06b188a448c3998b9500be0dcc75d8c4f011a08fc626816b08aa0e841278253187e311c62a8fb31d6a2fdc178829d0b0e312461c81b919c508fe035837308c60344015859308063d1a0b5c06b06e6107c0b58c5308ca43740688c4318aa16bc2de877a82d71ccc5ca816b07f231443998b9500160dcc769823e82d711540468c4522461ccc5ca8c55053a098c31d86470b0e00e40b54409852e1022171c2e32115106e03680d100560fc2205ce910471102613c82b8867f013404042f9836230f2131cf59037606f489b423f987a43fc11bc14f188e0bc4394416b9f6630fa080c03901a601e41278c4481db314414e912307f203b46208f05186d03b65e282f11f4d02c62018f8d1e8e0ebc2dc40af87f20fec6268e551895018e2af858480bb04b425c84c32179002e0058c4d067e3154622800b189a02c4620858902d6314c031823f00ba30e43328021004e3c1405781ad1ebe30f2031c0b11882002c626805d18721994031826318aa16240048c49055a31146218f05053e1a2c36b8fb1153a313c7278c4a80c731541318063187605ac6298515189e14140588c410016313402e8c390cca16240048ef3189216bc1568c42816302c40318c3b020604048a540b1846e3114891805d18720abc62481b90556310c045866501da00b4058423780c630ec081802f00360084013802d046e08e42c790a4847f0084013837301a63bea0b5c02d05f2310420482af22760be46208409055e017461c81bb001631340318c3b0206040433280ed005a3f2c33386d702d63ae4045808d001a310c62783e906ae161c67d823f0b6e0bec2f5416b805a05ac2c38238881331240058c4d01da017461c84091f96199c36b866305f231040dd80610cca098c75c8f9d2279102617c8c4105c20174005851f00c630ec081802d0d0208ea17ccc4500ba30e400d82f9172a172c61e813b1cea31421c6c5891e0a02ba17cd12300ba30e40dd800b189a19941248275815e07d62c48c54815f1b5487983e880c731540578c4100ba30e40d9808900163134332858908ba09d4622912300c60be45ca82e303ea312213ac00b189a02bc620858900ba30e40768021004e0dcc13a838d01a605ac06882e308ca11846248c53189e3b3436f438d80ba30e40578c4105f20b8c624800b189a11740d986650112018432e870704ea16241b9838b0c32173217cc00b05f2313213ac00b189a11740578c410b12017461c81b30112199407682e11d7205ae0058c4d00ba30e40768021004e0dcc06980d108ca11846298637189d02be131816b071a00b40578274871b002c626833f88ba31520b5c02d02d60abc11b82ed188e017461c813d0d96444a0b5c2630b0e31242c7816b0016313462a82f988ba09d602e8c39011206cc07686651d7105ae0058c4d18aa117402e8c3903660224030866501da00bc01682e1188a448c11b90fb1dd2197c0678c430ce21b5c1a0816b0a0a16ec21f8c4f07420fa20fac2ad188a310c89182490ef107767d3913f18a902ce6248f9f1885002e00d800b016602045ca40b380ba30e41b980b301ff04dc7698c3c816701747d3400b80ba30e40058b95080e3e9a005c5cb0812002a058ceb9015f0b8411d405d98aa311407d8c3b0162017462082af18920aac6218341015e2e5401680fd01fe07741ac80b3188e0e3c47140b381fa03fc01680b283bb094c62380b385e2452c11d40af816202ec799405d9e0a448c05780b1019e03ec61d8089005e02cc629845f00ba2e540318c4d03ba161c20583f083bb018c6269123017620143a28c3e80c7448c2c488051d8230fa02ec0af00c603ec61d80890cca1b44765865d1d4e07746268589085201720eec0af01f630ec04486650162033c07f80fd005e05a41f9873082d3195432385870076106a059c0b308ba05a2059c063224602bc05880fb18760224332865d0d563a9c0598c4903ba2e542e582bd18790776057806301f630ec04486650da213346268eeb07f21a62059c2ad188607d402e8168815f02c407d8c3b0cca0dcc05781b7035606d46298c3d1892172c1578c55172a31146208249099a313461b83f91da63142058c02700420dcc0ee80d108d6114c6268c550162117c82440b181f630ec0d5833f084e313c62a8275004e00841b981dd01a2034c17c8c4100c6022433280ed005e00b4059865d0cea1c1c05887790b9e310c2d68f2c867f114c62681dd005e0cfa058c0fb187606ac0ee8453189a00bc30c80b1067f161c20183f081630be4620806301f630ec0448665004e00841b981dd01a2034c059867508a631342138c4f04ea02c462480ff01fa03b4017873f0ef20b84621838d067e05ac282843f0b6e133a229cc5504ea009c010837303ba034406982f9188203ec61d80890cca162422e80eb187a06ac36a86890853004c1f4442798aa09d4013802106e6077406880d30162312417c8c4100c603ec61d80890cca03b40168459085218642138c4d0b12))) (q (ReplayFast.packedGroup 6 0x149e247910e82fb071c0be42d181ca447a0ffc1ff05a1098622e82608a2704d486542cd859a15a202bc0571d15140e08b811b00b23e3a268c5151cc9133e2f08bbe89930abc11e43ff87460ffa254c4f5042a3a4a244ca0b0912273c763897f14390fd61fa84ac893f168c1ea44899dca3fac2d485fd09f2168c24489f508fa0852244c5a913c2167450b85a3142214ac500848d077a155c23684e5093d11b67e486f488d7044425244618222062a229c5751fc60f9221fcb7302ca22d2214cd751849109e21683c708a110963a0812c884716940a4440f89560bda204c05917f50bae1758c5718b10fd6679855287d344bc1d643e585860b721f1c211078320dc16f43ab860a0c1c157840a875336946a98137181d0e964b1863512f10e362ab8a1e842b123c7be84ad00b20f6401783a90746134426b81cf025a085480942578d1a095a020c0410782194c04e437384261c3c35791270ae90dc678485be86af04dc09d8ba885ff042c087886685f3042c0878858853f2c142b78e7f003a045a146c2c32121014e2af805d00c6401c029828d007109d613a829f12310bde02c8ec507b50bae04b8c571a9609fc6ab42e3812e09ec64640bb81763cc215dc9dd13aa0efc4eb429f922e09d41dc890c84eb209c48b427384fe09ec6e74263908a043408589f2847f0444408423788ae108a119c08d1d5508ae297846309b1080607181fd80a2029a0fac2110dd1077601884a904e50496108812505bd072e30085f90b5506f621885bc837306e40de8beb048a368a0dec24f04822fa20dccd9d17ce09246cd41b786ae144a0b5d0750ae905a64fe88d112923f1c4ff414d828218cc56741419d460402092cfe30aed04063068f6a81ff0434087884081db03b4443810b13d903b6086810f107d03860e58386801b42ac00680e11952052c5e940e1827e04d45dd40b38bc217a418240afa0da156c2c540a597a2350203cc111206e129202ec4310b7d00e607280a48027179c2ef8302801b03840a081550299002e07a90e28013112c05540058e662e540048c39026e30f407580048013002462684c118a21ccc5ca800501d60dc2004cc45001a310414c8733172a092400586450d9a3ac400481f50456004c1f2400980161914622800d18820a643998b9507f231440fa84bd0012314a005c00b06e604b43998b95188a00346208249000a034c05b80b50016182c01c8c53098e12f462883f9020201e461f803b03ba07f475b8c4a80730a643998b950492001422d8039036211aa01cc00501a609d2006c0050e662e540058373025a08dc235400988b61b3400280d30e662e5402f83e9001a03ac17c86dc800b0014626846300da1ccc5ca8c45007231041248373015e05ac7cf8c4300121b8434281251d4100260768005189a118c059858707e20e6c0048c4f18aa0dcc03680af02d63e7c62185af00ba002c39784250a0a110478880ff18a606c40db8c3d1876065c0bb40ff899a153c65240b38012313c62a8005189a118c1b9806d015e05ac7cf8c430b5e00e4620805d188a0a643998b9504923c8a057c009189e02340028c4d08c601740368c450072310414c8733172a09248918373015e1de40dc80b2815f311401c8c410532448c0048c4f011a1ccc5ca805d000a3134231824902d20dcc2c380af18a2130407f8c3883730174622803918820a643998b950492448c00583730e7e0b84171416b989206e40de9049187103b600282008013001462680ed000a31342c3840302d631240028c4d00ba3114891803918820a640048c390982314426483ab08c61cc40eec733172a002c1b98155025a0bac623416b800a3134231805d00da1ccc5ca8c4500723104124912306e63e7c62184031f1a161c213829f2056312c758803b0c8a1fbc1fd8c51098212ec61c81bb18a503b62018f8c80bb1ccc5ca81dd000a31342668c5308be3152002c0ed00160dcc0b582e1211601743998b95188a00e46208249053207d4891800506e606ec0d68c53187a3f9c0f6412585c2002c1b98125211505ae3998b95188a448c01c8c41053209240fa8c55000a0fdc625822d0d161b147648c4f05fe392a076c45508b6313c62984650e662e5407683f307ee3f9c6dc848881db311401c8c4105321ccc5ca8249224630dc62a405d988a00e462082992246315422e838c807305ac1558c4318aa31148918733172a01741f98039187e08cc1298c470806105c2078c4d18a2312c1fa80ec84670fcc62a91230e662e54201840f189a312c22e839d007601e432286cd07c108062018c4c807300e412780790c921aac204405d82d60aac6218c55188a1ccc5ca805d189a164c7a38f8d075e313c2e085af04662f146c9820105ee41aa119cc430e662e5461f8293049e098a02ec16b0556310c04582af1892315414a8c4522461ccc5ca805f08ba01741198c4f1c960e942248e4f0b5a433c1ec8d6300b6197461f86971f3108ce0b582ab1886315402e845d055e312462291230e662e5402f8233057630fa119c1f7047d01763998b9518960fdc02e816b0556310c6228233178a44e461f42338e662e5462583f7007601740b58c5508ba0aac621808b055e312414a8c45046e30f4119824f04a630fc62380ed0c2a15442814233a2461ccc5ca86470d4e23c202ec16b18aa11741558c430116) (q (ReplayFast.packedGroup 6 0x53405d81e50712039c07181d714e6042c105800100fa14c41ad835f029a059c29981e501ce038c0eb8a730a5e046c24784ad0a4e045c07b863303c22a7a162c18b0cf219dc3588e8320e60b620ebc5330a6202ec1c481d302f214bc0eb8ad702ca042c52c8be30316332c29386791cda1ac469c813d1dc1075e0eb811b0216082e42183931a21075e0e9848f095a149c7ee81171cda03dc0eb8d9502ca18cc5b981e18bfa197c15241d79fba041c24784ad06ca075c528860b0616437c89841d7858605947478d910cf20e3c69241678002053403e835f06b6059c299853102f2274c50289bf03b205942a78d8082cf00040a6807d06be0d6c2cd855302ae074c0e081c3222e439c73189d3140a26fc37d816513f23654809838c80030d7c00089a51d46212a0abcc7303ca154a091c30d1f7a1912000c14d00fa0d7c1ad83e50c3219542998001070a42fc0f281230c56217c0ab81668247053432a853306be0d6c03e83e50c32000485f81e5070a048c191862b02ae3f742c781679fd60bbc7a28baa82af053432a853306be0d6c03e83e50c3200041c480c701820e14305880d02362c1424784ad0a4e42dc16885eb0526160438c4123829a1954299835f06b601f41f2861900020e2415780c701820e14305880d0c3a123c25685271fba0edc72782d1020e2c1408b85bd052642dc07990af10e2082c2c08307102621b2000c35b00fa0d7c32a852f029a0f940ab8001091e12b42938fdd022e18ac31788730bfa0a9432480f8800314cc0bc851f0236048c314885b10aa1d3442c82f902ce0c8c0eb81e1091a12846918ccb1e06133437c836b1a5a1adc22a82d9058a00041638232824736f4670812306ce0bfa0abc35b00fa0d7c32a853302f205341f281d30cc6046c314812390b6215442c82f902ce0c8c24684a10246055a331c52f091e12b42938fdd022e03dc33182a50241198e24784cb0cbf19242f5465586b60d7c03e814d07ca166c639855303ca07040e185cd0236059c314c62f0c3b21a4433812105fe3fac186819282cf215417c8cb11a46332c1b4816687cb18741f28ea310c11876751889a87cb1874298852f10ea0c8c1f28893091e12b42938fdd022e03cc07b86290bd644c4324c58d1ca518a62fe902c8c3b31cc2a981e50382070c88b887506460f9444985cd891e395c25643e59ed2064a0a6c14d0c5e0f922c7c89908ce22440c9885e87cb053427884f900fa0d6c1f2858f0b9a18cc7518a9f21aa2dca2e6c32303b2042c3198a8b215a2d0a2c7cb350b1e18cc4de458f8c66435450143e5829a13e41af83e50c6621221f2c4f906be19140a684f100fa0d6c1f2863311210f961f2863311310f961f2863310bd0f960c9832b8c66119a0c9d0371d0d053627884f709f201f41af835b04ee064c0a688690c8a219c42a883b1fa6218a0a6c4f9029a3a8c77a414d89e213e41f2814d1582340c53286030a621894195810b02ca0d8c339414d8a8605340888e870dee1cec195900b0c1d0f9627884f915aa2b2c2338af51cbe3a1c30185310c4a059437783630e4d064e1af82770c3204846818ef51ed618ac088848d1cbe3a1c0b286ef1d061aec285861d1dbd048630c902c80fb0d7c1ad8277024244b41f28c950a56163c2cd902d09ee137466a8193192a14ac8968d031dea01f45398ab100f20ee42e4c47d157d01f68968ef51a0613747aa862b1cbe2abc03e80790c160ef4804859915cd166e1af8c730aa606fc0f2458f8242335431983e506b6064c64a815b06be44b409084671dea40b43178a9f08d73b840ec87a288cf446c086810b13ed01f608d8385067233dc68a8f551aba173409890e500fa30920c9c4f103263f721f2d12d02423d3a1c6c9b3137d05d64a38ee113a104861af835b0bfa05d409085390c4105d62fe8493192a14ac27c862882430d6c1af81750242359c507865b0b1e04442d48b19071a0f941868ee10d661ad438986f708ce11ac25184df0bae168c73d8a1f1add119e58c83b907d618b455f43e58b522c64507865b1ace04447de84dd0b46046c0f483d51ade0ef41f28cdb04222e5a1c6c62f0c6a2cbc19181111dc21acc2d1859d0e2635bc1c68b7c87d72ad41dc8aa6824317f4249816f0f4213d4749859b054a048410a846707d6394a2c7cd6b0c5e18d454b417586b60d7c0ba43ab8bce0eaa0bac17509f207a427a811b0c2a163c20c813282eb16747de830d0b9216a415a81750bfa124c1f882a509ae3d548778649141e19545588ae1159a29cc43a84df00f20ef479546558c5a359c6978d6b15b621ac47c85a30ab604443298d6e8c931924507862f0e86359c31a89870b462df454b811116f2156c329c21108a519263178635126d191e6c18d3b026e2f92322c64510920cc441d464586560c8c439463b877a01e22cac59513960c9c47d46378c2a335a2e4c1751e9a14ac23b85c88c533d5426a45cf8c6a2b8a2e6cd151b6204bc6ae42a58bfa444426b42a1854a0a846fc45cb9ec60a4a2e4c4931f263d54269459b97e6124c2fe816f0f4213d41e983c9024239b42cd84d3218a135a2e0c2e707090f962528fcf07c90b767e782dc8b2b0cb419188d48b1f12f47aa8f9286df0dbc4b04193992a14ac0c94175885a05d22c5c1c51e7d080603590dc833f067c10045698c064472294c08718c5) (ReplayFast.packedGroup 6 0xa466618cbf072232da119c06b1eda3ecc04782928463000426e84631ca63d0a0bacf69024304844fc40b5816a0d6c03e835f0002137430581e10a6605e42988463004e039c2a7847d0906085c7a3801f1f5602a415f84dd1caa3d0c2418f4702ea11f42028231061a0cf42e085a30562096c1a386bd0d6208cc317828f9ed22e4c4494233998a2ebc77083fb057508c626e80a4816b000426e860b03c2118c2a78405016a0ba40524217890e120c20d41e189aa120c24a8f468213147c29888510212224c27388b48213076408484e716e6057c510410993f204245a241679ed2224c08589f88247039c1af832a82432d1444981650245009e1ad835f0002137409081670a62009c0f080e70b5218bc54684e51505082e31780e683c3182c24785271fba3d0c826911109aa0a9458284010a5e42dc39841d78236149c08b41ab83b2316c5d840b5898a100c7d58730804f039c00084dd06be0d6c00c8027016a02fc3a78797022e079408581d91f7e31d47e287c30f7633920bac02f003e047a0a6c231055600cc10b85cb0b0904861ad80e71d4635b2078c60b01e1039e07381ab02ea0d7c00084dd024205347ee852703aa2d4a073c35b024205d40d581e106be01f400084dd029a3f740838f431d46149c13b82d90d5a1aec073820b10e6075c56a420b85b21ad433e86ad0d763a0c315887515ae3a3c0b281d31ee2154c12d851f1c9e143428585bf0bae2bcc2d785b10b91078615f82c10586404c51141d795ea059476f8cf703ab42bc08b41ab835604820d9d0c5194d06ae7ee852706be39b42ef800109ba3d0c24784d5194e14bc324417586be000426e8121029a27447518cf4829b3d0c7ee8527091e17f4152911108020e8c26a90c50b1a4422090c00109ba0d7c090814d02cf17f40b084d921ce100c1d6859d1e8d05862a981c102ad05360a680011596120c0a9c4ef1545053600084dd0242154c03e835f06b6054c08d859b02ae07040e184d921ce05840b38483029a0594086888d20ce0ce466041678bfa3fac1d684031e8e164c304833482c313942018a6282bf05940aed0b11d0211820a9c4dd0aa6055c0e084e509b2100c5524121800201f41af835b04ee147c299853102f2048456084e709ca2b542d48aa48243046c0908a65138a219c0b28d030247042c7f5830d058a05443998bae824313740a9812310ea215441d84e505fe04844318ee10b4e1684359886d10de1c4c2ab8c0882a705740a984e709ca397c2d48a6282a712340b2850b0dfa1c0c358867f02be18ac233817502a63a3a0afcfeb061a42c427285a9138105762468f6914e6274c273816515ea142c7f583dd0df9053643984e310c504260b282c481ef396486484d681e3135c05982af099d010e06090b70085039e72f862b14e5038e317843e8087182c7598830800301f41af814d01c6186402185271fba3d0c08b80f301ea000469c841101e22f8c09b8d808003010c7ee835f0a4e045c0798cb5029a038c30c800100fa09dc07380f19ca21732073cfdd0a4e045c07980271e86154c2998e4f08220b4407884cb1caa03e42ae83ff088211bc14a80f71a92372c5fa8c7700c206cc0738ff481ef060c1ab8c5c81e33d0c1688fdd0a4e045c079848f054a44c4305906706723272021c0e30002053403e835f06b609dc08d80f70a6614bc0bc80f100d213340218ccb1a5a0224032854f0ede33846a8828f05220b440d58d311a1233c46888d2708aa0e8414b81f3008e037c5cf87d080870d6c1af8179023618640ae80ed02ca365c02181d301763d9c0b383891085010e032835b06be057407681650e9605e408d876f1aa20a3c14880e501a20a546c08d991b22363c6c480df008607cc0ea8109046503c61ad807d06be03dc29981790236038c30c8001029a05841c290bf07120b840f282950ede3544078815d02be059407640f199c2332c6588d111a6e34c404481ab01e2037c22c8eb882c303dc29980e30c3200040a6816082cf05741b3810b02c7271c37d89c482c30d6c03e835f02f2046c728876f1aa20a3c14885bd02c233846658d23196234dc6788d311a1201840f9869282c3057c0c08dbd1b560d040ae415f9b0204bc69c40f786be038c000814d00fa0d6c2cd811b01ee332c085810d19f903de2a981570386046c0af816501da03da0afc15d01ef03dc691415d821604344dc40f79a6a187c69b40e3800205342a1807d06be0d6c0b380e30b36154c0ab81d3035207040e1911709b2439c08585cd023629646658d23196234d407b8a8f151a141c74386331a621be454f8e591cde10bc35b85fd08ee3d1c6998593061628b207bc36502ca3c8431f852481c7059c000814d00fa0d7c1ad85330a6205e40af80e303b2042c56b81651996046c24784ad0a4e104408b80f32201038e0af814d01c60d6c03e835f0a6605e4298816700023604044816502c2057456b810b06463384770811b0d6a123c25691110c82393c1688d4902b2372c63b80d501ce36bc07b8eb905c20d940eb415f829a038c03e835b0a620d7c299817902ce00043e08a73151e07640858d8119c2058c0af811b091e12b48888e4f08220b446a48dcb17ea31dc06a80e71b5e03dc75c839305c2075e1c28dbc81ef0a5414d83891b79039e22c8dcc81c701f41ad853106be14cc0bc81670002))))) (q (q (q (ReplayFast.packedGroup 6 0x4440848ad90b4e0574858832711f10576088848d0d5a1ad4741867d0dee143c7ba84a3083e025c1db845107d5048603e835f0182039c013835b02422b544348ad314ce058c560811102ba2b4447b81798aae194a0aec12100fa0d6c1af802715aa299c43480c10b4e2a940ae88f68243009c0bd81211596062c5f98aaf04ee397c1af80e702f203040ae8900831705ec0138ae701ce009c0bd8aed0aae0d7c090817904ee397c0b28acb000203047a7860303160edc2b982010e19062e301848f02ca12c408381db031619dc100c6bb1dbe07861b1862282f704841ad835f01ce058c0608a65004e05e447a85a9154605760ed832702b905e6439816310cd0486060802706be0d6c13b84e102f221540908327103d05e60888e870dde1be4741867f02f2397c0888e870df219bc2d48a6303b6238c193815682f3059474785471a4105360ed84e10df50306000807d06be0d6c06080e3029a18d4420414d86be0d6c03e80c101c600040a68635137505361af835b00fa0304071800102ca05320b1c5a90b460802081c32d0c6d038e4e3883b02ca26d2060c0e30b5217f4073800100fa0d7c1ad80c10a3e040c0bc817b03c220ec4e089b5138a137c0b141e18a3e17f42d481030c6a05e20bdc5fd091e13d40f04179939226ec42089fb03d207640bc84dd09ea1bec4f741798b52276c2d18d81040213944f740c181c616a4000807d06be039c2d1820102f205ec4fd80c113b505ee31a89c71382271426f8d2a82f3281c31a89ca820705ec0bc8dc9020600bc06683f109b508062fe848f09ea05bc1528e93222208541e2904a818327bc24683bd0a161bf437980c10945039e000859d1dce0004013835f00fa1674073860704ee080472f8ad515be0b0c0b2820b128e2b2c10b834506c608ac69086fd0e061bcc33f8e870a921182115c51f2146189457a42178d7a1afc379867d0e023a1c23085451a41082e013859d04ee080472f80e700fa2b540b282c30002123c7a785991fe2405457383630a3e3b7c74289010d7a175c38542018002009c2ce835b042e039c03e8001004e1674105863516ca08041918ee0842f18d454a420b8216039a100c6b50cfa076474741e1a22213520ebc9db0c6a27020b1c1db02c5075631a8b0682eb18d45b1415d82163b847c3815789d62aea0a6c63513f5039e03e835f01ce21a400086351129039e013800106be039c2ce88a28243043c0c940e786b60d7c00080270c6a215441d887310d60b0c073884d10763dcc43380f7866a3a4a073c83b103e0c9c7ea8867091e13d43d0816f054a01640ea83ef0c91009e000835f20ba18c4319812101ee039c013800100fa2b3c0b28acf1eba13bc301860d190e0b0c77090190d5a174c74186bb0a161ffc1a2413b8c060e8c88e83f0824318c400081210c66048e2d28aa6824300044508001024218cc48241218002009c07380f70c662b6c084c55708a603fe10888f881ef00041ad86310c6629a201fc03f1d7e18f2073c60d01c7000477340c181fe27ba05ad0b7006615b480940a98216218a013c00106be1834773810b20b900061af80e7004e000431981071fba3a8c77a862f16c2044445a40018002039c054836505923a8c013807d06be02d4846830f05b21ab435d80e3208d02d631980e681530d6c75180271ada039a000c0e70002009c751862f0c662982013d0770003082c054848308fa000426e835f004e149c7ee8f430b32440a013c0a9174a167409180b5000213742a981d30152167403e802701ce0d7c4288633087e2d8445a815d144102d600080a90b3a009c073807d06be0422054c48706be02a409581e50416120c00084dd06be04a40eb8fdd0256055c298851f06b63d5401380e700fa02d40848feb05de0a4406084e5212a059443f40c19fba048205ac35f0252075c7ee800109ba04ac0ab85310a3e0d6c7aa802700fa0532054c60b0002137405a8533015208c489840b583c21362054c35f000213740548cd102ad02a6305800109ba0d6c7df8553045614cc24380a9042e0e2426b85e90616080411940a980fa000426e822b0c1611f407b85530a663efc1af80b501ce0d6c06080a909ae329c2f4830b101a16fc317800109ba121c23e85530a3e120c7df815b004e039c03e835f027605360a6812282771374115860b01ee046c041813a81531374115860b08fa03dc24384831f7e046c0ad8f47003e0ebc054807f0b7218bc147813b98b606ac5e0889b110a108445940f182762eb2060c07d000213742438483016a009c073835f055e020c052848309ba121c04185530a6608ac100811b02b60cf431780f101820d0462d8bb681e313742a9851f1f7e0532060ccd9027632aa05ac60b0002137405a84d70bd20d6c26c85330a6203c4060830b101a01f4297847d01ee153c1af8cad2262046c0ba8cbf199a328465b8cbb198e32f466481ad04c105d600084dd016a1364299853106b6182c26b85e901e20304185852f194e01f423e80f7101a16fc24184870a9e0d7c656851f2262009c1318847067a020c32385c3029b3da408d812081e3182c26b80b301e20e22060c00109ba02d426c85330a5e182c26b8531090e0804035848308fa153c1af8cad092a125c28f8ca72262009c073807d05da08cc060814d0b56046c148829706ce05d214bc1471af9) (q (ReplayFast.packedGroup 6 0x167458982210aae276c89085f9160e123437682971481088629c8220830f02dc17c400d801a061a061c00d0185085e0068216816b003405a4057801a015a021c00d00850dc60068370871300342b3436b801a3aea1abc00d0ff90d1e0068c90868b003485b42d3801a0b4a19fc00d1f3d0ce60068f66861300347af40d1801a0342019c00d006502de05b8289804e17e429884f9200a2d4205bc027016e2aa4557835d10c611f455083bf09ce043425286f50e262e9482a8aaa816f0a2408d863308ce11f4419802707aa02dc68b833905bb0de479d428986ba009a115d0051485075e2fc8e6a83ab15ac6e1415f9df22442013d12d004d053621881bd20ca081c2ef8103855a188a01bc8ad2101009e18485f9006e2bec53a8aff1546009c43b816513ae241c108832103c23b52013c59d16020d7c4eb8977004e241a01bc03705120cac0ea814d020618d40af89da820720f40818878829b2a9c0a68862818b18d443c4037861200dc1af847d065608ac06281d583aa2a92062c1d7074a084c2ce82c3018a138416e40c59626155c062432b94c60c3e31a8a78804f009c185cfe31f8d0b76246810f05ba2952184c28905f30bcc5578635162d0bce3198631154d0bae632810d1f210a2623e803682bf0c8c0ec815e84c309847e1422b83722aa201bc11d006e2a84115897e84d73f1c10782b304c3098438b422b8a6218d457b421f801a3db209ac2ad040e031c73e4037823a00dc551897f0a62035e31a8afc806f04740f68135043e00dc5528b0b077e242480687170d6e009c4ec4037877e035c55680370b3a2c7a01bc911065a415438a87170dee1adc01b8488843f29dc06b8a7e826b0efc2fc81350c4625fc1b1802304b60ab410f826b0e1a08ac35d8f1913b109ae1df90550af6243c10889de8457123412d897f0a3e1c3474186bb0a12142c78c841f02ca081c1af883c843f29dc53e848d20aa1c5437b84a3021e26da0f6caa91d4606e631a8b10804716f401185ba826b3fc43008565026a3d6a0d5c633154906865818633154504d672c80c705e5047608e8aaf0c623a8c553411d8c6a18cc7518b1681af34a432140c78bc207dc31040c5821e114a029c0c50bc2014a062c4310abe16fc1a990ee80bb179c2dd4053801a0d7478d855f00a601741e8826b069e08aa05bcb0315f22c6a036c06b0bd501a62fc806880d7003478440698a5a1882033c3bf1545008e2b590e880430b0c81c401781320a22006c00d111e008424180168043068403680c5016e01ac03380d703da078c0118135004206e2011c06d01ae078c06280b703da0684034806717ea2eac8288021048a368200bc01706be047200bc1a1001a0c34036806900ce1e241598791002e2fac69f813f1b5d005e06280b703ca00341868789018e01a40338017004613a41ae830904da2e6c642813f05d5008600680211f4232bc19e41a185f206843be413580d2019c62d8bcb026a2ec20d0c5a903410476006830d18fe01b406280b700d2019c010801702390686006830d213900de0878036823b07943a98117021606ac5d54037a09e0b62006c21f00d2019c0108017006e127408e800d09ee416201bc06d0c66087c01b87f909e6031405b806900ce02940f281a10019087e0368037043e1fca17cc63300d9087e03680370f4e01b401b8321064a1df201bc06d00d601a417c84cf0ee2248484c8e5b006e13ec3ce876906420c2c00b80230b46087c1874319867e379a185c2f900d201ac26787711242426472d84ff0a02416201bc75f006d0be603680c7018a16a417c838b0616167418c836906550c661a28319006d0d1603587f11f2e1da2195c7f50f060c5c01b430b8b521ec401b830b00d90c3e035806721650be617c876a86170c643b142f98bf2396c27e903f2082153431042c9848e2ff2036c30b00da167c3ed406d85f20b24036806b0eca0c3c195879906520d066f38dd3067f16246f5432b861616943eb8764861f0c2c2d2902e861711fc17c879906521d9217cc2c90fca3fac3f687e485d3159471b42c9861a0cf42d4847e858f09747db870c818711c424080c28577376c30a8de0854b0e0488b429786f2188a148c63112150a3e45f91288303060465c42798b5e389a0c3c0911a25060663781870302317a130c6a3050508ce83081a6846309e463e404d809a0cfa100c087011a31a20fbc51108d24322026c1f7009a167c100422b8bd6085e24d84990065082e31988f2840343e411c41b38b3a058a0b0c16109a9062e5da903d0b0905ee255811a82d744545ef81ad179105762ab82110aed0486746860e821306cc73140e7948a2364107821112a10336771825881830acc107816a817b084441b802680fb02f406681e4804f0c845cc400186be0004013810901ce27ac000802700fa039c08480c106b6048454a8c8702162d940b28ee10d5a1ad435d867d1dbe0e5474741218c6a0422073c1090c6a039a081c85705860c8c7ea40e780fa00041af835b01ce058c08480c10242249c44a8b3f022207a408d81d902062192090c16302422a4c42e8a89022207a408d81d911d20c8c1f18a910b4e29e4081c10309ca3382090c1211112043c191819309ca16a443c412182ca042c191846a821303040738027000201f41af835b024229a4567886b15be2b6c0b281631586) (ReplayFast.packedGroup 6 0x16c42e5832b20ce0cdc0318f1b06c2085c02781550ee9085e1b88347042e0d4c28e45b1a25a16c20bcc60d0b92172c0bc8f4e8b97048c2d880628b93048c03183c921d63dda2e0c775065516fe2248f768b7b15f480945b19c9e3dda2d7c4e31739166e74b8de28b2718bc4a145678ace2d7a2c7c7d51005163624185aa8b1720a448d80991189160655e8af108422b52132c265024515de09190208ae718cc51a45678c6218cc47c4203847643ec10185ba8abb16f42dc85df02050e0e0918b5e84cb442c80a8ff104ca0e0a081c10309cf139c311454d897a18822a4d11915d90e0e29a83828447088c31145478b7616f42b5843689cf3ca431043338c5618cc27341dd8c660cca015c02b214e11e41ed406b80d607740194371806610d41b844e789ce2b3209ac603225a04d22a2c1871a051496292854503c6228a0a9c63302a5151629288728a8718bc576453f95e20da452f44ed9f1a14f4276451197da14446d943b58bd20ed2217c56b03bb0774217453d8ad616e2297caed0c5e2e42034c0690c5641e222ac4550c5e2aa2292c1db03b22b7a288c3f71b6910a62148511029e04e45ea45119a8604f45f744ed87e23e34067820680d301a4593442f885e16fa274c5f5044e02ba123c24709da3fec12984e885d70264175450f8bee089c21080ae8a1b15944f3450b805e0f6a27bc5630b09055687d90ce827f0554705813f1aa505560aa813d1aa90c4e88590cf0b5509e602c83da849718ac48942478496091c12483128497092c70c82791c51092e12584f68a03389471183f7183513fe12982510496374227bcc1f184616bc60b44ed9bee38046fe44e9981630421dac5e70769137e7198c2d07ee38e226cc68d04b1135e6df8bf489ab14c47a544a386ae0d14809433389da139c561431f8bae128a033c3bb00cd0c4e6158c310b5e3062091c31309da18cc091860d15ba3a8c76841238626048c2768633146a3a8c1fa41238c66048c18984e709da2b0c3068ea31a05048e319831f062613b427781231d462fcc0b1431f8c660c7c00083330c5618347518ef5211e0e82199c31309da0c7c000896b1142420c4e44313866628ec31984d5063e17c430787350d5e0ccc438831309111356319831f0be2183c39a86af066623fc1af897116661222235c21113450cce319846b0002135c42688dd066625544d484d50216083416f86b70b321cf451c85ef0c1d135e000846b1a1a18cc26a88dd12aa26a4106859914720d742f781211445135631988dd135228dc1088fc30e2e1c4c35b873909530b5c2ea860e893718c447c446b893612a4319846a895f3994012446b800213542f8831f0c1e1cd4357860d067612bc235883b138201dc26b811b138a043468e84191775135e7ee84f1201e30b2235cb3308d51356306831f1dce17c430787350d5e0c4c82e44af91960c4c40f449b8c1a126c25784d38b4a133e7518148895f18cc25744cd822a044c1ab44cb9e5e08f2257c35f06ba17c4686860f0e6a1abc30686311dce25ac47c90c114d112a62d2849a894b09246d644a18492388224dc6331a1a17c430787350e1e1abc000849b11f625b459989ca89373f0c24cc94d13ca083c4a2449595661084560447f94ca09744b344778c562afa239c62b15d211be75188a088d73f7c085882e844314fc110433981760ce2234d02906b1114e22981d91f462b621d2c55d07490ec623483b086270c4c7f0446181d6162a22ac027163908060448200865317f425441f5865207d2057c5c3015d06be06f81ae88a721b40f1889c82a7139c0a9443f86f63fc20b6c16d1929106e0b8851c8823009428d440592b6289a201c37d222d0ffe29a862687eb18cc3158a3e87df026463e41798a5605e2198c331134d0fb6319863112d5046607c811887d7125c1e2437f86fe40921f2c60d19a90f8e2af90ae87bb3ee42dd43c58c16417a1d6c1d9113d0e962b081088747120423880d081af18141c080d6874318cc67f43958c6a23f210ec031003e08721c9c0b308150e4624784da840f081c2de438f8e2223421c6c473090a03421c5c37f01a10dde1ba837701a10cae315863312050c3e3158902858b443425742898a4e13c41ec8f4284d7074406841ed891a40d477041b9804e031483d4179891e05e20c3c4f11e8505e67ee84f107e9058e3158068818b18ac062411d89b2134c1f68f8c818b009c034c6331561009e08e802700d2061c1bc8ff106ba058a05bc3ad0e6101a608e8027030e3a8c0f680690bf23a4c2ce84f5091e0c340dc80c502f2298c4e08aab016e0b0c2ab8ff682f305e418741b98ad2188c17382ef1f5e07543988ca6830f009c07b811c82f318d44bc8b1304d62c52062c187117101a608e835f00d23a8c2ce832b018a05e431a8b131216276c1088557051105e64e08aab11e202a40bc40c5818a218a034caa90372009c1af887b14f6047427e806912fe396c58489dd0a3e0c340b2810b03b20b1214bc2c1207104d63118621026a008a144c10b08a5088629e80d083432f3c0d08da1027e34f20d0cbcf17cd061e48688cd11ca24441618fba81af14d431240b7929a2702013c0271546035c14481a1004f009c05b822115522a9c0c384e113820d742ce88631556044447882111f2a1c5438b86f70d6e2202110c187016e009c1ae86351622))) (q (ReplayFast.packedGroup 6 0xc7a2fac35d153517ce2aa85748bdf083449e45e18b46009a2ebc58307a917565a18b2b07722c322e6c91b13d208344be4465873e110c11b86c9013909ae232826a820b17942f381048b9712ac7a044a7894e0f6a2e0c01d1e790f9e79283e71c6a162470245bd97b616f45099087129d16f649c8a13133916be15985ae8b733f9476e45af841a2e822cac13d0a19164e5fe858d9bbe0fe46f040698b4a01a22a6c227105115061808b8885a70b4c1ac42b796422c9c2e18b2481bf037c13f8eff03b20ada289c28f03c614361aa89e5139608344b6450ba26a02021d6c89f075a076c56d44ff89f6020c04080b9003604b20a7c14f0ee913be2fc854c89bf261441a89f084e30d7413844d596de293c113892c8517086c787814905163d4a266c4c50e6103c65d58c5b01e2144c5d340f198b603c45d844b191b6238224dc8f10c5e245224cc01b0a150e4e1c988fa892b179c2c2445b899219b21efc3df09bd019602f80651851111e22f845d1c750efe6a2813707ee3582071c0e31bc90a7e14f85ea848f381c22d8e0c812b02540498781048e2052180c49506010c962248f0083f707ec223404382520c94021823886030c042ca43258c160efa14bc3791e9d07ee0fd8325052d12562d18cd484a313c41e281868487090c128447f8b262402235c32d15d910f635d8bf11e310c061808cd4861b0c347f54301861a3fac18043f584224492193c3f5064e0cb44e343f591ee0c8c46843ef804e2ac21f5c63513990c0600083008793292482a439391ea0ef447842c989120844164438f871e1c441078948860316a418085ff061a0f2430b84dd0b3a0fbc1fa83eb0c6a0e4c19389c5077a3bc21fac3c90ae20fd40138635119623d447e810f077a415c7ca43f58a820f221f7c30d1d250fae196832712890f261e4832d064e27221e4c8d3064623e21c9c32713810c062b88355027b18d4147413982722f9c09e8d3c8593122410988c284a717fc1c9830084a3339c1298bb2848709341288bb8829f090c16441398272053c5e642c989fe0b245fc4243849a090c1288c0c877f0b3c82140b3825607140598f8087631c3c7ca43818ad604221aac57109310cbe1c083a2852f0cbc4684103824615c43068479024211f47a7835d0396040c189416380623a7a090cd0d0241055612d910a824300040b183ed024604840b1815506c20a5c7f8805d0a1905560b181550b3e0fb414bc60d1dce18cc3188213146a0a5c56d415582c604842b880270c1a3b9c82e81551a09058e7518121824604841b0862b06aa442c1a7850c824318340b1859f0c5604820b1c1630c1a340c27185d4861f0ef42d742658bca1702003c633009e001c23940d780020d82003c3e5000e077400386330c563a8c55f40c78c0a035c7e080c68417083c14340078416001c0a9820b009e18ac78a86331aee0d6c4ba82650216202a132c60d07760efc062420b8c660c3c132820b0c620ec47518a69058603fc7fc43b18c1a0cc67518b7e861f18cc10582650c5629cc57982c320a63fe2132c63304c9082e31985ad000e013c306830f0c6218ac3f1833104220ec410582c3051a40e41dd80c50c0a0dfc311859f0c420e0410f8ada876318ac53982c3051a40e41dd83b115dd082e30285ad0fc618c41058a68877f120c7a7430f8b5a001c31887e3061e18141bf86230c420e0410f88f88663274c77386050417035c063c37f043e1882003cd0d0c66031c0038477145e270c10882c120722ae45d281dc818f18cc10585f1000e048c027862b04ca0844160834520721acc35b87130e7a15d42bd860f0aaa0edc1df83bb09ba0314198859f0b722b1c06384ac8663167c57742658c1a33d47518ee6841718ac51f86311d4628d2003c331041618cc3068337009e18ac481863111f2001c132858c800f207c4f288b7000e0fba132c35b04c90ec62cf80c486ab1834090c63307ea3bd4577812112e90d16188846a85d700bc1f542178bca0ec2061c47d018501761aa805c81db05fc07640af8be602ba0bcc25d1f6d055627181788243084c14b40e397fe0fdc6f3404f8b320f942d280e306be05540718121009e16143ea84b0809f04841e983c902aa013c3ea83450b7904860aa80e306ba183452e860d0c6218cc77383ed09362b6c534820d0bde04820aac04f09aa085c071c3e502aa038c751860d0b4a13bc17c4155809e038c751815483bb18c473041558c1a18c43198ee720ba2b6c08585ef203229a40a9c3792049038e07185a5009e18342df8f4e81c700043068cd501c607742e540e38c1a335426685cd087a386c02785a502a6046c31985d506fe0b7413780e305fe0554564849508fe341a071c9c5107625144e189c701c60baa2eac60d0ba73bd468181791aed17362958f4d004a0d822e5c60d1dce41740bc8d04899b169426645c98bd6170606385b88b63033c74a44cd899a0d84027837900c6157c306833d07ba335486d85c0899b013c306855f067a0f741b082cb0e8112c62f284cd09610eae2f283aa878b123c1e483c509470f4c1e484a2858b123c7be82c50b6116fe7ee8527091e13c42d8cb05078a045a1b8c10f150d013e027860d0b4a05241af835d026a048a10bc60d084505e60888155a0163714307404f8002048c02785bf00c5013e30681230b4a018c0bc8e1b1cf2) (q (ReplayFast.packedGroup 6 0xe8c01c81eb087e0d74780834d01e208d415840f18b3a048c66a83370b7a367c6f18de90a7e066201ccf0106a20d6c03f8479074606bc780835d0b560d3415880f10476438400e849100723c7422840f188fa3c041a6835d090207ac0b981ad060a1854399850301e106b617881ad0c2d06e6153828f03be14320d6c4bd1ea102e61ca8932805700643aa802a812705c4245841a80ff0d741a5834f035a10c4012835b00fe10c42158f350e6e3c9c216873108923c9c2568f850902430c049859d0c220a7a049c5ab037212f4304407f869e06b421880251e6a0d6c39b842d0856024c06580b9039e0714137820508f2007439883db00fe071c2d582cd0371071e30886130149024e1a781ad0862009479a842d0126099c23e8479038e072c3ad41c7835e17ac2b7859d1e9d070619e83028373335409183370b7a053c0718912835f181c2fe85aa8127024c1d141ad86a63c020d4c5bd0c6614320cfc2fb0815066657a8b8303be22d20c8c31b11a5060e086810b1355014602880f50332045a0a8c37f065e409209fc22700150466530831715e903e65c488c906360cb44d440df9862092471440d581aa27ba06ec64f1861035606480d5168d032648f8d050192260c561859d16920d6c05e8a8881ab168c68240c99586341448f82b30192291c06a82770b4616745a38b4921a2083c12a898881ab0c5c48f40c981922a240a98b4e81930c0413b8b4b123e27bc16183cb0d661c4c2ce85a313122d2205fc59d08b5029e1fd8e551bb9027e2ef89010c4218d429889348137119c1218ce91a16093c5dd408f96ba0434458407b8a9e42d2036c2bd035e1a92020c213117500f60c885aa806b15f407c400b807a002c6d2807b181e00d409f81c11c16052c0204035801636942a881e9082e05fc0368c8b00f6303c01a80d500be021c0058da51c1e37ec14e808f0136192c7698461035244cc706408f84ee09ec13f8df90516374a03dc03d1e8901b60058da50346002c6d2803d1d52303c03681e70aa2382c09f814b0dca33e2036cea9181e017c1688e05001636940d481bf038a070c0e08d8b1c1a380c6a98089026233e40cf8dfb0882112c06e829b1c120e7c22b8657046d010679b8cf880770d7c10d401181e6172a007c66902b1002e01e800b181e003c6a9812f1cce33e2007c00b181e003c67c81471c16107401e8082801f002c607803d00f5002e0e9806f02a20ea470584c1002201bc0e981511c16037c706814319f20ea407980db1c0e002c6c5808f001e046c24e84ab0f7a38147fe803b073a045c58280511916060c23280411c121104869400f839a05fc06580bf1c1a06c407980db0b9601bc7fe8e051c06362c1238e0701e6017c25c84c3014e322c028800f00da4502047c00b00de074c0a88e0b01be00440a18cf9075203cc25c90bb013e322c047805107120d5c72684f3019216aa04fcd8b048e381c70681b101b6060c01a80f30112017c01e85cb035a381479284651d96027c704400b80de074c0a88e0b01be091c0088e0d0362050c67c83a901e6036c02f803d038e334c212800b1916021c08c817f03b637247d685051bf2148c1518e0e8017024429b819900160ddc15a81fc8233381c0798035023238242e581ad1c0a416c22186ce8233021c0e380f300be00f42e581ad1c0a3c94765809f8da20a541b5401180de074c0a88e0b01be050c67c83a901e60044645811905ea06b42608e07048e38340d880db013d06b607985cb00de13047fe41198022322c03781d302a2382c06f8e0d0362050c67c83a901e6036c74e84c11c0e091c04f85cb1ff9027e04f80a79c06021c02f8f251d961b4414d8dfa8023179c2f1806f03a6054470580df028633e41d4803d00a213040d280a71ce204647bd84ab09e603247fe81b8801f381c0448df9054233b47ce865d0022003c765869704be0f8413b8ec31ff906462c1814e816f101c25f84b7016d027e2e58e04807b383c07480eb013e382c01e8e0d01bf12f41d4403d813e382c01e8dfb01d2303c02f80e5191603ac6d2845f0362337c76580df1ffa03a4075836681bf0ea426083e71c0d027e07480eb1b4a0544607403d81d2303c0758da503220d94703845d1bf60a740748c0f00be0394645808701d63694069840d035a3ba432680df00b600d42c18397043a09dc04f803d088233e425585d681bf021c607805f0dba1a94774864d1bf6053c06f8dd2835b03ac6d281b1035a383425e8d52872f0f642048441089a33e21b2c0e901d60d941b3c4c107510d960748c0f01d636940c8c1511c15059610985b882b709547e340999042042c467401782b605944578a19021628644d085ef15da28644d08165115e11ac16f86b30d6a1a7c33e8017166e11f42a440178132005c1cb819082cb17d40b2815b95da18d40ad8b7a82cb24f450c846b02ca2e148448edd0d661a7c38989a115da16bc8018b8f04b617cc2dd41659342150c5c88a19058611ac576893d0b5e0f2c5c786ad219e1aec12d8f191c920d8c8128a5a82b7056c1b18aed06b62a6c1b2836714b640945c8415b86b60d7c0ad8b59115e28643008a9a82b711ac1ad8a9b14320d7c457815b0d5a431a0adc6bb1dbe056c0b28b6f09221464297460188d642c435686bb1dbe056c0b28c9516dd11ae235893c87ff0df41ff431f8dee) (ReplayFast.packedGroup 6 0x1ab204fc49b0bc2026e489824b122a009c00c8290812b426c529408f8002023a048c55f0b91023e7768a0d0b46281c0478a091296234c7e387170d220a3c04885a913b62724159901c81230c040c889ae811f3bb42ce8a0c808b084c2ac82c304ba3b746b486ff0d661ab4022869f0e3e1aec60e82830b6616d478c80d9030a110c1548459036a1a0a041c25d06023b8421e86ac80d303a4041404b841a03341e5402594d201a42d4808f0b46023c2ce8a79152226ec012804b060229a4549855711d201dc029895d06be21740858125077a06cc06a405384220acc1b984d8804b29e45488a85077626ec012809114d223a418082110af61c5c348807704b20acc029409194f22a4454280911375009653c8a91150a26ec0128091944a23a41dd82110f720d12012c85d14f22a4454283bb13760c0447482110af61c5c35b8024809723a44dd8103152a16740258a92811f29a4034c6331529014e1af895c8097289484f8311207500f610883b08073065419c403385fe20ea014c013095d006600c847d00723d340008475087100660258029007a168c751801921b2174a00cc019006601a2025c5a309a500a601e85990b46169423e8039002e012c30c842300a622c4441887d1122226401483b920da1c843758f1e80a700e42d285a30096186423e8599007a005c04880531da2023c5a189230a1e292a047c08f0baa0ee4210891309d2290a047c08f09aa02bc317858080a70244025803d0b46166400b85a50072014c4918913125a25041dc808f821a023a029c0910b46012c30c84230b3200f42d2847d0072014a047c42120363e6c8364053860202545928b5d15e20ee404784e500ee014a04ac0170c5e16045578ad5159641b438e86f309ca3192048c04b0b4611f483f404b8b4611f40258ea31679012e025803d0b461694751842316c222d44a183b915ea025408c8090812b0c04048d09310360434029c1d90bb9012e2d18599002e00e401e85a5003200cc5868b2516062c9c2ad89e319d6012c43e811100a601a626e855280a7278c2468e8703261bbc54086390455012e2d185a5122600e4592835d06be2a0455785af12f500f600c803309e2154a014c8b111321084441402582160b7a00cc0010b3214c42d180190e6600942c180690906168c66a804b067a3ffa012c019000211f401c843b0b32168c24187330a96013c04f8cd5067a30c471e8e3f1bd6390404d83f902be173200cc025003200a423e80390b4614c42cc803d00020864027403d901e20642e18814804b152c0198fbf0b46166401c80250246005c19b8cd50a96121c2d2847d02920adc299821f0002012c01e82af1c8e08ec00e802d0062035c0bb82d2807b02ac00585891c4a326c01e858b1dfa090418c404b813e3a647a3403d87be326c01e858a804b00042d185a5009605242a584750b32121c02980cb0c160bac0bb8025055e0aac59c80d6804b0d84165802480a7121c23a8090809714d41bf821e8067168c66a854f0aa2121c23a80530b4a44ac2c185990b4600e400080331d323d1c04a804b00d102561ff862706f23a6c1bd83370246025406840538b46014a04fcf471caa0ebc2c2409b9c5237ac1278c3080a71694267847d009e1ccc2a78475090e166405d81e5001a070c31380bb067a035c029823d1f722ce201cc47d0071024629980d080ff11742c48fda80a7053c23f404b867a0f7a01cc0330abe3d5c7bb8039015a10da01cc55f192a0d4c2dd40339d46168c2d2814901ad00ae2508c24804b0ddc0e0401388fa004c1ad821b00a615fc2cc85a3004a0b2c808402599aa048c5e28383066e005c09f8576802700ac029802b06ba004c01281730b32048c2d18017066e335423e83830aee089c005823b0066007478b4033866e08ec2b18f7b0316026a012c02b0026048c2d285990822168c66a8337002e009403780390bca177c2b090e1218a002c019857d1282244c4808fff013e18d42e1847d126d00e619285848067091418c4025805610442d1835d19a2004c0158cd5066e00942d28599084e3d1c091801706ba0c9427b823b0016037478b804b14521534429402588963c02009c025005611c42408033214e16141bb8f39002500ce165802b1c960f1c1e8849320e214741a98173041200ca012c02b0b320d6c7dc8025007205c404885a307460dfc30d40398a362ce41bc81d106ea030a012cfb90fee00942688f3516720dd40cf402b80fe06f41ae8039085a00942688f35005602fc08f82cb16720bec1ba9105033d047e0128f35023e334422581ac823f047c2f185fb09920d6208fc59d21c102fe015807f037a0d6c286811f024616f405f80f0805701fc0de8039004a0d6c015850d030214b409e418186b600ac078850c823f01fc0de8039004a10b4268835b0a1a2ce41bc80f18c5e024e073893b133e083450a402b80fe06f401c842d004a134404980f1167200ac1ba83a281e303c4049807f037a00e4012842d09a23cd41ae802b08fa11e41d18cd105620d241bd81af0bd606b42ce81b30ade39fc00e811f030106b60918cd5066e06b46c28d9e835b212445888a910a6165c41441999a9e2ffc0988ce88303060432d40f1889600e2049c07f037a00e429d8024807301fc01580390902032c0b8809304d6146a01cc07f037a0d6c1ae847d0902)))) (q (q (ReplayFast.packedGroup 6 0x168c5b6892f16e2083c7e387170d2201ac528830104b20acc56b406b86362f72032c10f0de1014664682e304fa376a025c463016d00e603b804a80132e347518b76800b0014319800880531fdc014400980ca00243a8805100321f643cd80390f5e01ac043808b183a3c1c7854039800a00e404280c700a102163cd805100321f6400487510fc20344035c35f0f0d019600283010f5e0c743b3405180ca0012004c0050112022c3cd805100d600246b487b502a600e2004c79b00121f4c00c87d904221d9a035c17f000a04843ec801900cb18c43e94051800a0c0418a87ae807318ac3f540098c62001606080050012042c3cd4009800a00243e98085000a1d9c0008787003216743ec87dd01a63f447e34009800a1d9c06080010f0e021404480870116063c33c867b0cd61a7c00480d3050e1f6412685a702ae1f1a004c00500021e1c043808b0509001600080050f0a001400080090c6a1e32004c005000200643c780c10112021c0ec80730216062433c86b10eba0b7a002c0850b4600140048213041a1dda002c005010e022c3b082b300120a042b886a10cfa0192004c761010e028c3ee901f0f490016042806b0b3a000410d8085011a021c04587dd000a31ec6418fb918f232242c48c810b523e32002c00104360304044808d000a361c02880391fd900160008005001101ae0608089010e022c03582810d4219f4050406b8566006403540c1800a1d240608001000a1d1c0428087011600642ce87590fba307410985570d3903060028757000a18d43a84065800a1e6c03287a50032023a051c59d010b1f9c04280a30fcd02860ec818c800b0014050869b0d7603041ae87be814300141af879301421f9c0438019101240043bf40a39d46028a060cc330f51028e3178816814300143f380858c6a2002002c0c1000901ae31a8772800b0d740028fb5019100164bf866d000a0d7c07280e10a522ef42fc808503a201ac29c8c6b1b823994050838b225d01ae072835f000a03842948bbd010a02240458539034616ec2a38d790ada028c03581a5020a32f40a384bd1b1d03865de85f90112021c64f82230b6e19b40e88e7d067e07dc0508c6118da13147d28cb318cd00162fc835f000a25fc33681b71cf90016072819d010e022c4bf851502fa038462c80f5032e00140978c7081cb0d7c072819d0cda0d7c2fc8089011a022c6c68223055a081a072c66d0bf2021c046808b191e080473e82ad039206dc32840c98fa618bc40340c186be03243cd8785010e00643d2859d0fba155c0608760819303941ae80c906ba01cc044808b01d61e2c07487b681d737643d08187034a066c727820081d335a4109820d00321dda072c4fd06ba0324072879e819303243cd8ea30c5e1eb2064c073021e03243da8ea30c5e1f02072c08901161f243c587b7064635a4106876c81a7021c045820a81a3021c045872281933de4619409b824201141af83ec81070fb4022cf610c62004e04782130c1a321c2b88013020601f41608f0b0c6602bc81c86b315b61c4c47c859f0f8a009a009c08f0426183464380130c0a18cc82e80450c46054c1b180251dba0b0c35690390d762b6c0aa8342808b1f3c3e9808f06ba2b7401280450105004e13b857102fe048418086330c623d84047828f04360dcc00387350122137447c801315ba15640fa810702223df40644013811e1814180862302a6004c1b180251db22b3a048c3010c1e12a42e88fe480e70c0407c407180e601c404f40659ede1d2202dc7810f66056c3d5405580aa045a02bc9011052077c49a40558252182c02a805708023ab202bc41300ab00bc02a8279081204a43058ead058a125c167859080ab006c094860b02f60e94884404f811e3b740124003830615a402b8091114e000c2b4818300ae024445383b702f203442cc82a506fe1694302830101d20394075800100b6013c2d1857d0c4642bc1bc806509460d8470d8055046608e47a4810705ce053c0c0405b80b63a647b284a307ad02462b4912d204e3dda02bc37f0b32015c03fc2391f6613da02bc0572049019600190d680af05e40c181850b4a019402b80d101d21814180807f02523a9431084c7097a17ac1ef857f029e027a03fc5a502f2060c0c280650c0a015c79c830680af433c06880eb01d218142f485e7059e1614311912d05ce0bf459483b500ae04ca032c0d101d603a4069859906fe181418082e11f72062c2d68f530abe054c1f1912d0122099486b82e705fa04d42d1800b04ee019404d85111ffe140414e82b90d521a1411683bf01b901961808065183636b409b8d5880cb0194124829917c205ac6148c31011201fa0c5c00103f106162cc85690b4a04ec1f88031003e15842c280010431060e0bc8150830324b449188ed03da235a0bcc5a30b1d05de445882d041e02620b9c183109e043c41c41718002086a0abc1db02ad057e86d900f0965056e1138311001505362b4822e80fb15cc52940398072065403e40d18ad20a941bf80d0827f0acc107815a827b18bc0b3411f8222046610882df024a0c7c35a40d9842242e204cc099021a043c40e4039837e00e2014c02920dd033619085ae81870e9c25340b3838602ca05fc565070102ee2ef83aa8027004c0a640af83ba2cb2004c0e5001101ee075807a815b0f341e240ab82f2) (q (ReplayFast.packedGroup 6 0x15ba01bc633018a026c0908123014200dc081852702da028a01bc0c501363a8c86c8027018a019c271809b1d46029c081803708ed029e2f685f1147d028601380c5007a028407f806709c60c3c37b873b0c562e2c51f85f10c1d0286062809b0242048c05081150226040c051c18705123c341a3853c814303147ee809a810701b4053406b896210a201ec0830b4601ac568806b11ee01ac050802700ee01cc0518a330106271c01e859d15a5028e03580a1138e009c04188f701922b3c27580a3026a019a051c06b0146271c3e68301010605bc00087a109ea0edc4b48107101602b456840c98106032403580a30142271c3e6830102de00047ee83b712d2041c405825115a10326041806b11ee028401389c700ce139409a40a38b3a020a050c5a90105022e275802680d718bc041806b0116020c2d1862f0c6a01ac0eb8b628107020c76d806b02023b6c59d8ea300d502361de80268107023401385a9011a3b6c041408d8002023406480a116d62b540518073132224b4076c07700a5028600c80a08193050405040a3811a271c3198a02811b023443485a30146225a046c0a1011a03b406480f681db02847ee808d823603b408581470b46023403b814d09ca019c5a080a38116028a046c5a301da01cc48e892909ca023431d838f06b6239a0a6c733178504d609a85a315a1051e27c80a081db03b40a389ac81db02844e3883f03b20fcc03988d100ee00642ce89fd0b7e27b407683bd09ca1772064c0c902dd051e05084f90bfa0b845a84145821608440ab86590cd102860a381450b4605d40508144828f05142d18ad10143022c0504145828a2b3c3188ad4828b18d43198b64826b0844046410580e6083c86640d182a60484062c63308e502f67a982ad044102a606a810f011d027e3178066804f041404f80270269027e01380c5020a17845914027818a168c22a8027028a02a41f780d1013e009c0398455202e02f438b8a830d6e0d7416f810b10fd03460688454815303443178f950e2e1adc0398edd05be298c1ae80a8826b18bc55541058b3a031608282f9018a006422a4105820a009c83d410580320be2074cea301d103fe3068ea3020a2dfc7518105026a048c00987350e1e18347e18ee70c6218cc07f413588de0414097c003024504160368ea3114204141f281011d46048400987350d5e054c31880d5004a013c8588211104904167518eec82033a8c080809b024601b4450410186be3a8c001804587da011445040f9866e002a028cc8d00a208c464940f5851e013a075c01916ad03a606a80e58c6a019a04ac4a517d902264d8822711ad015e02b8017012a089c51e81df10a5019e47a8067158a168c0728d0480cf2714108807300ce28c40448ac70aae15d438b8f8b1389019e0728d0501ca03546ad85a900cd0396000807300322b144b389c50426022456388f51f8e1c5c35b90c105be29941ae82fe8113167456580890c562e945664089938a359c2cc8ff1158a0224180837914ca167456580130e6a1abc76e821111e902262cc8ac50136167456540679d461f2c03381511565019e55180d509d6271447a80670b462b12033c0670111038603982e481230fb44cc40038032000a036d0cf0032180c7a98003055a0d2c27340138c5618cc318806d15c218c4319800315b2004c000896a80db18cc3158ea300da0ccc00c8ae9060200047ee8187012225d2036c6331d4618ac00c8ae90c1a01b2048c107076e202c4e9406d9dea414c0484005800a01b200ac0050029036600286dc81a7001436840d18422027a062c571018903262938054818f351c11c40c1865611fa053c0191e9d028e317806a814301ac3168b668117000430c80830ae2167404589c7129202844d6830104360e3c0b488d10e2e0acc34880a304b10286000838f0002022c4a489c7014e3e5438b86911c8a2342045c08b00020e3c05380c11f2a1c5c35b857104360c9c19a8f0b1bb628cc15988de8117028426e861901060fcc2ce8001071e029c0608f950e2e1adc18082d7057e02dc16f81070ae2086c751808b018e0acc2c68052818f13ac49340a180020e3c05380c11f2a1c5c35b830105be041c76e857104360aec050808b0566239c1ae810b1045022e30c808301163df456040a180020c041c780a71f2a1c5c35b82df1dba13e427a837101da0d7405040c18002030406386150c32000445e8969065a0e3c2b8821b010601dc16d8bff13021c2427e8d9f03c62632063c6190002030445e8969065a0e3c2b8821b01060fcc03b82db180a057c4c040c18c32020c2758ea3131902de2fc814c814f16744ff80010c32020c2b88ad3131e084c10d892b0642014c15980a380de376c30a82bb014e164a050c8950c6a21a2046c07305b5022e2a08ab6811301dc1fe80d90db1021e3899016810701ac0418087004e16a42418b3a810f16942d18b0c8107020c0508027010e02243198a66811318340fd82c30c662b442cf8ad32072084447b408386b6023405080270116048c04482dd0105022e306859f02a6080c0818337011502862d2801905e502361ad81ab0b4a086c1ae8006811727f45268b6902b624a2044c63315a1021e31989c6810b18d4012406b82022dcc03585a9161d01ae687859d125e01dc035403d844e00f4108825680d701ac000899280d7) (ReplayFast.packedGroup 6 0xc00383011dce024431a8213106e013a010c00906ba0082014c35f00110086004835f00860c0401081030202017400b80d10006001c2ab8164804300241af85a90bf2168c004805d1d46086c014830106fe015c286805b1ea60d8c0368621040e13b40108a6b13963b7435686bb1e32096c2dd82170ad6102c1a082ef0c2a0422010c02900ae016c2d1850d060201f403f802111c501fe014805700b60c042d18ea300fe03d4185896a80ff01f4751805d0012168c2d4802906fe015c02d8f5300da081c20f8fc10a1a0c0401386d300fe05444b2407f9f8e1c5438b86f70d6e0f2c16f85db020e2cc43d0806680fb3a8c02e80090b4616a4014837f00ae016c7a9806d040e107c7e080270da605444e1406d86c61434180821b04e201b47ca870d0e2e1c6c35186b701ea01fc46589b5128a122412e80a71f9a09846ea8287057e0bb404b8273016e162403e407f8a1a3e5438b86b70e2a1bdc180802701360b5c2ed8b311fe6019a036ca6b139625b457282c301563b7202dc02900ae0c042d1805d0a1a27343ef8ae314da0a3405181511571015e1ae800880530024011c35d0085002602e8ea3004602e4011805d1d46015c751805d000200242d1802300b616a4013807f00da00a203fc07315b60514437406d9d4601747a983630012168c011805b00e60dcc36382b3075a0e6202dc5cf0159015e1f5808e805318d44cb402380e600242d180011d46165400485f90c4202f401184bb16a1008e00480010b46086c02e80bd08b60cd41a04009817a010c7a9837b0002017475180171dde008c041806d0052169406081f900fe002466a805b004e002c05780571bd23a6476090c506121442041c05d0b56020c7a980bd00860dec1be838c80473d4c02e8017017a000406280cd0802132401140cd9ea6031402e85aa810702f4000805d1f82020a062c05d002e02f42d280c10b06132466a813b015e0d02060c0bd0b460cda05ec00102a60d82050cdb50c2a371a04dc8ff12e22bac53790171fc64302044c00d000d020e00b8009000e0314090810b07660452021c0430bf201742d4856916a2022404184b50c4102261f483f08107000402185f916a213bc26d80830b52009c2d18ea30c2a086c03984610e66144428980e28107010c2d480830bf2168c02e83d521fa12641ed801d05aa3ebc05084490ab9020e02185f909ea2d42021c05d017a0004041806d0085020e02e80170106022403980f88107002475185670c06017400b809b0182020a04dc0d70136033407f40d780ba005c2fb8b330d5a1ae40f080e081830cdc0ad40bd89923d4a042c073010a022400540af8002017400b833719aa002c0448085006f03ac01b4085841a056c04140439d46001c021808504223b9a042cea30acd010e003805d002e20dc7518ee7000e010c03983450109010e05e8042810b3b7404d407d9bae320413d8dde80bb16742cc80071d460172011ccd5043606a419b8340801b0174751807d015e00340048fa90e2a1bac011803d010a3c7c097408588fa0172011c00d00ba11f402e8f4d083e02bc03e80091f521c543758445025d0036057807d00ba008c0138571010a3e247a6812f086a0a24681800d09ba335416d8ef4801b3d3420f84930a5610cc64a802718e6154c08e8dd9001a3d5436982692216005a057c05d0046009c1db83bd0a8902160428d0300ba11f402e8187004615c4727853d0511021601e807d1dea043c82b901b0af21be42ec906280fb017475180c080bb3b9c0a38f4f0c0615a40118571010a01f47a9862100ba054c0ea84cd062616ac87d82e880fb00247a78603010a1d6c2018ee719aa04d431a80d70b2e3fe4057807c826b3d3c66a8603010a1d6c2018ee7006e165c7fc80ff015f0afc14b81c11fe207fc11c40859e9e3b9c0118085015e00247a98363026a1af478c825b062504d635880bd99aa3b72057c0851dce0b0c66a8ff88047120c7a78023225a00f2011c483004634142cf80171dce04d47ca8cd50e2e008435b808505be0d7408890328047120c7a786030c42120c7a78f270a0a02bc7e08023090a02f2057c4830a3e3c9c057859f002e3b9c09a800908423e5438687171d061adc66a8e890a1104d624181548183000409a820f018105567738147842600040484085810a040a004c3311da1001e003800880af001c02b4089800e0222075c00701d5016e003805a8283001c2924017800e005a09ac00720f904be00390228247001c6514121800e1eaa08ac0070f65042e00387e88207001c5384101800e274207fc0071479035e003893481a3001c4b940c5800e1e5204dc0071455020e00389568087001c4764037800e2402017d0970079006e16585ea800f006c003860d0105006e01b80c4802700b400d802f0085001e30680071e9e006400380370741001e01b812f000e0d7c09180130e6a1abc1f2835d0c66272c2868edd14d5001e097809b08fa05c4003409b825e228401bc03706b600dc1af80d6808b145c01e4037806e15c4022863301a100de2b88735002600dc241809a81a33a8c35780d11e2a18ac76b8b8b1fd229ca068c35d0ae2034476b81210c1a3354009873506e63bd2064c62f170d02b62d18b748013266c57386350011029e1638fd680ef01dc01340a3877616a401340418082137a050c01d003e))) (q (q (ReplayFast.packedGroup 6 0x641f84013803605c400680a50832001c00d830117fe00ac0128bec8023001c009801b001a02940508017060210542e583d51e2635fc5dd844117fe0004289817717da0d746b881a3214208e41368ba31836053c61282a1007d003605280a100ee01bc05280a1002e001c180800d098212ec7a38ec5003601740b18d6500520664000828e801b0294050807100de02940508017000e0c0400e808f005e04dc0a180111abe00340948fa11bca006c012c0010a25004601580a50142005c0038301004a113c2248031097a04ac0948011005a026c68d8d1f220e1fea018c06f014a028403c8132805b001c04880a5097a04ac008809b005a069a017c02b00de02940508017000e02441808065004a112403c8db70266335c25e812b015236ec04d85210a0e059c6bd802d86ba011200ec0070602029400e84bd1ac200ac6d3401d8036001c6b983011c7601bc05280a1002e38f4223802b1b6a00b47188275005e00747268143001900be0528007060202840d880db00de005c0a180a3023611ec0bf805f000e0c04220835f06ba027432580d9052a0a8c1368e1c805b001c180802b1b6a0294050840f02863462015c0a5000e02cc769401d800e0c0464c808f1935006600380cf0b6202aa003c021014a007401184c10036000c7ec8073000e005c045809f21ee00bc09681cd00560134016835d081e12c400c402b8016008c0018095005602d41ae83ac805b00740528007000601341ae802c805f022c00e80a5000e008c87b809f002e01cc7ec84bd0982006c00180f317ae12640a7800d00ca017404c8143015200bc2908c2e805b12c4854401d804602940508069000600740564029808600da00ec029003600ec0348049003a132c0a7401d805211041af835d00060e1400d821b009201cc052804b044a08ec00e802d0062025c0448f470186006402a84b1080a254c1b780570a19012e001801b04360124039800b070a00a40a784b11c42378c14c803f192e068c035404988320292014c01700e600840118069009a000c025826302e602dc113800b009213245e2802880970134052811b0095013608d81e901322e5c66b40498092391c0268051052620b205bc16702e60da4019c033021a019a00cc019184900ae005802b080a02d600580df01ba1624818403585ee00d47a040af80060172056c05d0c5e18b447c400789fe001a055c253000d029e4908006814b3ef400340a189f6001a04fc4f9000d025e3088006812317fc003408b8bfa001a044ce91018d021e2d38006810b18bc02e402780fa0234013407b87e2005c76240798b96103c0038611006901b603e808b01a901a67f5800680cb001c26e86150142135c0478db280a71acc347805300c7008403b405d800e168c46c893b000e018c41585a9002e2494039808d00fa0172031c00700e60d741af88ef01ce0b0c16b86b30e26005c492828d1f2a02342d0893e80bb01e411f88ef06b6039a02dc5a1000d016602c800700ce18bc2d1804e80b3001c07280d500b2075c04f89f9124a059c10882df0b3a1acc0438b5a807b001c27c85fd00ba00f40b04059861a001a025c419009501566f38de5011e2ffa025c07717750116036849701f6136a021c52100b900de00385fd0a3e148426d8f8d0089003e0878065001d00a60398c251bc6093c7104025893e001a011c59d000d00862d480068037168c003400d8146345a003c00d000e008a00bc021002e022200cce2d011e38ba00bc0171efa006c0108043002e3f747c18025003200a42be90bb01fa37c40964029a1b6025a00cc1ef002f005c0218021004a39c400c801b091e15fc2c184ad12b2015200bc019006e00a402180210036005c8078096802f123c2c285e7095a012c01080590002010c00d833b09ee166411d900f0b0a177c00b801900520e4403d8567010a016a02cc0210b32005c00c804300360f3c27b833b000201a411d80730ace01dc0428bfe80ab335419d81e9028236cc6da808f1ce62fb201bc04300420092014c02906ba00a400d80f319a63a7434380cb0b82045c1e98063092a11a2014c5990042006c0018b810d0e0cec065823d070a00dc091802880871694044802181ee006e00d85a30122006e053801b000635ba00dc48f011205bc05280210aaa182c00d855900aa010c02c8488808700842ec80a5020e0c0404480010c16123c2aa801b05b21acc389855902de0edc0218059982a0162021c2c90af50086044816f076e029408380010602000c05580431016008445b40ab814e000c50740598226016400080b5085e0f0c19440a7811213d43058feb08fa16a410a40a58f420222051cbbb011e346204dc05d0089025e0f4833b014a12ac09940378b4600da048c0190045001e00c8006804f0ff4013408f87ee009a041c3f9004d01d603a802680ff0fec013407d89ca009a036c505070d00f6295803c80bb124c01e405b8272421202ac05900a9015e039813e80a701cc12c404f81d22d52021c541024900e62a08052805701cc015402980e6166a012c0030291008e0018f4e804318bc46340098c5e1432001c0090046000c2d480270b460084004805d1d460c04014808f06ba0d7c012828f01ea0b0c35987130086265449882b30071010e7ca899701da24ca014c6350041000e010805d1d46005c02b80430052) (ReplayFast.packedGroup 5 0x1405780030036267c0278ae90126043c15980530029003e00d862f11f50016317801b0a1a00ec10d8005003200346fa4007802e004c033862f002e00440098027001e019c1af80071316018c01c4027802e000c4924019804201f2009c0110042023403e83c88023004431780af0006006c83480170006008c010801913f2286c0468557004e01f42368017000627e48768012804f005c0108003003227e4046801112a201dc7f78bd902090066317801080270d7c42540118042004400d89ca8023005c4658067011a00041aa857b0e2a1b6c03b8026801f005c02c400983b2003a003c01701d100160088587005e000401080050162006c10d807d0012001c0a5807f010633bc6f7801705ed001e000802f000a008400d807d0012161c058821b0e6600340198019000e30040d0861f08c2301a004c009006e005c0204009802e0fd426f4005804200bc0028733001a01dc2c380b1007900160178733001a161c058803d00ea000400d821b011600342e18005007e006400980090b12023c6aa8e13026200d46804009843600246f9400580be00bc000801b0436003401685c50b8e161c30f80051be614341b680d30d0a08a40188e14800b017c00685870b1200c470b84611bfe00146d4403f801a161c7218ded0b1238ac7088ebd1f72387a01ecc350b1200c4609403b8c5e005c0334037802e233a01ac017006900c600380bf07b900be2e1802f002e00c2019cbf90b12300a018c021003612243178ae500ce023403e8a4902b900be31788fe805b0b84008400f80e6003a015c073023100a6039811e804b01cc52b401f80e6202a00ec0731db9001e178800680330bb4003401580e60b7a009c2ef000d004619a8006801b223c003400b80223a8c006808504ee006c10d80111d460034005811b056603c46734011801a002c13b811b03d2000c00d821b010a0044667820d141d004613b81b903d209dc10d8ccf000618bc452400d80e6019c005811b0022004c006820d05be1ad4320802100ee01b40ac8811011a006c229400d800e004c0f4811b0016019c5cb800d11f1004e039811b0016019c00882770026005403e801b0a1a0e4c408401580e6016c04388fd0a1a0f0447d40138236002c0338011041a008403982df0d6a1bdc033807d1d0e00f2008c0071196008403b807d111e0532006c4e1111e3382005c033000604f2003c00300d2008c00680a50142001c00d80110026130425b84bb0176029c00e80250032001c18082e100f60fc400f839b0102309c5e98c2f1776011c03081bb01de049c330801503e207cc0058fb918310096003830117fe0064285401d82c6)) (q (ReplayFast.packedGroup 3 0x2c0468001002201f4087835f06ba00341618024801b0014008801f12bd002e0028b870c5e001a004c01716b500060008005000e000c01180c88003005c002802300b202340088263001600ac00088c0800f008c003800d00420022006c017000a0044003800d0422019c1ae8a6d003a1acc3898021011a3fbc1af896e801b008c00288fc8013005c033808d000a004447e802910dd001e002802315c50016002835f002e0024033800f000e004400d886d0222046c00c802100ee00340a640098036000c0048005000e0d7c31788aa8013005c0bf8059001e004400c80630011003e003800f015d001600b80070022) (ReplayFast.packedGroup 0 0x10801b0046001c0028001000618bc00440018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23760 : (runProg 6 (evenMask 217) (s23760,get4 s23760 0) p23760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h94 h96 h104 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s23760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4667,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5393 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1847 116),Z6797,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z3055 121),(R (R Z7587 u88 88) u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z5008,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),Z5530,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6952,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3489⟩,⟨⟨(R u65 Z430 65),(R (R Z5125 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨Z2285,Z7103,Z2285,Z2285⟩,Z3739⟩,⟨⟨Z653,Z5269,Z653,Z653⟩,⟨Z1598,Z5849,Z1598,Z1598⟩,⟨Z2596,Z7303,Z2596,Z2596⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4911 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z5417 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,(R Z6835 u88 88),Z1879,Z1879⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7688 u88 88),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z288,Z5038,Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5587 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7037,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3533⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5151 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1405,Z5700,Z1405,Z1405⟩,⟨Z2404,Z7137,Z2404,Z2404⟩,Z3808⟩,⟨⟨(R u94 Z690 94),Z5305,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1672 1),(R Z6720 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2700 116),Z7407,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4945 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z5447,Z971,Z971⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,⟨Z3337,(R Z7765 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z325 71),(R Z5068 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5609 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2224 107),Z7058,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3610⟩,⟨⟨(R u12 Z556 12),(R Z5188 u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1461,Z5762,Z1461,Z1461⟩,⟨Z2451,Z7192,Z2451,Z2451⟩,Z3868⟩,⟨⟨(R u71 Z736 71),(R (R Z5340 u90 90) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z6742,Z1734,Z1734⟩,⟨(R (R Z2771 u119 119) u125 125),Z7464,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z4419⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5508,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6919,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3424⟩,⟨⟨(R u71 Z361 71),(R Z5101 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5637 u96 96),Z1341,Z1341⟩,⟨(R u12 Z2255 12),Z7078,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3665⟩,⟨⟨Z605,Z5234,Z605,Z605⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z5788,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u121 Z2541 121),Z7250,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u12 Z775 12),(R Z5359 u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1787 u43 43),Z6769,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2956 121),(R Z7518 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4687,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z5398 u90 90),Z859,Z859⟩,⟨Z1853,(R Z6805 u119 119),Z1853,Z1853⟩,⟨(R u121 Z3059 121),Z7591,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5544,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2078 104),(R Z6958 u119 119),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3505⟩,⟨⟨(R u12 Z441 12),(R Z5130 u84 84),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1392,Z5681,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z7114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3757⟩,⟨⟨(R Z673 u30 30),Z5275,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1603 u96 96),Z5858,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2632,Z7316,Z2632,Z2632⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4919 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5426,Z938,Z938⟩,⟨Z1897,Z6841,Z1897,Z1897⟩,⟨(R (R Z3263 u119 119) u125 125),(R (R Z7696 u88 88) u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z296,Z5045,Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5592 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z7043,Z2166,Z2166⟩,Z3547⟩,⟨⟨(R u107 Z535 107),(R Z5166 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1409,Z5716,Z1409,Z1409⟩,⟨(R Z2427 u43 43),Z7149,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3824⟩,⟨⟨Z705,(R (R Z5314 u90 90) u96 96),Z705,Z705⟩,⟨(R u65 Z1695 65),Z6727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7419,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4950 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z5469,Z976,Z976⟩,⟨(R u104 Z1951 104),Z6892,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3357⟩,⟨⟨(R u71 Z329 71),(R (R Z5073 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z5613 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2230 107),Z7062,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3620⟩,⟨⟨(R u12 Z560 12),(R Z5200 u90 90),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u94 Z1474 94),Z5769,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u64 Z2473 64),Z7198,(R u64 Z2473 64),(R u64 Z2473 64)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5345 u90 90) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z6748,Z1746,Z1746⟩,⟨(R Z2848 u56 56),Z7471,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4983 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R Z5514 u96 96),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z6926,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3433⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5108 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1369,(R Z5642 u96 96),Z1369,Z1369⟩,⟨Z2259,Z7085,Z2259,Z2259⟩,Z3674⟩,⟨⟨Z621,(R Z5239 u96 96),Z621,Z621⟩,⟨Z1560,Z5823,Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z7268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5371 u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1791 u43 43),Z6780,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2963 121),Z7525,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4706,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R Z5404 u90 90),Z879,Z879⟩,⟨(R u104 Z1857 104),Z6812,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 Z3105 116),Z7601,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5019,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1119 94),Z5566,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2115 121),Z6978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3515⟩,⟨⟨Z459,(R Z5134 u84 84),Z459,Z459⟩,⟨Z1396,Z5687,Z1396,Z1396⟩,⟨Z2332,(R Z7124 u88 88),Z2332,Z2332⟩,Z3778⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5290,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,Z5868,Z1614,Z1614⟩,⟨(R u116 Z2647 116),(R Z7349 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4927,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R Z5433 u96 96),Z954,Z954⟩,⟨Z1905,(R Z6847 u119 119),Z1905,Z1905⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7741,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z306 7),Z5052,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5597 u96 96),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7049,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3566⟩,⟨⟨(R u12 Z548 12),(R Z5172 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1413 12),Z5739,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u107 Z2433 107),Z7159,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3841⟩,⟨⟨(R u7 Z714 7),(R Z5325 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z6733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7444,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4962,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,Z5487,Z984,Z984⟩,⟨(R (R Z1975 u110 110) u118 118),Z6897,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3378⟩,⟨⟨(R u71 Z333 71),(R (R Z5080 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5626 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2236 107),Z7069,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3645⟩,⟨⟨(R u12 Z564 12),(R Z5207 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u94 Z1479 94),Z5775,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u104 Z2498 104),Z7211,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z5350 u90 90) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z6753 u88 88),Z1757,Z1757⟩,⟨(R u57 Z2939 57),(R Z7490 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4987 u96 96),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1073,(R Z5519 u96 96),Z1073,Z1073⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6934,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),(R (R Z5115 u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5648 u96 96),Z1375,Z1375⟩,⟨(R u107 Z2269 107),Z7091,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3708⟩,⟨⟨Z641,(R Z5243 u96 96),Z641,Z641⟩,⟨Z1574,Z5831,Z1574,Z1574⟩,⟨Z2560,Z7287,Z2560,Z2560⟩,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5376 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z6785,Z1814,Z1814⟩,⟨(R u57 Z3022 57),Z7543,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5410 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),Z6819,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3211,(R Z7633 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z267,Z5034,Z267,Z267⟩,⟨(R u7 Z1135 7),Z5576,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6993,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3525⟩,⟨⟨(R Z488 u76 76),(R Z5142 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u12 Z1400 12),Z5692,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7130,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3787⟩,⟨⟨Z683,Z5296,Z683,Z683⟩,⟨(R Z1627 u30 30),Z6716,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7384,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4937 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5438 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z6884,Z1920,Z1920⟩,⟨Z3319,Z7750,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R Z5061 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5603 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2219 107),Z7054,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3572⟩,⟨⟨(R u12 Z552 12),(R Z5181 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5748,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2439 107),Z7184,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3862⟩,⟨⟨(R u7 Z722 7),(R Z5330 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R Z6737 u88 88),Z1723,Z1723⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7449,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,Z4394⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4969,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z996 u52 52),Z5498,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1993 7),Z6905,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385⟩,⟨⟨(R u7 Z337 7),(R (R Z5087 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5632 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u107 Z2240 107),Z7073,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3653⟩,⟨⟨(R u12 Z572 12),Z5221,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1499 u125 125),Z5781,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),(R Z7238 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4099⟩,⟨⟨(R u12 Z770 12),(R Z5355 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1761,Z6757,Z1761,Z1761⟩,⟨(R u57 Z2946 57),Z7508,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨Z164,Z4995,Z164,Z164⟩,⟨Z1077,Z5525,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6946,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3454⟩,⟨⟨(R u65 Z422 65),(R (R Z5120 u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨(R u107 Z2274 107),Z7097,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3715⟩,⟨⟨Z649,Z5251,Z649,Z649⟩,⟨Z1592,Z5842,Z1592,Z1592⟩,⟨(R (R Z2585 u54 54) u58 58),Z7295,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5381 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6793,Z1827,Z1827⟩,⟨(R u121 Z3045 121),Z7568,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5395 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6799,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7588,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z5010,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5531,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6953,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3498⟩,⟨⟨(R u65 Z431 65),(R (R Z5126 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨(R Z2294 u76 76),(R Z7106 u119 119),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3741⟩,⟨⟨Z654,Z5270,Z654,Z654⟩,⟨(R Z1600 u96 96),Z5852,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u116 Z2602 116),(R Z7306 u119 119),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4913 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5418 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R (R Z6838 u88 88) u119 119),Z1893,Z1893⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7689 u88 88),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z291,Z5040,Z291,Z291⟩,⟨(R u7 Z1145 7),(R Z5588 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7038,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3534⟩,⟨⟨Z493,(R Z5155 u84 84),Z493,Z493⟩,⟨(R u12 Z1406 12),Z5701,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2423 u43 43),Z7141,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3809⟩,⟨⟨(R u94 Z692 94),Z5308,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1689 65),Z6721,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7412 u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4946 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,Z5452,Z972,Z972⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,⟨Z3341,Z7778,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z326 71),(R Z5069 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z5610 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2225 107),Z7059,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3611⟩,⟨⟨(R u12 Z557 12),(R Z5192 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5766,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z7193,Z2454,Z2454⟩,Z3875⟩,⟨⟨(R u71 Z739 71),(R (R Z5341 u90 90) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,Z6744,Z1740,Z1740⟩,⟨Z2836,Z7465,Z2836,Z2836⟩,Z4420⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4979 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5509 u96 96),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6920,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3425⟩,⟨⟨(R u71 Z362 71),(R (R Z5102 u84 84) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5638 u96 96),Z1358,Z1358⟩,⟨Z2256,Z7079,Z2256,Z2256⟩,Z3666⟩,⟨⟨Z606,(R Z5235 u96 96),Z606,Z606⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7253,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u12 Z777 12),(R Z5361 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1788,Z6775,Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z7522,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4456 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4702,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5399 u90 90),Z864,Z864⟩,⟨(R u116 Z1854 116),Z6806,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7593,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1107 94),Z5549,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2083,Z6961,Z2083,Z2083⟩,Z3506⟩,⟨⟨(R u12 Z452 12),(R Z5131 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1393,Z5683,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7118 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5276,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1604 u96 96),Z5859,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2635 u52 52),Z7322,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4920 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5429,Z940,Z940⟩,⟨Z1899,Z6842,Z1899,Z1899⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7701 u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z297,Z5046,Z297,Z297⟩,⟨(R u71 Z1167 71),(R Z5593 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z7044,Z2177,Z2177⟩,Z3550⟩,⟨⟨(R u107 Z538 107),(R Z5167 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u12 Z1410 12),Z5730,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u107 Z2428 107),(R Z7151 u119 119),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3825⟩,⟨⟨(R u7 Z707 7),(R Z5317 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z6730 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7430,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4951 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,Z5471,Z978,Z978⟩,⟨(R u104 Z1954 104),Z6893,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3372⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z5615 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2232 107),Z7064,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3641⟩,⟨⟨(R u12 Z561 12),(R Z5201 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u94 Z1475 94),Z5770,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u104 Z2485 104),Z7203,(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z5346 u90 90) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z6749,Z1749,Z1749⟩,⟨(R Z2849 u56 56),Z7475,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4984 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R Z5515 u96 96),Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6928,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3434⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5111 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1370,(R Z5643 u96 96),Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z7086,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3677⟩,⟨⟨Z625,(R Z5240 u96 96),Z625,Z625⟩,⟨Z1562,Z5826,Z1562,Z1562⟩,⟨(R u121 Z2550 121),Z7269,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z808 u96 96),(R Z5372 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u107 Z1799 107),(R Z6782 u88 88),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7530 u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4467 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5406 u90 90),Z882,Z882⟩,⟨(R u116 Z1858 116),Z6814,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z3106 116),Z7608,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5020,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5567,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6982 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3519⟩,⟨⟨Z473,(R Z5136 u84 84),Z473,Z473⟩,⟨(R u12 Z1397 12),Z5688,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2334,(R (R Z7127 u88 88) u119 119),Z2334,Z2334⟩,Z3780⟩,⟨⟨Z679,Z5291,Z679,Z679⟩,⟨(R u64 Z1615 64),Z5871,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2649 116),Z7355,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4931,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,(R Z5435 u96 96),Z956,Z956⟩,⟨Z1911,Z6859,Z1911,Z1911⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7744,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z317 7),Z5053,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5598 u96 96),Z1193,Z1193⟩,⟨(R (R Z2188 u110 110) u122 122),Z7050,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3568⟩,⟨⟨(R u12 Z549 12),(R Z5173 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1414 12),Z5741,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u107 Z2434 107),(R Z7162 u119 119),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3854⟩,⟨⟨(R u7 Z716 7),(R Z5326 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7445,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4964,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z987,Z5492,Z987,Z987⟩,⟨Z1977,Z6898,Z1977,Z1977⟩,Z3380⟩,⟨⟨Z334,(R (R Z5081 u84 84) u90 90),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5627 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2237 107),Z7070,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3647⟩,⟨⟨(R u12 Z565 12),Z5208,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u94 Z1481 94),Z5777,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7217,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4074⟩,⟨⟨Z758,(R (R Z5351 u90 90) u96 96),Z758,Z758⟩,⟨Z1758,Z6754,Z1758,Z1758⟩,⟨(R u57 Z2940 57),Z7491,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4989 u96 96),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1074,(R Z5520 u96 96),Z1074,Z1074⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6936,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5116 u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R Z5649 u96 96),Z1378,Z1378⟩,⟨(R u107 Z2270 107),Z7092,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3710⟩,⟨⟨Z644,(R Z5245 u96 96),Z644,Z644⟩,⟨Z1579,Z5837,Z1579,Z1579⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7289 u119 119),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5377 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6786,Z1818,Z1818⟩,⟨(R u57 Z3029 57),Z7548,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4904 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5411 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6829 u88 88),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u64 Z3219 64),(R Z7639 u88 88),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z268,Z5035,Z268,Z268⟩,⟨(R u7 Z1137 7),Z5579,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6994,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3527⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5146 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u12 Z1402 12),Z5696,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7131,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3801⟩,⟨⟨(R u94 Z684 94),Z5297,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1659,Z6717,Z1659,Z1659⟩,⟨(R u116 Z2694 116),Z7398,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4939 u90 90) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5439 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,Z6885,Z1921,Z1921⟩,⟨Z3322,Z7751,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z321 71),(R Z5063 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R Z5604 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2220 107),Z7055,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3589⟩,⟨⟨(R u12 Z553 12),(R Z5182 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5749,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u107 Z2440 107),(R Z7187 u119 119),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3863⟩,⟨⟨(R u7 Z723 7),(R Z5333 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6738,Z1724,Z1724⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7450,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4971,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5501,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6906 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3386⟩,⟨⟨(R u7 Z339 7),(R Z5088 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1312 u58 58),(R Z5633 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u107 Z2241 107),Z7074,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3658⟩,⟨⟨Z599,(R Z5222 u96 96),Z599,Z599⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5782,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2518 57),(R Z7244 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z5356 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,Z6760,Z1762,Z1762⟩,⟨(R u57 Z2947 57),(R Z7512 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4996,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z5526,Z1079,Z1079⟩,⟨(R u104 Z2069 104),Z6947,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3455⟩,⟨⟨(R u65 Z424 65),(R (R Z5121 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5664,Z1385,Z1385⟩,⟨(R u107 Z2276 107),Z7099,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3733⟩,⟨⟨Z650,Z5256,Z650,Z650⟩,⟨Z1594,Z5845,Z1594,Z1594⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7297,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5390 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z6794,Z1833,Z1833⟩,⟨(R u121 Z3046 121),(R Z7578 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5396 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1851 104),Z6802,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3057 121),Z7589,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z194,Z5011,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),Z5535,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6955,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3501⟩,⟨⟨Z436,(R Z5127 u84 84),Z436,Z436⟩,⟨Z1390,Z5671,Z1390,Z1390⟩,⟨Z2295,Z7110,Z2295,Z2295⟩,Z3754⟩,⟨⟨Z657,Z5271,Z657,Z657⟩,⟨(R Z1601 u96 96),Z5855,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7310,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4914 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5424,Z917,Z917⟩,⟨Z1894,Z6839,Z1894,Z1894⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7690 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z294,Z5041,Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5590 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7040,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3545⟩,⟨⟨(R u12 Z499 12),(R Z5156 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1407,Z5703,Z1407,Z1407⟩,⟨(R Z2424 u43 43),Z7146,(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3822⟩,⟨⟨(R u94 Z695 94),Z5309,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1692 65),Z6723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7413,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4947 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z5460,Z973,Z973⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6890 u88 88),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3351⟩,⟨⟨(R u71 Z327 71),(R Z5071 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R Z5611 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2226 107),Z7060,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3613⟩,⟨⟨(R u12 Z558 12),(R (R Z5195 u90 90) u96 96),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5767,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,Z7194,Z2461,Z2461⟩,Z3881⟩,⟨⟨(R u71 Z740 71),(R (R Z5342 u90 90) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z6745,Z1743,Z1743⟩,⟨Z2842,(R Z7467 u119 119),Z2842,Z2842⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4980 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z5511 u96 96),Z1053,Z1053⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6922,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3427⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5103 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1363,(R Z5639 u96 96),Z1363,Z1363⟩,⟨(R u12 Z2257 12),(R Z7081 u119 119),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3668⟩,⟨⟨Z609,(R Z5236 u96 96),Z609,Z609⟩,⟨Z1554,Z5821,Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z7254,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5362 u90 90),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1789 u43 43),(R Z6778 u119 119),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2961 121),Z7523,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4703,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R Z5401 u90 90),Z875,Z875⟩,⟨(R u104 Z1855 104),(R Z6807 u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3071,Z7594,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5016,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5550,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3509⟩,⟨⟨(R u12 Z453 12),(R Z5132 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1394,Z5685,Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7120 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3775⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5285,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1605,Z5862,Z1605,Z1605⟩,⟨(R u116 Z2642 116),Z7337,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4921 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z5430,Z942,Z942⟩,⟨Z1902,Z6844,Z1902,Z1902⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7733,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z298,Z5047,Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z5594 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7046,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3563⟩,⟨⟨(R Z540 u76 76),(R Z5170 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u12 Z1411 12),Z5736,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2430,Z7154,Z2430,Z2430⟩,Z3830⟩,⟨⟨(R u7 Z710 7),(R Z5319 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R Z7434 u88 88),Z2719,Z2719⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4953 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,Z5482,Z981,Z981⟩,⟨Z1957,Z6894,Z1957,Z1957⟩,Z3373⟩,⟨⟨(R u71 Z331 71),(R (R Z5076 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5616 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2233 107),(R Z7067 u119 119),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3642⟩,⟨⟨(R u12 Z562 12),(R Z5204 u90 90),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u94 Z1476 94),Z5772,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2487,(R Z7204 u88 88),Z2487,Z2487⟩,Z4065⟩,⟨⟨(R u71 Z748 71),(R (R Z5347 u90 90) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z6750,Z1752,Z1752⟩,⟨(R Z2850 u56 56),(R Z7485 u119 119),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4985 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R Z5516 u96 96),Z1070,Z1070⟩,⟨(R u104 Z2057 104),(R Z6931 u119 119),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3437⟩,⟨⟨Z387,(R Z5113 u84 84),Z387,Z387⟩,⟨Z1372,(R Z5645 u96 96),Z1372,Z1372⟩,⟨(R u12 Z2261 12),Z7087,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3679⟩,⟨⟨Z632,(R Z5241 u96 96),Z632,Z632⟩,⟨Z1563,Z5827,Z1563,Z1563⟩,⟨(R u121 Z2551 121),Z7274,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5374 u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u107 Z1805 107),Z6783,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z3019 57),Z7535,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R Z5407 u90 90),Z887,Z887⟩,⟨Z1859,(R Z6817 u119 119),Z1859,Z1859⟩,⟨(R u116 Z3117 116),Z7614,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5029,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5570,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6988 u88 88),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3522⟩,⟨⟨Z484,(R Z5137 u84 84),Z484,Z484⟩,⟨Z1398,Z5689,Z1398,Z1398⟩,⟨Z2336,Z7128,Z2336,Z2336⟩,Z3782⟩,⟨⟨Z680,Z5292,Z680,Z680⟩,⟨(R u64 Z1616 64),Z6713,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2655,Z7366,Z2655,Z2655⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4933,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5436 u96 96),Z961,Z961⟩,⟨Z1914,Z6865,Z1914,Z1914⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7747 u119 119),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z318 71),Z5056,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1194,(R Z5601 u96 96),Z1194,Z1194⟩,⟨(R u107 Z2216 107),(R Z7052 u119 119),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3569⟩,⟨⟨(R u12 Z550 12),(R Z5176 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5743,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2437,Z7167,Z2437,Z2437⟩,Z3859⟩,⟨⟨(R u7 Z719 7),(R (R Z5327 u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z7446,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4966 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u52 52),Z5493,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u7 Z1990 7),(R Z6900 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382⟩,⟨⟨(R u7 Z335 7),(R (R Z5082 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),(R Z5630 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2238 107),(R Z7071 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3649⟩,⟨⟨(R u12 Z566 12),(R Z5209 u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1484,Z5778,Z1484,Z1484⟩,⟨Z2507,Z7223,Z2507,Z2507⟩,Z4084⟩,⟨⟨(R u12 Z759 12),(R Z5352 u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1759,Z6755,Z1759,Z1759⟩,⟨(R u57 Z2941 57),Z7502,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4444 u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4990 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1075,Z5522,Z1075,Z1075⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6940,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5117 u84 84) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z5652 u96 96),Z1379,Z1379⟩,⟨(R u107 Z2271 107),Z7095,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3712⟩,⟨⟨Z646,(R Z5246 u96 96),Z646,Z646⟩,⟨Z1590,Z5838,Z1590,Z1590⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7293,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5378 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z6789,Z1820,Z1820⟩,⟨(R u57 Z3031 57),(R Z7563 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4905 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5413 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1864 116),(R Z6832 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u64 Z3221 64),Z7645,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z269,Z5036,Z269,Z269⟩,⟨(R u7 Z1139 7),Z5580,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6997,Z2136,Z2136⟩,Z3530⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5149 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1403,Z5697,Z1403,Z1403⟩,⟨(R (R Z2346 u110 110) u125 125),Z7133,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3805⟩,⟨⟨(R u94 Z686 94),Z5301,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1663 1),Z6718,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7400 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4940 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5441 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,Z6886,Z1922,Z1922⟩,⟨Z3326,(R Z7753 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),(R Z5065 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5606 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2222 107),Z7056,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3593⟩,⟨⟨(R u12 Z554 12),(R Z5185 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5752,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2444 107),Z7188,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3864⟩,⟨⟨(R u7 Z725 7),(R Z5338 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z6740,Z1726,Z1726⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7457,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,Z4408⟩⟩,⟨⟨⟨Z88,Z4972,Z88,Z88⟩,⟨Z1032,Z5502,Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6913,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3388⟩,⟨⟨(R u7 Z340 7),(R (R Z5089 u84 84) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5634 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z7075,Z2242,Z2242⟩,Z3661⟩,⟨⟨Z602,Z5228,Z602,Z602⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5784,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2535 121),Z7248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4123 u84 84)⟩,⟨⟨Z773,(R Z5357 u90 90),Z773,Z773⟩,⟨Z1764,(R Z6763 u119 119),Z1764,Z1764⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7514 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5000,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,Z5527,Z1082,Z1082⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6949,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3456⟩,⟨⟨(R u65 Z427 65),(R (R Z5122 u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z5665,Z1386,Z1386⟩,⟨Z2280,Z7100,Z2280,Z2280⟩,Z3737⟩,⟨⟨Z651,Z5266,Z651,Z651⟩,⟨Z1595,Z5846,Z1595,Z1595⟩,⟨(R u116 Z2589 116),Z7298,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5391 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6795 u88 88),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7582 u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4671,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5397 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1852 116),Z6803,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7590,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5013,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5543,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6956,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3503⟩,⟨⟨Z440,(R Z5128 u84 84),Z440,Z440⟩,⟨Z1391,Z5680,Z1391,Z1391⟩,⟨Z2310,Z7112,Z2310,Z2310⟩,Z3756⟩,⟨⟨Z663,Z5273,Z663,Z663⟩,⟨(R Z1602 u96 96),Z5856,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2613,Z7314,Z2613,Z2613⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4915 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5425,Z926,Z926⟩,⟨Z1895,Z6840,Z1895,Z1895⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7691 u88 88),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z295,Z5043,Z295,Z295⟩,⟨(R u7 Z1148 7),(R Z5591 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z7041,Z2164,Z2164⟩,Z3546⟩,⟨⟨(R Z519 u43 43),(R Z5165 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u12 Z1408 12),Z5707,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2425,Z7148,Z2425,Z2425⟩,Z3823⟩,⟨⟨(R Z700 u110 110),Z5312,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z6724,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2706 116),Z7415,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4948 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z975,Z5466,Z975,Z975⟩,⟨(R (R Z1949 u46 46) u54 54),Z6891,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3353⟩,⟨⟨(R u71 Z328 71),(R Z5072 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z5612 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2228 107),Z7061,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3615⟩,⟨⟨(R u12 Z559 12),(R Z5198 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5768,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),Z7195,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z4055⟩,⟨⟨(R u71 Z742 71),(R (R Z5344 u90 90) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z6747 u119 119),Z1744,Z1744⟩,⟨Z2843,Z7470,Z2843,Z2843⟩,(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4981 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R Z5513 u96 96),Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z6925,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430⟩,⟨⟨(R u71 Z365 71),(R Z5107 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1368,(R Z5641 u96 96),Z1368,Z1368⟩,⟨(R u12 Z2258 12),(R Z7084 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3670⟩,⟨⟨Z620,(R Z5237 u96 96),Z620,Z620⟩,⟨Z1557,Z5822,Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z7265,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R Z806 u76 76),(R Z5369 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1790 u43 43),Z6779,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2962 121),Z7524,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4704,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R Z5402 u90 90),Z877,Z877⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6808,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7596 u119 119),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5017,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1110 94),Z5565,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6976,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3512⟩,⟨⟨(R u12 Z456 12),(R Z5133 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1395,Z5686,Z1395,Z1395⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7121 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3776⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5287,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1611,Z5864,Z1611,Z1611⟩,⟨(R u116 Z2643 116),Z7339,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4924 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5432 u96 96),Z943,Z943⟩,⟨Z1903,Z6845,Z1903,Z1903⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7734,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z304 7),Z5049,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5596 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7047,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3564⟩,⟨⟨(R u12 Z547 12),(R Z5171 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1412,Z5737,Z1412,Z1412⟩,⟨(R u107 Z2432 107),Z7155,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R Z5320 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z7440 u88 88),Z2735,Z2735⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4956,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5486,Z982,Z982⟩,⟨(R u104 Z1963 104),Z6895,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3375⟩,⟨⟨(R u71 Z332 71),(R (R Z5078 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5625 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2235 107),Z7068,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3644⟩,⟨⟨(R u12 Z563 12),(R Z5206 u90 90),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u94 Z1478 94),Z5773,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u104 Z2489 104),Z7205,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4068⟩,⟨⟨(R u71 Z749 71),(R (R Z5348 u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6751,Z1755,Z1755⟩,⟨Z2851,Z7489,Z2851,Z2851⟩,(R Z4441 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4986 u96 96),Z141,Z141⟩,⟨Z1072,(R Z5517 u96 96),Z1072,Z1072⟩,⟨(R u104 Z2058 104),Z6932,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3439⟩,⟨⟨(R u1 Z389 1),(R Z5114 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z5646 u96 96),Z1373,Z1373⟩,⟨(R u12 Z2262 12),Z7088,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3707⟩,⟨⟨Z635,(R Z5242 u96 96),Z635,Z635⟩,⟨Z1566,Z5830,Z1566,Z1566⟩,⟨Z2556,Z7275,Z2556,Z2556⟩,(R Z4158 u84 84)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5375 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u107 Z1808 107),Z6784,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z3020 57),Z7539,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4731,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R Z5408 u90 90),Z909,Z909⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6818 u88 88),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7627,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z247,Z5030,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5571,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6992,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3524⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5138 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1399,Z5691,Z1399,Z1399⟩,⟨(R (R Z2342 u110 110) u125 125),Z7129,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3783⟩,⟨⟨(R u94 Z681 94),Z5293,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u64 Z1626 64),Z6715,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2665 u119 119),Z7379,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4936,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5437 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z6880 u119 119),Z1919,Z1919⟩,⟨Z3318,Z7748,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5060 u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R Z5602 u96 96),Z1203,Z1203⟩,⟨(R u107 Z2217 107),Z7053,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3570⟩,⟨⟨(R u12 Z551 12),(R Z5177 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5745,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2438 107),(R Z7169 u119 119),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3861⟩,⟨⟨(R u7 Z720 7),(R Z5328 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨Z2764,Z7447,Z2764,Z2764⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4967,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z994 u52 52),Z5497,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1992 7),Z6903,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384⟩,⟨⟨(R u7 Z336 7),(R (R Z5086 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5631 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u107 Z2239 107),Z7072,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3651⟩,⟨⟨(R u12 Z569 12),Z5220,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1487,Z5779,Z1487,Z1487⟩,⟨(R u57 Z2509 57),(R Z7227 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4095⟩,⟨⟨(R u12 Z764 12),(R Z5353 u90 90),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1760,Z6756,Z1760,Z1760⟩,⟨(R u57 Z2945 57),Z7505,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4992,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1076,Z5524,Z1076,Z1076⟩,⟨(R u104 Z2067 104),Z6942,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3451⟩,⟨⟨(R u65 Z421 65),(R (R Z5119 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z5656,Z1381,Z1381⟩,⟨(R u107 Z2273 107),(R Z7096 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3713⟩,⟨⟨Z647,Z5248,Z647,Z647⟩,⟨Z1591,Z5841,Z1591,Z1591⟩,⟨(R (R Z2584 u52 52) u58 58),Z7294,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5380 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z6792 u119 119),Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z7567 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4908 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5414 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z6833 u88 88),Z1871,Z1871⟩,⟨Z3231,Z7656,Z3231,Z3231⟩⟩,⟨⟨Z270,Z5037,Z270,Z270⟩,⟨(R u7 Z1141 7),Z5586,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7005,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3531⟩,⟨⟨(R Z491 u90 90),(R Z5150 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u12 Z1404 12),Z5698,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2401,Z7134,Z2401,Z2401⟩,Z3806⟩,⟨⟨Z689,Z5302,Z689,Z689⟩,⟨(R u1 Z1666 1),Z6719,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7401,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4944 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5442 u96 96),Z969,Z969⟩,⟨Z1923,Z6887,Z1923,Z1923⟩,⟨Z3328,(R Z7758 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z324 71),(R Z5066 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5607 u96 96),Z1235,Z1235⟩,⟨(R u107 Z2223 107),(R Z7057 u88 88),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3595⟩,⟨⟨(R u12 Z555 12),(R Z5186 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1447,Z5761,Z1447,Z1447⟩,⟨(R u107 Z2446 107),(R Z7191 u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3866⟩,⟨⟨(R u71 Z733 71),(R Z5339 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z6741,Z1729,Z1729⟩,⟨(R (R Z2770 u118 118) u125 125),Z7461,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5504,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6918,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3390⟩,⟨⟨(R u7 Z342 7),(R Z5094 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5636 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2253,Z7076,Z2253,Z2253⟩,Z3663⟩,⟨⟨Z603,Z5230,Z603,Z603⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5785,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2538 121),Z7249,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z774,(R Z5358 u90 90),Z774,Z774⟩,⟨Z1771,Z6764,Z1771,Z1771⟩,⟨(R u121 Z2955 121),(R Z7515 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5001,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,Z5528,Z1088,Z1088⟩,⟨(R u104 Z2071 104),Z6950,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3458⟩,⟨⟨(R u65 Z428 65),(R (R Z5123 u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,Z5666,Z1387,Z1387⟩,⟨Z2282,Z7101,Z2282,Z2282⟩,Z3738⟩,⟨⟨Z652,Z5267,Z652,Z652⟩,⟨Z1597,Z5848,Z1597,Z1597⟩,⟨(R u116 Z2590 116),Z7301,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5392 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1845 104),Z6796,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3048 121),(R Z7584 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23760 ok23760)
