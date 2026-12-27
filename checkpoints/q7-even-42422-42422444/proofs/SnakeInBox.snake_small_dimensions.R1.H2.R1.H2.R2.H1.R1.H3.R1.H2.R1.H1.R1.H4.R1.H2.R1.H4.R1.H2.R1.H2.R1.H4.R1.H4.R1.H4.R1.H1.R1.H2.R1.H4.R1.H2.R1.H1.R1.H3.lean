import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36927 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 8264843990133075312664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893198023) (lf 8265105214304626065460) (lf 13893198023) (lf 13893198023)) (node (lf 129207851638955) (lf 7674521149379438624776) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 963856091224653852) (lf 221195) (lf 221195)) (node (lf 33538661720085) (lf 8043744270026546003992) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 981884781841825846) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 7453223273088327909388) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525703317) (lf 837769595577647158) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235326147) (lf 8633913981795782049820) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 9150639015030982262860) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 738672806421889046) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 981902375571374166) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1044953874766020804) (lf 112157702848556) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9003074085041039229124) (lf 1117018059967430756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 1044926379994890278) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1908873) (lf 1116976278525018136) (lf 1908873) (lf 1908873)) (node (lf 1728595) (lf 9150593965840568942644) (lf 1728595) (lf 1728595)) (node (lf 16040943847) (lf 7674611221371986198536) (lf 16040943847) (lf 16040943847))) (node (node (lf 112159649513604) (lf 112159246352428) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968320663) (lf 8486529178191163850776) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 1116992771199991862) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 7674755338759085572108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47832446984211) (lf 1053942377423388726) (lf 47832446984211) (lf 47832446984211)) (node (lf 117111747289283) (lf 8412724189696705167388) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070927) (lf 8634085149367948017748) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 8560054944608236683286) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1026940571136852058) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 1053965465221333036) (lf 129207314784459) (lf 129207314784459)) (node (lf 108203214782563847118798886) (lf 972854493178429452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 7453367404769078444074) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 810731504870522904) (lf 4630618117) (lf 4630618117)) (node (lf 1351112876580225060) (lf 7896026202248525037592) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1744981) (lf 8412553067204515938358) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 136348770959404) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115739) (lf 1026906483658686492) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622493337) (lf 9150548933142830039098) (lf 123709622493337) (lf 123709622493337)) (node (lf 2015470) (lf 7453178241490100633620) (lf 2015470) (lf 2015470))) (node (node (lf 48929945346057) (lf 1053944576715079738) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630687948871) (lf 1008905279020367916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 8634085150467459645526) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 8781695096670051434518) (lf 3440941) (lf 3440941))) (node (node (lf 1843359) (lf 1117015861950873696) (lf 1843359) (lf 1843359)) (node (lf 1495239061920104460) (lf 8412535051706494795828) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9076870068535266164902) (lf 765703203970170918) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 936859778536783934) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 1035911484024225803) (lf 319495) (lf 319495)) (node (lf 3959840787) (lf 9150422813661565763608) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 8412670160794827784246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1026919680147488820) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 9150395794262824747036) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 1116994970223247418) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 7969885233938512265236) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 963886877818667092) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637995717) (lf 1116992771199516716) (lf 15637995717) (lf 15637995717)) (node (lf 15772442819) (lf 9150621008329054142554) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 8560199061995336056858) (lf 3162431) (lf 3162431))) (node (node (lf 11476983971) (lf 126453166243942) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 7896125296833490157620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016101) (lf 6124949611188743929864) (lf 16712016101) (lf 16712016101)) (lf 3178857)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 9150287705672744402968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714439) (lf 963869283820683316) (lf 16040714439) (lf 16040714439)) (node (lf 1062978719843958954) (lf 7453178234893030866952) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 1269899) (lf 1269899)) (node (lf 134152566751380) (lf 8634040080386325397528) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191327264458147414166) (lf 8634085132875273601078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 7453232280287582666764) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 954863185889493046) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 9150503880653881835548) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 8412679184486756958292) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7231871356900223533078) (lf 3326231) (lf 3326231))) (node (node (lf 1279055281468424212) (lf 1026938371845161046) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1044953874766020744) (lf 1008922871206674476) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9003074085041038983332) (lf 1117021358502314090) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342667) (lf 7674737338654227218470) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 58826892337187) (lf 7822230218754297856024) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107619411) (lf 9150611980239078457396) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 7453367386077380771848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647185) (lf 117656804573228) (lf 647185) (lf 647185)) (node (lf 1107986125593821334) (lf 1035911484695953432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449987498008) (lf 8265060181606887161914) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1121531563521933528) (lf 7969930265536739541004) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118207768879251) (lf 1116992772206690358) (lf 118207768879251) (lf 118207768879251)) (node (lf 15369609413) (lf 1026906484464451612) (lf 15369609413) (lf 15369609413)) (node (lf 8265145767599913156766) (lf 8634103163766457532500) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211559) (lf 936831191234363414) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 119856096477274) (lf 4228112407) (lf 4228112407)) (node (lf 129207314768067) (lf 125351842578476) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777063) (lf 747678910258659348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 7674755355251759988778) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 837753102634795032) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 8486322012608304431128) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 9150422830154240180278) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 918833289090400308) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 1116978477548273692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 9150566947541339553850) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 7453232284685629177876) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 954875280517398604) (lf 5972893705) (lf 5972893705)) (node (lf 12027736550504854511622) (lf 98963563118636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6778806307) (lf 8634103164865969160278) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 8560036932408750424090) (lf 3391797) (lf 3391797))) (node (node (lf 1843353) (lf 1035953267949748324) (lf 1843353) (lf 1843353)) (node (lf 130306155323595) (lf 9150404814656219037748) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500755045) (lf 1103492970789290026) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 1044953867785797694) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 83572212760600) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 8486421091800106762264) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 9150539923744552026166) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 7453160222693544607756) (lf 991349) (lf 991349))) (node (node (lf 46731190542357) (lf 1035926879670681652) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432179319744348190) (lf 7896026204447548293148) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 999920078253867162) (lf 8265105227498765598796) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 6051225692985136201750) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1026937272333533268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027382921) (lf 1008908577555300396) (lf 14027382921) (lf 14027382921)) (node (lf 57731139264581) (lf 8486529217773582450784) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309887) (lf 7453232293481722200100) (lf 3309887) (lf 3309887))) (node (node (lf 55528357404707) (lf 128650377510923) (lf 55528357404707) (lf 55528357404707)) (node (lf 6376005711) (lf 8486421107193269551156) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 7969624018563054534664) (lf 1925227) (lf 1925227)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 918817891967926296) (lf 15503646887) (lf 15503646887)) (node (lf 62127843418129) (lf 8486484157588052852788) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676941) (lf 7305649318299359805448) (lf 15906676941) (lf 15906676941))) (node (node (lf 24740957921293) (lf 1053928084040663068) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309043) (lf 8412697165899917639704) (lf 4228309043) (lf 4228309043)) (node (lf 9076798001593970114710) (lf 8634103147273783115830) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 7674611223571009454092) (lf 2023639) (lf 2023639))) (node (node (lf 6641530511650192507012) (lf 981884783653765174) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 46734412128261) (lf 954848890426392604) (lf 46734412128261) (lf 46734412128261)) (node (lf 12913148743045081579550) (lf 9150548947436481200212) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244315) (lf 7969741119849947774998) (lf 3244315) (lf 3244315))) (node (node (lf 10537361557) (lf 1035945571368353878) (lf 10537361557) (lf 10537361557)) (node (lf 58829979607107) (lf 1117009263874179116) (lf 58829979607107) (lf 58829979607107)) (node (lf 61029942616103) (lf 675614719150833672) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 8191264187117543702566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 8412526029114077249560) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 1053941276368257076) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138960) (lf 7674755336560062316552) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302667) (lf 123154631229484) (lf 1302667) (lf 1302667)) (node (lf 8120623157) (lf 1116976278525575192) (lf 8120623157) (lf 8120623157)) (node (lf 119311441764505) (lf 9150503897146556252218) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007675) (lf 6272568606372032331796) (lf 1007675) (lf 1007675))) (node (node (lf 6715326495144419672198) (lf 954865384912748602) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377247941) (lf 9150638988642703196188) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818520) (lf 9150621005030519259220) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326247) (lf 7453367393773962166294) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 1026943869671735392) (lf 1302679) (lf 1302679)) (node (lf 8634058123378647646346) (lf 1117021358502264876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135805726941383) (lf 891795197846405142) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342681) (lf 7969930282029413957674) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 954846692946640920) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 7527109335172172431384) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 8412634131997808754742) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023669) (lf 7453151215494289850380) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 954862082686615563) (lf 12013707411) (lf 12013707411)) (node (lf 12550815898) (lf 7822230220953321111580) (lf 12550815898) (lf 12550815898)) (node (lf 52232909840411) (lf 8486529196882861523002) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7969759133148945661972) (lf 3260675) (lf 3260675))) (node (node (lf 10268893321) (lf 1026932874555457612) (lf 10268893321) (lf 10268893321)) (node (lf 15503777987) (lf 954863182198259756) (lf 15503777987) (lf 15503777987)) (node (lf 7181459491) (lf 9150621006130030886998) (lf 7181459491) (lf 7181459491)) (node (lf 3522869) (lf 909811792090742810) (lf 3522869) (lf 3522869))) (node (node (lf 2886000675) (lf 125351842578443) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 8043618184630142189620) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621361843598311524) (lf 111058526748734) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424613) (lf 8191291228506517274698) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9739988966106397196292) (lf 810733703893778460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550824099) (lf 7896161310237346398232) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 8486466144289054965814) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 6125012663782550487052) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 98965107114036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033730115) (lf 8486322014807327686684) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 9150566957436944203852) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 7305604289999667413014) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 1035944471856726100) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638077637) (lf 102262098051116) (lf 15638077637) (lf 15638077637)) (node (lf 13134604255219359170596) (lf 9150621011627589025888) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178821) (lf 7674728330355460833316) (lf 3178821) (lf 3178821))) (node (node (lf 10773348927598900822020) (lf 136348502524016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731147) (lf 7896161325630509187124) (lf 7449731147) (lf 7449731147)) (node (lf 13355992209000575352874) (lf 7453151213295266594824) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3539307)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 1026904284635430936) (lf 1368201) (lf 1368201)) (node (lf 14027448525) (lf 8412724202890844700724) (lf 14027448525) (lf 14027448525)) (node (lf 62129856929839) (lf 7305658325498614562824) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 98965375057964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309015) (lf 8486511163792654336024) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 1035927977370370102) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 972854491232059404) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957683957892) (lf 1026920779927552054) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11953940565910645915652) (lf 8265123215508996046876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101321423) (lf 981901274516242516) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 7305676347593705472022) (lf 3440925) (lf 3440925))) (node (node (lf 14832345237) (lf 1117010364392734806) (lf 14832345237) (lf 14832345237)) (node (lf 113813212455107) (lf 1008926169741606956) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029808365639) (lf 675616918174089228) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 8560262118987189125158) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 702645113813434392) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 9150395792063801491480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134467) (lf 7822257256844736544822) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 8191327221019652587528) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 126453166161964) (lf 1695903) (lf 1695903)) (node (lf 171531867439128) (lf 918820090991181852) (lf 171531867439128) (lf 171531867439128)) (node (lf 14564384921) (lf 954865383100809274) (lf 14564384921) (lf 14564384921)) (node (lf 1941725) (lf 7969669061156398088212) (lf 1941725) (lf 1941725))) (node (node (lf 7896026205551422750854) (lf 1026922978950807610) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172895966150788) (lf 918833285130780716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321433) (lf 8486484176279750525014) (lf 15101321433) (lf 15101321433)) (node (lf 3260715) (lf 7674755344256643710998) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 1053965467167572064) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921869) (lf 7822239241346715402292) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394310) (lf 1103492969715548186) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 8191327239711350259754) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 1008889888475185176) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 8264979098121896673304) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 9150503894947532996662) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 8559955859918876213260) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 981883683873701940) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 8412526031313100505116) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844702937114) (lf 1035930176393625658) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 14563877001) (lf 112159515082828) (lf 14563877001) (lf 14563877001)) (node (lf 127008023044291) (lf 1026920777309929516) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 8634085152666482901082) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7969885237237047148570) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 8117504253868195217548) (lf 8633913994989921583156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257893) (lf 936859781019861066) (lf 15638257893) (lf 15638257893)) (lf 3359079))) (node (node (node (lf 1122437) (lf 837755301926486044) (lf 1122437) (lf 1122437)) (node (lf 3557187605) (lf 8486457120597125791768) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 8265123229802647207990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 7453178237092054122508) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 1116991672695062580) (lf 99516339626131) (lf 99516339626131)) (node (lf 97322144410151951708749891) (lf 7822257242551085383708) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101305045) (lf 1026932872743518284) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 8191048005539336503318) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 1117009263874179079) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15638143185) (lf 1008918473160097836) (lf 15638143185) (lf 15638143185)) (node (lf 125909316706469) (lf 1035953266137808996) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 7674611237864660615206) (lf 3211591) (lf 3211591))) (node (node (lf 12148056197) (lf 6715317487938654404632) (lf 12148056197) (lf 12148056197)) (node (lf 14027448523) (lf 8486457135990288580660) (lf 14027448523) (lf 14027448523)) (node (lf 130307900137643) (lf 6124994647185017716744) (lf 130307900137643) (lf 130307900137643)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3506545) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 8412417942723020161048) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8412679166894570913844) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690250) (lf 7969669054559328321544) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 352267) (lf 963856091493089308) (lf 352267) (lf 352267)) (node (lf 93091568025196665124454420) (lf 8265105198911463276568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 9150566945342316298294) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 8560027917512914272268) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 918834388602028086) (lf 99516071190661) (lf 99516071190661)) (node (lf 13624729795) (lf 837755300114546716) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 1117004865827897420) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 7305649325995941199894) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 981902375839809622) (lf 1286173) (lf 1286173)) (node (lf 972891882010476680) (lf 1117004865827602476) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9003074085041039229092) (lf 1053968764158951526) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 7453367402570055188518) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 127554490237064) (lf 6715425574329711493144) (lf 127554490237064) (lf 127554490237064)) (node (lf 5839167571) (lf 8486529193584326639668) (lf 5839167571) (lf 5839167571)) (node (lf 16040943823) (lf 8560054936911655288840) (lf 16040943823) (lf 16040943823))) (node (node (lf 112160656171146) (lf 112159514787884) (lf 112160656171146) (lf 112160656171146)) (node (lf 100617260679318) (lf 8634103130781108699160) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332287332377) (lf 7822338323837052616762) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121531563521933528) (lf 7969903243938975268876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84022336846697872777953286) (lf 1053942377691824182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840311491) (lf 8486511165991677591580) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070879) (lf 1008922872280514644) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 882787994900611094) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 1035947767908483083) (lf 2080595991) (lf 2080595991)) (node (lf 120410416439491) (lf 123152819290156) (lf 120410416439491) (lf 120410416439491)) (node (lf 108203214755541699262988326) (lf 972854493581082636) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 7674728333653995716650) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 810731505138958360) (lf 2483200005) (lf 2483200005)) (node (lf 1351112876580225036) (lf 8043600154838469885976) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 48933972369477) (lf 8486340043499488362550) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007715) (lf 5682263784414951669772) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 819754097288069172) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1035913683047645212) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 8412697184591615311930) (lf 16711885013) (lf 16711885013)) (node (lf 2015454) (lf 7969687075554907602964) (lf 2015454) (lf 2015454))) (node (node (lf 5972893719) (lf 102263910432826) (lf 5972893719) (lf 5972893719)) (node (lf 12027664488512300269574) (lf 1026919677798285356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913040483) (lf 1008923971792142422) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7453223280784909303834) (lf 3457325) (lf 3457325))) (node (node (lf 1286297) (lf 1117015862219309152) (lf 1286297) (lf 1286297)) (node (lf 1495237412451287052) (lf 8486322028001467220020) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076870067985174806694) (lf 91267720003622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 972888576092618814) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 1035911486507892760) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 7896125281440327368728) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 8486457137089800208438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1728691) (lf 675616914080448524) (lf 1728691) (lf 1728691))) (node (node (lf 29138736029715) (lf 1026919680415924276) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576148527) (lf 6863008536317934354460) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 7896161338824648720460) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8560181044298291658772) (lf 3227913) (lf 3227913))) (node (node (lf 32437673615379) (lf 981901276328181844) (lf 32437673615379) (lf 32437673615379)) (node (lf 13356277897) (lf 918836583665713196) (lf 13356277897) (lf 13356277897)) (node (lf 15772442787) (lf 1053962167089184858) (lf 15772442787) (lf 15772442787)) (node (lf 3211583) (lf 8560262112390119358490) (lf 3211583) (lf 3211583))) (node (node (lf 12013887651) (lf 1117019160485757030) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 8043699249423435006004) (lf 1695823) (lf 1695823)) (node (lf 16712016101) (lf 7231754255613330292744) (lf 16712016101) (lf 16712016101)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 810731499300421656) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 9150548929844295155764) (lf 16040845519) (lf 16040845519)) (node (lf 1071985919098699946) (lf 7969687068957837836296) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 1026906486276390940) (lf 1400971) (lf 1400971)) (node (lf 1098977826827436180) (lf 963853890657894424) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 1008906379606097974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 765688906628022284) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 963870384875814966) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412128323) (lf 7896161312436369653788) (lf 46734412128323) (lf 46734412128323)) (node (lf 105784551419033653416149022) (lf 8486466160781729382484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522841) (lf 7305658333195195957270) (lf 3522841) (lf 3522841))) (node (node (lf 1279055281468424204) (lf 1026938372113596502) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1044953874766004360) (lf 1026937269984591916) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1892455) (lf 134701181263908) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 8560181054193896308774) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 7896017195049270280216) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586627) (lf 8634112153373526245428) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792662138960) (lf 7674728314962298044424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 385055) (lf 117657073008684) (lf 385055) (lf 385055)) (node (lf 135252212498582) (lf 9150620972045170425880) (lf 135252212498582) (lf 135252212498582)) (node (lf 123709622509781) (lf 8412634134196832010298) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905574121688) (lf 8191327223218675843084) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 100615985504407) (lf 1116992772475125814) (lf 100615985504407) (lf 100615985504407)) (node (lf 15369674949) (lf 9150611967044938924060) (lf 15369674949) (lf 15369674949)) (node (lf 1843297) (lf 1026937270790029396) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 972859988790198294) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 6375596055) (lf 6375596055)) (node (lf 8043708269824413548682) (lf 1117018059967332396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143526599) (lf 972858891627593748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 7969903260431649685546) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000343173) (lf 837753102903230488) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 8633895965198249279512) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 7822338321638029361206) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 666609714825691148) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 918833289358835764) (lf 5570256915) (lf 5570256915)) (node (lf 94905178115550791936065562) (lf 6715425576528734748700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711884953) (lf 8412724206189379584058) (lf 16711884953) (lf 16711884953)) (node (lf 3187075) (lf 8781397857995132813332) (lf 3187075) (lf 3187075))) (node (node (lf 10330573011789929414664) (lf 963882479772155980) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217821735768159698950) (lf 1116991671687872556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 1026938370301657174) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7305676349792728727578) (lf 3424565) (lf 3424565))) (node (node (lf 123155906789528) (lf 1053967666459263076) (lf 123155906789528) (lf 123155906789528)) (node (lf 121509793849541) (lf 7527109350565335220276) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642343) (lf 909820591472197674) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 8191264203610218119236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 1116976279532273688) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 8633995044390051610648) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 8043744286519220420662) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 7674521151578461880332) (lf 958565) (lf 958565))) (node (node (lf 46732801155093) (lf 1053941277911760948) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732412989545260630046) (lf 8043600157037493141532) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253801626) (lf 8486466156383682871372) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 6125012669280108625942) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 1026937272601968724) (lf 102815008792731) (lf 102815008792731)) (node (lf 15638143175) (lf 1026922976333217836) (lf 15638143175) (lf 15638143175)) (node (lf 57731139264549) (lf 1026943867859796064) (lf 57731139264549) (lf 57731139264549)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 128652189499498) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 8633995059783214399540) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 8559919828922833928200) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 954846689523761176) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 8634058110177997701172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 130307833233612) (lf 6272640657369000624136) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 24740957888517) (lf 85771236016156) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691405351) (lf 981868289167409176) (lf 3691405351) (lf 3691405351)) (node (lf 1777753) (lf 1026920778115612726) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 7969759128750899150860) (lf 2023607) (lf 2023607))) (node (node (lf 7822122132367603810436) (lf 1008906381149601846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55531042021381) (lf 9150539909450900865052) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195735) (lf 8265123246295321624660) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 8191102048734865047574) (lf 3277083) (lf 3277083))) (node (node (lf 14832345243) (lf 1053959969877868630) (lf 14832345243) (lf 14832345243)) (node (lf 99739700883462732043010058) (lf 1008923970718318636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65427989127239) (lf 666609718516678668) (lf 65427989127239) (lf 65427989127239)) (node (lf 3490125) (lf 8560199068592405823526) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 98965106622475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266058326154) (lf 8486313005409049673752) (lf 102266058326154) (lf 102266058326154)) (node (lf 14295916739) (lf 9150639001836842729524) (lf 14295916739) (lf 14295916739)) (node (lf 202317723664464) (lf 7969903241739952013320) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1695883) (lf 125353654517804) (lf 1695883) (lf 1695883)) (node (lf 8120623129) (lf 810733698323677212) (lf 8120623129) (lf 8120623129)) (node (lf 15101272279) (lf 7896161328929044070458) (lf 15101272279) (lf 15101272279)) (node (lf 1007677) (lf 675621312126959636) (lf 1007677) (lf 1007677))) (node (node (lf 7895918115861830975622) (lf 981886982677020730) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 117111747289221) (lf 1116978477548830748) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556818512) (lf 9150639019429028773972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 7674728322658879438870) (lf 3162411) (lf 3162411))) (node (node (lf 1826975) (lf 1035951068658057312) (lf 1826975) (lf 1826975)) (node (lf 8634058124478159274122) (lf 136347495825452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135805726941351) (lf 1044917585177280534) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 8191291210914331230250) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 954846693215076376) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 7822257240352062128152) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 8486421108292781178934) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 954862086377865268) (lf 14161191059) (lf 14161191059)) (node (lf 12550750362) (lf 7896017197248293535772) (lf 12550750362) (lf 12550750362)) (node (lf 50033349713947) (lf 8634103149472806371386) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 909808493555859476) (lf 3293443) (lf 3293443))) (node (node (lf 14563877015) (lf 1035940071326973963) (lf 14563877015) (lf 14563877015)) (node (lf 14430101703) (lf 963870381587218476) (lf 14430101703) (lf 14430101703)) (node (lf 15504023779) (lf 9150639020528540401750) (lf 15504023779) (lf 15504023779)) (node (lf 3277113) (lf 972862187813453850) (lf 3277113) (lf 3277113))) (node (node (lf 3422871587) (lf 125353654616164) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301325) (lf 8264979113515059462196) (lf 121510062301325) (lf 121510062301325)) (node (lf 1621361844068098150) (lf 134703730999358) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457381) (lf 8781695128555888640080) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1188959098322862084) (lf 810733704162213916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550824083) (lf 8043735262827291246616) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 8634040096878999814198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 6272586616372495335436) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 98963563118603) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5570601027) (lf 8633895967397272535068) (lf 5570601027) (lf 5570601027)) (node (lf 14832853205) (lf 8486511192379956658252) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 7453178242589612261398) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 1053958870366240852) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027366537) (lf 1116994970222805036) (lf 14027366537) (lf 14027366537)) (node (lf 13134604253569890156580) (lf 9150639026026098540640) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195205) (lf 7674755351953225105444) (lf 3195205) (lf 3195205))) (node (node (lf 12148056227) (lf 136348770959472) (lf 12148056227) (lf 12148056227)) (node (lf 6375989319) (lf 8043735278220454035508) (lf 6375989319) (lf 6375989319)) (node (lf 13355992207350703931434) (lf 7674512142180183867400) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1908903) (lf 1035911484024389656) (lf 1908903) (lf 1908903)) (node (lf 15101206735) (lf 8486511179185817124916) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 7453232278088559411208) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 81000834017446539126980612) (lf 100064618266668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691307031) (lf 8634085116382599184408) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769431) (lf 9150620988537844842550) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957885309060) (lf 1035927978913873974) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 13758931139) (lf 8486484144393913319452) (lf 13758931139) (lf 13758931139)) (node (lf 15101321375) (lf 9150566961834990714964) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 7453250300183650320406) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 1117010364661170262) (lf 14832345229) (lf 14832345229)) (node (lf 120410416455883) (lf 119854284357676) (lf 120410416455883) (lf 120410416455883)) (node (lf 56631493189671) (lf 738667312957390860) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 8560289140584953397286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 702645114081869848) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 6863008534118911098904) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134419) (lf 7896044233139708969014) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 8560262102494514708488) (lf 1007735) (lf 1007735))) (node (node (lf 113260301992070) (lf 128652189450284) (lf 113260301992070) (lf 113260301992070)) (node (lf 1531963) (lf 954848888547016732) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 9150539925943575281722) (lf 136903762043033) (lf 136903762043033)) (node (lf 16376496348) (lf 8559964871516177481748) (lf 16376496348) (lf 16376496348))) (node (node (lf 1253401) (lf 1035930175722176523) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 954862082686615596) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 981902374027870294) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 8560262110191096102934) (lf 3309867) (lf 3309867))) (node (node (lf 10671595673) (lf 1053965467436007520) (lf 10671595673) (lf 10671595673)) (node (lf 42336231399437) (lf 7896026217641687826484) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 909811795379175450) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 8560262121186212380714) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 1008889888743620632) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 8412553050711841521688) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 7896161326730020814902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 981883684142137396) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 8486313007608072929308) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388194831515674) (lf 9150620990736868098106) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 7453367392674450538516) (lf 3482023) (lf 3482023))) (node (node (lf 972861642219094152) (lf 1117004866834595916) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486466157489704943750) (lf 1035927976698888236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 9150593986731289870426) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 7674755346455666966554) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1053968765970890854) (lf 11476967587) (lf 11476967587)) (node (lf 8707800064226900869260) (lf 837768494254080052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 972891876976427088) (lf 16712016103) (lf 16712016103)) (lf 3408231))) (node (node (node (lf 1253513) (lf 918820095219302428) (lf 1253513) (lf 1253513)) (node (lf 33538661834773) (lf 8634031073187070640152) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881943) (lf 8412697182392592056374) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 7674539165976971395084) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 1116991671687872523) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 8264979100320919928860) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 9150611993433217990732) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 8559982887014198624278) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 1117009264881107028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14564335753) (lf 1026932871938015276) (lf 14564335753) (lf 14564335753)) (node (lf 130307766132901) (lf 9150621013826612281444) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 891803990382592038) (lf 3227975) (lf 3227975))) (node (node (lf 15369412773) (lf 6862891440528599253016) (lf 15369412773) (lf 15369412773)) (node (lf 14027448519) (lf 8634031088580233429044) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962059) (lf 675614715057192968) (lf 131407411962059) (lf 131407411962059)) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 8486204919017992585240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 8486466143189543338036) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458690218) (lf 8559964864919107715080) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 614411) (lf 981870490002604060) (lf 614411) (lf 614411)) (node (lf 99517816152213) (lf 8412679151501408124952) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 8412724203990356328502) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 918834388870463542) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 9150422815860589019164) (lf 15235375299) (lf 15235375299)) (node (lf 8265136760400524181660) (lf 8043744303011894837332) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277079) (lf 7453223278585886048278) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044949476048404616) (lf 963886874261880876) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9003056068993060733092) (lf 9150639029324633423974) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244363) (lf 7674728331454972461094) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 6862999526919656341528) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 8634103146174271488052) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 909801896486092808) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 116557292929068) (lf 253969) (lf 253969)) (node (lf 135252212596902) (lf 1026904285441196056) (lf 135252212596902) (lf 135252212596902)) (node (lf 66526426865689) (lf 7896125300132025040954) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905708437736) (lf 8191264172823892541452) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 84023517438318590189256710) (lf 100064618741814) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377182403) (lf 9150593952646429409308) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967038159) (lf 9150593983432754987092) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 891795194289569814) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 1035947770391609434) (lf 4228112411) (lf 4228112411)) (node (lf 129206509461699) (lf 1117015860944044076) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108608643271) (lf 999876091345354764) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 7453376411968333201450) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 819738704125280280) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 8264961083723387158552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 46734814781461) (lf 8633913996089433210934) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 819754097556504628) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 1053928081825562652) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 8634058113476532584506) (lf 14564368537) (lf 14564368537)) (node (lf 1949918) (lf 6272631656766815633428) (lf 1949918) (lf 1949918))) (node (node (lf 1677893641) (lf 1116994971229945914) (lf 1677893641) (lf 1677893641)) (node (lf 12027736546106338197510) (lf 1035926877187244076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181475939) (lf 9150593984532266614870) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 7453232287984164061210) (lf 3522861) (lf 3522861))) (node (node (lf 15100780697) (lf 1035953267681312868) (lf 15100780697) (lf 15100780697)) (node (lf 1495239061920055308) (lf 8633895980591412068404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1908841) (lf 972868787232243750) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 999910174259494974) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 1053925885017407512) (lf 1122439) (lf 1122439)) (node (lf 12550840499) (lf 8043699234030272217112) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 8634031089679745056822) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 7231799293808627335180) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46731190509587) (lf 1035926879402246196) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576148511) (lf 7527091322972686172188) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 8265096220299510841420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7674755343157132083220) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1008922873824018516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14564335815) (lf 954865381221548076) (lf 14564335815) (lf 14564335815)) (node (lf 8634112179769926238370) (lf 9150639022727563657306) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 8781623041275036631066) (lf 3244351) (lf 3244351))) (node (node (lf 15235113123) (lf 1117019159478976523) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 8265060178308352278580) (lf 5436465227) (lf 5436465227)) (node (lf 1908965) (lf 7453115184498247565320) (lf 1908965) (lf 1908965)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 819738698689380376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 8265123228703135580212) (lf 1712209) (lf 1712209)) (node (lf 15906726117) (lf 8559982879317617229832) (lf 15906726117) (lf 15906726117))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 134152566636692) (lf 9150548914451132366872) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076770979996205891734) (lf 9150593966940080570422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 7231889365801174908940) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136348821) (lf 963870385144250422) (lf 117110136348821) (lf 117110136348821)) (node (lf 55531042021443) (lf 8265096193911231774748) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913153249393756454942) (lf 8634040113371674230868) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 7453232285785140805654) (lf 3162395) (lf 3162395))) (node (node (lf 10478020865789331144716) (lf 1035945571099918422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663051) (lf 1053958868151468076) (lf 1663051) (lf 1663051)) (node (lf 57731273482311) (lf 134701583917098) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391821) (lf 7674755353052736733222) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8043591147639215128600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586579) (lf 1035926877858742324) (lf 6107586579) (lf 6107586579)) (node (lf 202317723713640) (lf 7969885227341442498568) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 647215) (lf 119856096297004) (lf 647215) (lf 647215)) (node (lf 1107986125593821334) (lf 1053925883205468184) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384981) (lf 8633995063081749282874) (lf 14564384981) (lf 14564384981)) (node (lf 1007723) (lf 8560262104693537964044) (lf 1007723) (lf 1007723))) (node (node (lf 118209782161559) (lf 918836587893719098) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295801989) (lf 1035913683719208988) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018385) (lf 9150611997831264501844) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 999881586957074454) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 1117012563684425818) (lf 6375858207) (lf 6375858207)) (node (lf 8634004080183119200394) (lf 126451354222636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143526567) (lf 1044916485665652756) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 8191264189316566958122) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 918817895927611416) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 819738702581776408) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 7896125297933001785398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 954862082686615559) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 6862999529118679597084) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843240088) (lf 1008908578629353530) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3195139) (lf 7453250299084138692628) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 981896878281670732) (lf 10268893333) (lf 10268893333)) (node (lf 13893165251) (lf 837769590141796396) (lf 13893165251) (lf 13893165251)) (node (lf 6913024067) (lf 9150611998930776129622) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 7453250302382673575962) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 125351842578439) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 7822257255745224917044) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 936842188833816618) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375461) (lf 8560226107782356140102) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 1116976279800709144) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 918817894384107544) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 8265105215404137693238) (lf 52232641470535) (lf 52232641470535)) (node (lf 958549) (lf 7969669056758351577100) (lf 958549) (lf 958549))) (node (node (lf 46731190509573) (lf 1053941278180196404) (lf 46731190509573) (lf 46731190509573)) (node (lf 1597507) (lf 8264961085922410414108) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 9150548943038434689100) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 6272586621870053474326) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 1035944471588290644) (lf 120407194837147) (lf 120407194837147)) (node (lf 14564253833) (lf 1035930175722176556) (lf 14564253833) (lf 14564253833)) (node (lf 57731139018789) (lf 9150612004428334268512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 7674611236765148987428) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418740527108) (lf 1117021359509012586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302214727) (lf 918833287546896436) (lf 5302214727) (lf 5302214727)) (node (lf 13355992209000575549514) (lf 5534689829625983565832) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 963853888912719896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716465226540220432) (lf 981883682330198068) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 747672309095251976) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405335) (lf 9150566928849641881624) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348821) (lf 9150611981338590085174) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 8560054939110678544396) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309074) (lf 1008906381418037302) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11953868503918561476612) (lf 8265105201110486532124) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321435) (lf 8412697198885266473044) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 8560036930209727168534) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 117656804786262) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291179273090748661770) (lf 117655261069356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 65427989127207) (lf 1103463281961631756) (lf 65427989127207) (lf 65427989127207)) (node (lf 3539277) (lf 8560226090190170095654) (lf 3539277) (lf 3539277)))) (node (node (node (lf 872488965) (lf 100064886702087) (lf 872488965) (lf 872488965)) (node (lf 128654337392778) (lf 8633886957998994522136) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 1116991671688364084) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 8191264170624869285896) (lf 974965) (lf 974965))) (node (node (lf 1302663) (lf 126452897726508) (lf 1302663) (lf 1302663)) (node (lf 8120606745) (lf 819740897712635932) (lf 8120606745) (lf 8120606745)) (node (lf 136904298930391) (lf 8412670162993851039802) (lf 136904298930391) (lf 136904298930391)) (node (lf 208915397509180) (lf 7305586274501646270484) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 7896026202252887867526) (lf 1008908580172857402) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125907840311429) (lf 819754091852234796) (lf 125907840311429) (lf 125907840311429)) (node (lf 193520556769360) (lf 1117009263874408532) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195179) (lf 8560172038198548529174) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 1035951066443415563) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 765696606900404250) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 8560226092389193351210) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 963853892201398296) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 7896044216647034552344) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 8633995060882726027318) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007251) (lf 7969660049559096819724) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 963869285364187188) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 8043591149838238384156) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844703002698) (lf 1026922977138868282) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 972858889278570516) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 1035940073810214988) (lf 10268876937) (lf 10268876937)) (node (lf 15503843527) (lf 981884780365135916) (lf 15503843527) (lf 15503843527)) (node (lf 15772459235) (lf 1117010363386036310) (lf 15772459235) (lf 15772459235)) (node (lf 3309881) (lf 7453367395972985421850) (lf 3309881) (lf 3309881))) (node (node (lf 6644097059) (lf 1117018060974129252) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323533) (lf 8412553066105004310580) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835916005) (lf 111058929401918) (lf 136904835916005) (lf 136904835916005)) (lf 3506533))) (node (node (node (lf 1188963496369373188) (lf 819740903148535836) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6863008549520194945170) (lf 8265096191712208519192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103366625961301253300994070) (lf 963870383332311094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007253) (lf 693631312589963276) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190675) (lf 98965375549492) (lf 99516071190675) (lf 99516071190675)) (node (lf 6644342851) (lf 819740901605031964) (lf 6644342851) (lf 6644342851)) (node (lf 14832853197) (lf 9150593979034708475980) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 7674539171474529533974) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 116557293158484) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638143173) (lf 963882476215304236) (lf 15638143173) (lf 15638143173)) (node (lf 13134604255219358924836) (lf 1117015860944175200) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3227973) (lf 8560262117887677497380) (lf 3227973) (lf 3227973))) (node (node (lf 15369281699) (lf 702645107706527768) (lf 15369281699) (lf 15369281699)) (node (lf 7449731143) (lf 8265096207105371308084) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245323) (lf 7969660047360073564168) (lf 131407546245323) (lf 131407546245323)) (lf 3260783)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1351817) (lf 1053925882802307096) (lf 1351817) (lf 1351817)) (node (lf 15101206733) (lf 8634085131775761973300) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143398363182) (lf 7674593206973476683784) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85771370446980) (lf 100064886702124) (lf 85771370446980) (lf 85771370446980)) (node (lf 34638307680295) (lf 1008889886931681304) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 1053942375879884854) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147481) (lf 7674728317161321299980) (lf 8121147481) (lf 8121147481))) (node (node (lf 1237015) (lf 1035927976698888203) (lf 1237015) (lf 1237015)) (node (lf 14295802051) (lf 8634058096983858167836) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099727) (lf 8412724220483030745172) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 7674611229068567592982) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 1008926172358901850) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509478091) (lf 1117012562409111596) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029808136231) (lf 936825696159399948) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 909820588183765034) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 83571943768088) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 8043618185729653817398) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 8560289124092278980616) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 9329049644) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399003) (lf 981870486713892892) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272277) (lf 8412679170193105797178) (lf 15101272277) (lf 15101272277)) (node (lf 16577847519) (lf 6051225691885624573972) (lf 16577847519) (lf 16577847519))) (node (node (lf 1677910037) (lf 1035930178205564986) (lf 1677910037) (lf 1677910037)) (node (lf 56630151012419) (lf 963869282075574316) (lf 56630151012419) (lf 56630151012419)) (node (lf 15101305049) (lf 9150566962934502342742) (lf 15101305049) (lf 15101305049)) (node (lf 3375405) (lf 8781623039076013375510) (lf 3375405) (lf 3375405))) (node (node (lf 1302685) (lf 123154362925152) (lf 1302685) (lf 1302685)) (node (lf 44535388872717) (lf 8043600170231632674868) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 999883787524096026) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277151) (lf 909834881834975294) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 1026904286984699928) (lf 73735) (lf 73735)) (node (lf 3691405347) (lf 8633913979596758794264) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406036) (lf 8043735279319965663286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 5682272791614206427148) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1008905281637974068) (lf 14161240211) (lf 14161240211)) (node (lf 4094074925) (lf 8633886960198017777692) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350219) (lf 1053944574903140410) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1117004867103031372) (lf 1269787) (lf 1269787)) (node (lf 14027382981) (lf 1053942375476805676) (lf 14027382981) (lf 14027382981)) (node (lf 15504007363) (lf 8634103167064992415834) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7969903251635556663322) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 126452897808486) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 9150422829054728552500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016103) (lf 1044953869060997208) (lf 16712016103) (lf 16712016103)) (lf 3424615))) (node (node (node (lf 1138699) (lf 954848891969896476) (lf 1138699) (lf 1138699)) (node (lf 4094074901) (lf 954846691403137048) (lf 4094074901) (lf 4094074901)) (node (lf 119311441649815) (lf 8486484158687564480566) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 1116991672963498036) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624713411) (lf 8412553052910864777244) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 1035940071998275660) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 8781343815899115896854) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539944263818) (lf 1117009263874179083) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15638077577) (lf 1035940071326973996) (lf 15638077577) (lf 15638077577)) (node (lf 128108474179749) (lf 1053967664647323748) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 909818389160509478) (lf 3260743) (lf 3260743))) (node (node (lf 15369281669) (lf 7822122132363240767512) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 954862084565925940) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962027) (lf 7231799291609604079624) (lf 131407411962027) (lf 131407411962027)) (lf 3441009))))) (node (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 702645112269930520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 8634040095779488186420) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458493610) (lf 6272586614173472079880) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155211) (lf 1008892087498440732) (lf 1155211) (lf 1155211)) (node (lf 134152566751396) (lf 8486466127796380549144) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571270) (lf 8486511180285328752694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040055) (lf 7231871351402665394188) (lf 2040055) (lf 2040055))) (node (node (lf 117110136316053) (lf 954863185621057590) (lf 117110136316053) (lf 117110136316053)) (node (lf 8338874188302428700867) (lf 8633995046589074866204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6272640665065582018582) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025421) (lf 1008923973604081750) (lf 33537051025421) (lf 33537051025421)) (node (lf 1044953874094915720) (lf 981901273039798316) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9003074083391570215076) (lf 1117019159479058534) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 7453376409769309945894) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 7527082313574408159256) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933443) (lf 1026919678603984948) (lf 5704933443) (lf 5704933443)) (node (lf 131407344877774) (lf 1044909887320473608) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 385041) (lf 116557561364524) (lf 385041) (lf 385041)) (node (lf 135252212596886) (lf 9150611964845915668504) (lf 135252212596886) (lf 135252212596886)) (node (lf 66526963769369) (lf 8043699252721969889338) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708437720) (lf 8560199054298754662412) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84023517546408279781031942) (lf 100064887177270) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14295867589) (lf 8486529180390187106332) (lf 14295867589) (lf 14295867589)) (node (lf 14967038111) (lf 8486529211176512684116) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 909809593067487254) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1053962168901124186) (lf 6375596059) (lf 6375596059)) (node (lf 129207314800843) (lf 1035953265466703916) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777095) (lf 1044912087619141644) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 7674737340853250474026) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 819738704393715736) (lf 4630814725) (lf 4630814725)) (node (lf 1351112876580175884) (lf 8412535036313332006936) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 48933972254741) (lf 837769593765707830) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 837768496066019380) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 85769423519772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950553) (lf 981886980865081402) (lf 16711950553) (lf 16711950553)) (node (lf 16510730462) (lf 738671706910261268) (lf 16510730462) (lf 16510730462))) (node (node (lf 5972893717) (lf 1116994971498381370) (lf 5972893717) (lf 5972893717)) (node (lf 12027736550504384708614) (lf 1053941275965161516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778806339) (lf 8486529212276024311894) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7969741122048971030554) (lf 3375413) (lf 3375413))) (node (node (lf 1843357) (lf 1035953265466703883) (lf 1843357) (lf 1843357)) (node (lf 114912724082885) (lf 819754095744565300) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 909820591069544490) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473761) (lf 1044946171204288574) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 83571944325144) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 8412634115505134338072) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 954863184077553718) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 7305586270103599759372) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 1035926877187244043) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732412989545260630046) (lf 7822239228152575868956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867210) (lf 9150539935839179931724) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 8560262109091584475156) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1008922874092453972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15638077639) (lf 981886979388424236) (lf 15638077639) (lf 15638077639)) (node (lf 1876069) (lf 1117012562409291866) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 747687702258040868) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 8412634130898297126964) (lf 5436465223) (lf 5436465223)) (node (lf 2040041) (lf 7674476113383164837896) (lf 2040041) (lf 2040041)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 837753097467297816) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192781) (lf 8412697181293080428596) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 6125057697579801018376) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 1035913685531148316) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8265123213309972791320) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 8486529194683838267446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 7453250294686092181516) (lf 2023655) (lf 2023655))) (node (node (lf 117110136283269) (lf 981884783385329718) (lf 117110136283269) (lf 117110136283269)) (node (lf 55531042086981) (lf 8486457122796149047324) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 963886876006727764) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195163) (lf 7674593214670058078230) (lf 3195163) (lf 3195163))) (node (node (lf 1279055281468375052) (lf 1035945568885194763) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 58829979623499) (lf 116555749425196) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029942616135) (lf 134703731400778) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440973) (lf 7969903258232626429990) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 8264952076524132401176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 9150620987438333214772) (lf 14430150867) (lf 14430150867)) (node (lf 202317723713616) (lf 8560181037701221892104) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81605370723245044590002182) (lf 123154362794028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421721) (lf 9150638986443679940632) (lf 3691421721) (lf 3691421721)) (node (lf 136903762043093) (lf 918836586081779770) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 6124994653782087483412) (lf 1007707) (lf 1007707))) (node (node (lf 118209782145171) (lf 954865384644313146) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543813) (lf 9150620974244193681436) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457315920) (lf 1035944470044786772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 1044917583901868054) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 1026943869403299936) (lf 1302683) (lf 1302683)) (node (lf 8634058124478226456714) (lf 1117019159478976556) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 127008828350631) (lf 747680009770287126) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 8560199070791429079082) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 918817896196046872) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 9150404799263056248856) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 8265060179407863906358) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111830139851395718072385586) (lf 7305577262904345001996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 954862086109429812) (lf 10403094675) (lf 10403094675)) (node (lf 12550815914) (lf 7527082315773431414812) (lf 12550815914) (lf 12550815914)) (node (lf 1794139) (lf 9150593969139103825978) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7674611227969055965204) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 1008918476045942860) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430036163) (lf 918834384642424876) (lf 14430036163) (lf 14430036163)) (node (lf 6913024035) (lf 1035945569556414550) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 7969759136447480545306) (lf 3506485) (lf 3506485))) (node (node (lf 2885984291) (lf 125353386180708) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 7896044232040197341236) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621357445551800420) (lf 936842189236469802) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391845) (lf 8781587036667273412678) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9739988966106397196292) (lf 85771235459100) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 9150503878454858579992) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 8412679167994082541622) (lf 52232641470487) (lf 52232641470487)) (node (lf 958517) (lf 8559964867118130970636) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 98963563118599) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 8412535038512355262492) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 8634058123372137234508) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7231817313704694988822) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 1035944469373550603) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564335813) (lf 1053944574500093996) (lf 14564335813) (lf 14564335813)) (node (lf 13134604255219359170628) (lf 1035951067114553440) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3457347) (lf 909817289648881700) (lf 3457347) (lf 3457347))) (node (node (lf 10773348923200854310916) (lf 1117021359777448042) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 9150503893848021368884) (lf 6375989323) (lf 6375989323)) (node (lf 13355992209000575549482) (lf 7305577260705321746440) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 1008889885857513496) (lf 1368229) (lf 1368229)) (node (lf 12396716473473078771728) (lf 9150566944242804670516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 7231871349203642138632) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228309031) (lf 8412724187497681911832) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 8634112154473037873206) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 909804095509348364) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 1026920779659116598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11953940561512599404548) (lf 9150548916650155622428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321431) (lf 8634058127770183745620) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 7231889371298733047830) (lf 3391773) (lf 3391773))) (node (node (lf 10537312397) (lf 117657073221718) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385788735498) (lf 1117010363385823276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273252903) (lf 666609718919331852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 8781587019075087368230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 136348770959367) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099466) (lf 810731503327019032) (lf 128655344099466) (lf 128655344099466)) (node (lf 14698602707) (lf 7527109351664846848054) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 8560199052099731406856) (lf 958563) (lf 958563))) (node (node (lf 1695879) (lf 126450682658827) (lf 1695879) (lf 1695879)) (node (lf 171527438237720) (lf 837755296490553372) (lf 171527438237720) (lf 171527438237720)) (node (lf 16711885015) (lf 8634031091878768312378) (lf 16711885015) (lf 16711885015)) (node (lf 2007261) (lf 7674521155976508391444) (lf 2007261) (lf 2007261))) (node (node (lf 7896026205551489900678) (lf 1008908580441292858) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125908377182341) (lf 837768490630152236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321437) (lf 8265123247394833252438) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 7674737329858134196246) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 1035951068926492768) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 7527091336166825705524) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805189808295) (lf 909811794976522266) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 8781587021274110623786) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 981868290979348504) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 8043618169236979400728) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 918834387058524214) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 8191020978444014092300) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 963869285632622644) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 8264952078723155656732) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844703002650) (lf 9150611983537613340730) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 1044916484390240276) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 1053954472319729740) (lf 14563877013) (lf 14563877013)) (node (lf 15503909063) (lf 1008906378532012076) (lf 15503909063) (lf 15503909063)) (node (lf 15369789635) (lf 8486511200076538052698) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7453376403172240179226) (lf 3359035) (lf 3359035))) (node (node (lf 87650737709102135901454371) (lf 1117018061242564708) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8707854109071898132676) (lf 8486340042399976734772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257893) (lf 972886379418288198) (lf 15638257893) (lf 15638257893)) (lf 3539301))) (node (node (node (lf 1188963496839159814) (lf 819740903416971292) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1482805) (lf 8412670144302153367576) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9150548930943806783542) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 7231817308207136849932) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235091) (lf 1116991671687872519) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033746499) (lf 9150404801462079504412) (lf 5033746499) (lf 5033746499)) (node (lf 14832853149) (lf 8486529206778466173004) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7969687076654419230742) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 116557561593940) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564237449) (lf 981896874993221676) (lf 14564237449) (lf 14564237449)) (node (lf 128108474425509) (lf 8634112179761805312100) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 7453250308979743342630) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436579) (lf 6641530511643681980440) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 8412670159695316156468) (lf 7449862223) (lf 7449862223)) (node (lf 131407546245291) (lf 8559955857719852957704) (lf 131407546245291) (lf 131407546245291)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1908901) (lf 83570400264216) (lf 1908901) (lf 1908901)) (node (lf 123159329751244) (lf 1008905280094470196) (lf 123159329751244) (lf 123159329751244)) (node (lf 13503516619794991923246) (lf 7453250292487068925960) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918820095354028164) (lf 102263909990444) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34638307581975) (lf 9150593950447406153752) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 9150639002936354357302) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121032793) (lf 8560172032700990390284) (lf 8121032793) (lf 8121032793))) (node (node (lf 47832447000599) (lf 1035927979182309430) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369543875) (lf 9150566931048665137180) (lf 15369543875) (lf 15369543875)) (node (lf 14967070935) (lf 8486511196778003169364) (lf 14967070935) (lf 14967070935)) (node (lf 3522851) (lf 7969759134248457289750) (lf 3522851) (lf 3522851))) (node (node (lf 990878240020267148) (lf 1008926172627337306) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206375243971) (lf 1035951066443415596) (lf 129206375243971) (lf 129206375243971)) (node (lf 108203214782563847118798918) (lf 936825696562053132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 936842186350641194) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 83572212203544) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 7822239225953552613400) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569875) (lf 8264979114614571089974) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 8781695088973470040072) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 136348502523948) (lf 5435957261) (lf 5435957261)) (node (lf 33539064422427) (lf 1008892084880769052) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930389) (lf 963872582355566650) (lf 136904298930389) (lf 136904298930389)) (node (lf 16510730462) (lf 6272586620770541846548) (lf 16510730462) (lf 16510730462))) (node (node (lf 1677910025) (lf 1053944576446644282) (lf 1677910025) (lf 1677910025)) (node (lf 56630687883331) (lf 981883680853491756) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714764496) (lf 8412724221582542372950) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391789) (lf 8560289131788860375062) (lf 3391789) (lf 3391789))) (node (node (lf 1302681) (lf 123154631360608) (lf 1302681) (lf 1302681)) (node (lf 1495239061920104516) (lf 8264961099116549947444) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076843046387410583718) (lf 1044925281758674980) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 909835981346619454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 1026904287253135384) (lf 188423) (lf 188423)) (node (lf 3959840803) (lf 837753101091291160) (lf 3959840803) (lf 3959840803)) (node (lf 9002984002601856041108) (lf 8265096208204882935862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859795) (lf 6124994649384040972300) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1008905281906409524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 810733702350274588) (lf 4094074909) (lf 4094074909)) (node (lf 122610379350171) (lf 9150639005135377612858) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 7674737328758622568468) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 963886877550231636) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564253893) (lf 100063074762796) (lf 14564253893) (lf 14564253893)) (node (lf 15504007331) (lf 9150612001129799385178) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 8191264180520473935898) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 126451354222603) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 7822338320538517733428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908967) (lf 5460866824533992112136) (lf 1908967) (lf 1908967)) (lf 3457383))) (node (node (node (lf 106507) (lf 954848892238331932) (lf 106507) (lf 106507)) (node (lf 3557072917) (lf 9150539907251877609496) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415255) (lf 8634058111277509328950) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 8559982881516640485388) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339658901) (lf 837769595309211702) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161584323) (lf 8486340029205837201436) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 9150621000632472748108) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 6125057705276382412822) (lf 3277077) (lf 3277077))) (node (node (lf 8043618171440365453450) (lf 1117009265149542484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638143113) (lf 1053954470104891436) (lf 15638143113) (lf 15638143113)) (node (lf 130307497435301) (lf 9150639028225121796196) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 999890383050096678) (lf 3293511) (lf 3293511))) (node (node (lf 125906229436549) (lf 7895909108658213191704) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040730831) (lf 9150539922645040398388) (lf 16040730831) (lf 16040730831)) (node (lf 131407411765419) (lf 7453160220494521352200) (lf 131407411765419) (lf 131407411765419)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p36927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c09c409f810e027a051c087014504d603381348267019c09945818ce616022c4c6730b11161633985848b0f19cc2c344638cea118a22fc67508bd116e33a845a88c319d423042898cee0a22146c67705191a9633886a48d5319c43544fdf81123f7a0bdc08902f505e6044817882ff02240bf501b8cee406a7ebc0691fad43661ea86baa1af184435d50d39be206146f250738362019c0a69072a0c71584019474390021d0a399c5550c111c9e0e88061010601cc36f881f0e4e1ccc83182e5045d0276043809ca16b019c0d8815102611d8e127873581020744161822f0e6a20843b181a521691a8e1f483f321a512de25b868b0d45435614b872a8e27020c0d282c30e260592864c081034a0b0c12781d1053e4322869cfa506d23ea2857c1a500c20a7c857500b8a76402a845c083010e08bc0e7908b1ed14326117873510424322855c1b30a72072a1adc06b06b51c4e11790ab0e251da63df87688e57093c030872aa1a3068c3b2c29b20e11cae0d282c320c60bac39588110ec9429e14b82991e191e263b587888e1b207c386472f8026429c39750cf805e0ce2866c25905ae3fd2865c1b1017542060188338a0ef41dc1174237811608da37ac061210102be37a80aea16b0a5c85a50c98ec642d2859c0612165431e1fd80baa18b0ff405d46ff8fee1bfa861c7770dbd1b5602e80850daa422285cc2f72171430612490628f0720843c150bd811602ea1d7c08d075d420614b820c8ddf017405786ef103e1b7c039800320c91dee057908102491bce05786ef0de6207c40886df0ef642f41a143b3811a0eca85fc069017542f60028072a17742ec1d9508987ca017484450bb804a02ea37cc6f9015d42e62f583968d9f017436750b78dde02ba03bc05d00ed41968328206900f209c403864e80df017403750b585860b9a037c03900dd01c602e8070a10b017401d8070a0e3017484287bf0e5e0814006800320e1421602e86e70e0e42123b3c7f70ecd42ce06481a301060b0c14f8165215e1c0c388473b8f7e1cea858c067037211ec099477590221dd23c0c76b0f011bc637880aea15f032409150ad8852142426b50ab8fee1ce2376c73b0f7e1bb2854c0872115429e3df86d2a14b1ad440a882710491b7636e87a48f6b209c3da48179032205a37bc6f7015d1e7e413879ea147085c15250a194960ad45e2509f884a3fd284ec3ff017541de05790770e69426e40f8732a133204439546e390221b8a84bc05f015e4204093475790621d5a375c8210dd53fd632786b51fea201284ac57120d7193c83587cca117014404e4729810601840e8908b045a1ca4849c8210e6941fe030908a8db3021c024809c8dab1e0405786d90df11b2e393872f0d961b5436f877f20fd424637980ae8d9f02bc37786f30d961b3c36f877b20ff41fc039508f90221dea846c72f0f7e1dfa845c1d1040d422617b8344a10f0bdc238834aa10b01bc0008122a10702341fc80ba8e07204438150818e062044379507f800a0d1282fc087032e417a380c81f0e01418605790610dbd41f63fb8712a0db41b4393507b8346048a83cc81f0e4d1c3e410870e8eef207c3bb507790421bc283ac5e5070141a605790690ded05f6044817ca0e7033409847058e0a1fdc3965071824601bc837c70120db207c36f46fb90421bea835c8311009403e046900ea0d30814833c6d50e5d1fa641387e8a0cb1cbc05786d50ded418e0e88204a0c3207c377505f809e02723ffc62d0db71b6c3ff505d881a0f5a82dc1fb050d060604481808d4f19d419384ff08b512be33a84af0d4d416634390578ce2179c35246dd8dba207282ac16103111d264138748a0a719dc1318288a0971ad4299904b1049414625c848ca09f077c019504d8a5e1e7c825c8270f85404633a842f09621404080845c8e971ad4808874aa0931a2c25b90478ce21a9a404c8090c9d411638c87a190321e82821c6870d811ece41887b2a083135c81fc64f0f6e2064404503d88e640ee3ce87a990621ea281cc2d105a609c411a503790321d2a2b2c02d005e159281ac1e5046940ce342849d023e11da329c6531ff940c627f861106620f5a817c425085a0c5618a902d80261dc440f86c8a057183c27a83a107ad40a6350852f204f205c40c87c4a04b19cc2c086b908b507760ee81db05a91206242848101bd0a1614280d10221123e181848ea0470234200830307650a1e33b828699f333e481185c70b9a33fa811cd030b9233f267cccfb19f2172c67b4761903e1d82810c0b90395407e3be901d8fee1c1280dc265050d40663489008a02f02cc05b8032a02b19ac2ba90138d6a1f44808c8191051077e0ee81df0cc9403e20183b2a01b13ec1ee500b87fa40260d98528a00f05340668112a00b13ec1f046ab898e1aaa801c6710d55400633886870d4d123e046840107551226247865b09113ffe33b81fb0b1107de0ff81f700653ff628186ba9ff71abc1c78ff989aa3fde35a87b31feb20c44114ff383c208ca7f8c6af071e17c27f7c8150f9f209c3e74fed8d5e3fae1208fe98d6a1d0c400882a9fcf13ec35d4fe58cc6196c10882a89fc71abc1c784da9fc3106c05d4fdf81ba05ea7eecfdd1a46125c6a14fdd893612846874fdb886610d40194fd9898a28da7ebc1e104293f56357850908521352350c6690d41) (ReplayFast.packedGroup 6 0x421e12490d08ecf42a473446fd8c461afa376c5550b01181e0f786071ea2382412486fd03063e0c73c86ed0ecd3e0e0cb8ec1052e08747a190c104fe43b23b3c21d1e851bf612481d10db239e410e8f43047a3e0a303c1ef0c0e09240e8908b0dfa389416190870ece08ba37ec2490dda443c12481d105861c4c11780c30e6e426438186fd2169422e047824903a2060c0c281551c4a434c3b0c2c3045e1d8439c41558ec63b4c025815521be3c9c0d890fa8e07429c86046078e0607bc12481d10c0e38941618713045e031c3b3c7391be21d863b3908a8c0f1c0c0f7824903a2181c74b82c30e2642cc11780c31cd21cdc85a90990dfb0a3c860460780ca1c0c0f782490106018404380490ec2065c3b18ed30dfa028486f8f270362054405d821d07c60a347b7909104fe069c51a8fc50c1e102c30346fd818e1bf4883910f843a3dba846c1d104923e0e1168737213237fe14b90c08e07060c0f7824903a2020c03087611c4a379416181a5010e08bc39b90930e061bc485783e31bfe208603390ca8ec307bc12481d10106018403286d91d2e0b0c0d2822f0e6e424c38186f1215e0f8c73481b102a202ec169884a8e230b0c0d28297104107be7c18e1b03de3a2405e80351eee3d147be87610e221b7c03847619e8a3ddc7c18e1b03de3a2405e803500e206147648f7d0dbe1d84845d0db051e41cc8534f698e221b7c038800100061c4a388c2c304961c3484d908d001a08ba0f7cf831eee3d148458f7d1c363da40cb8ec9018e00dc84681ef0e21423616181a502c9422e7c18f771e8a060c7be8f699c3642a47b4803904960b0c845873703df1b8c03a41cf839e08b484681eea21b156c3044f93895a10bc3534f8d85de0d0a0f6c03d03d93e0e7bb87239e8a3df48868e890e4608747b44723834a0b0c1258081039e00fc11e822f0e6e424c391822103de3e4c2b68f8306c60dcc7c38f8d00c602fc1f386f0a21b3ddc7a28f7d043a3da4863910ba0be3b22863c1cf018e431c3895109a0da01d20f6c23d03d9441e021827f01e1441687b82c6a20700441a25101851e082a87fc2f90e3d43f61bd8faaa1f703340988111051e09dc87690c08ddb08f437650f984b20b1a0cec19d07a6027a87bc757101943d61da83168dff11c409346d18dfe1b4217dc2fb06b543960d3906721c943ce0ef8200a1e30fec1ad43d587aa0282877c6910d7d43b63968753056d43ae20480baa1d3183c35d50e7a02615ca872c3f30ded438e01680d705120802870c3290c22194c2c050df85364304382907aa1bb11cc3d7c7af0edd1bb601f81cf012e1bb411650c783061b6285cc14500e10bfe18082ff0cc941be038906f20f542de34885170d7d07b60e7827f045a07b4846c7230e6d421e0c2882aa0cb208c3e4852e850b06c40c181851d9a05340668284a05f1e4c41148318d463eb2417d0670dce01ca142c285105b04cc34c82a490432084117482b818e1c4a151c2a30cba0aaa414c20b104f42341a248258ece436a410c7390ece0b9a40fc6e300e520660309064902310ac81746d587da1b52365c0630d951c4e1258712901f03042094809810a42e2288c3f70a2120061f790868ff301ac863472984921ca2355c6710d5501ce02e807280eb017403a45f18d5a17c22f9c6ad0be517be35685ee8bdb1ab42f644d98d5e136226ac6af09a915ce335857282cb02040b2420580c2081204dc07f013508b6041822c82cf02040b34169810205a21a3c063068d0d160318344812f01fc04b4395810a0e521a1c06306850d2e031834a8693018c1a4420980c20822106c0610419081e030820684170184105412780be049a092c05f0249048e02f8122872702141c9409980fe02623fbc40f077d0a0e3378282889b19b422644518cda1142227c66d089d112e336844a845f020c1174397810a0e5a163c6b1058d136e35784da89af1abc26b42cb8d620b2a164c6b10591112633684488aeb19ac2ba456f8cd615ba2b8c66b0ae112de33884b68fe7206440447dd90321f723d6c8190f591f4640c87d08fdb209c407478d904e1e3239fc8270e7d1c5e41387168e47204439146fd90221bf23e5c81f216d1b2640f86c88edb207c3f941d78eda075a3afc76d0ebd1d463b687508e8b1db43a2471d8eda1c72385c76d0e151f263e587c88f771f2c3dd47af8f961eba3d2c7cb0f491e4e3e587928e371f2c38d42f990020be23f3c8010fd91f7e40087de8f2320043c847d390021f4a36bc8310dad1f9641887e68fb320c43ec476b8ed61f923d8c76b0f611e6e3b5879a8f7f1efc3fc47e38f7e1f8a3aac7bf0ea91c963df87248f7b1fdc3de47538fee1d4a366c8210d991dce41087728e43208439046b5905e1ad2411c82d0d69203e41286b4901b208c35a480b90561ad2402c8290d69193e407864e8edf2034327471f9016193a36bc8050c9d0be63b782f883af1c7c0eb40138dae004a369c6d300251b4636880128d9b1b3400946c98d92004a86dc2c3034a092c17350c180c2430283dc0c900be41ea856c6af215912be34584aea06b022c81a428580aa0a121d5c08d0755028604380a08b0719cc2c1428b8cee0a2a1d6c08d07590ec604683b0842b01a410a4233811608ca11ac08b04693fce0458ff28473022c11c445d8cea1172098c067026104de03381368273)) (q (ReplayFast.packedGroup 6 0x3a5a024c14f00920264704905f067a39e405f8f5a81330554024c165049201bc04c8e091d8208740a38f431eba09fc1bb81ed1eaa39e436c819b00920a34110837b0b2a028204cc16500de181c381824901320874142824903a21b640c181ce8e070dec04c460782ca092404c821d050a0594303809882ab05940aa80988df711a409345b18ac6418a2d5c02f01a2034c1ad85ab0b6219920a7c14f02ca01bc37d81451d82092403080830276417c7a88e79029204fc14b80351eba3bcc86080cd0362419c85881331ebe1c9c23e86f707e63d5a37dc14f02ca01bc1e8824903a20184041813b0ec2052409f8fc31e4e03340d89073026642c4147847d1f8a43048728fbe8da713fc213c6750d750f461248735028a3b4a125c5010d7507be2428132829f059412481d100de053c12581ef067b05941b9837d043a092482f81551cf23d0c7aa8f61007e08f419e424b84960264704424b84963b041bd81471eb9092e1e88183049207441bd81cf884e031c38981471f85053e0b2824903a2053c0e781ef83de382204cc249013107be3b08e24839f0594124821d044207bc7a18f6120be39e401f823d039e1ca42b685971eaa0d8c7ab41ef82ca0556110821d20be43541248e971ede3f1c01f823d039e1ca42b685971f7a0d8c7df414f82ca0744030806f027607bc1258e091be2051c71981550306053a0aad0ab1c6a069c1f481551c49092e0378165049208741258ec11e86051c13f8f5d03da0ddc73c8f5500921b640cd80a104420a342cac3d70b2a3d82125c21d02ca092c303c16507a2060c10e819b051a01bc1108049043a059412481d1084e031c3898f6f1f8e051c13f8fc301420ddc1eb8fbd0b2b183c308856d18490f4610e86d90497092414241ef849238c47ad8ee5043a3dcc0f68ea1218e3f020b2c7231c3601bc0b280bd1d120514885419d87a21aea0b2c06f02761c8c70d81491f1e04fc78681451d9203348588f91036204cc23e8f8707e63d140d3846500ba3df4041824b02aa1be4008878106850556041824b058641da04bc2ef03e21c94369406f83de01bc05380971b92067470f80c1017a3ea474781651b9216547b590a900a2066c0aa4595839a3b3401b8f9d052e4424102454d853e42bc3828204833b025c03780a9014e07bc0ce8e8f017e3ea410e837306d20df47b58fa11f4a3ebc0e6859705de209c103419d833a065c36c419d812e3b340248dc90db2066c0e186bb043a3dac14680a104fe183c51a409780de07bc04b80c1017a06746dc8f5b1cf215347608165809e05922a6cf51006e0a5c88490c0833b01bc04b80bd014e07bc0ce87351d2d067682f819c87a700e403a419d80de025c06080a703de067421380c70e6a00dc2a680511ede16546e980a307a643622a6c0370a9a087c7b7809d0b2b060c88386fb0dc201d22a6c3d51ba601b41118f052151109e0e887111da506760e887111f81025e0f780971c1206747a8433d8ada073a0cec19d1cf208747a1823d211906767c186d882cb06740aac3d50d7503ce3f987b709a9025e07981ef03a201bc0538155012e029c10e822102ca3a5c7b78fc7017e00fc11e81cf1f8215b41b98fbc82cb0744161822f0e6e426438190c1051e41ca0aac0e1032e055404c40f383de074403780a701e6053c0b2821d050b1cd47698e9703da3dba0b2c0490ec6374c76986d90142066c86f8f2702a208747b7828d04fe43a451a414f9c4a20ac6f840f38132060c84586d921aa3a5a04cc1d1012f1c44712406f829e02647a681ef1f3a093c14b806f1ed6025c10f8fae812f3e74127829700de3dac8688f1b034a371c0798ecd20be3a3c01a80710dbe1b8438690790dd608140068285012e05940b382bd1fd90a16142907281e7093c14b806f21a23c6c0d280811b8e372c03080c7006e01c436f86e10e1a41e43e586eb0df6081410583e303aa074c2ca833d1d1e06140b28167012e03cc15e842504821d14327433d80ce021c865406f839a01bc83682048573098c143414f8132387c04c81ef1e9a3e7419e8297034a093c0408061039a081483386f7052e093c0e682050e5a40748578f1b0ea60adc15c822104fe3ebc766869f029e03347d590b110610cf610e8f6a85f343dc16442ed880e0d6a162c74b05050266303809903de0b147a88e79006a01c436f90791bfd0b167a882972182419c3738071006e417c760422d8d22145c3614163837204c204cc60703de09240e8808300c21d9c19e81a51ba237547b48e97006a01c436f86e120f2426c37586fb218241fc117822d051e1a0c162815f02c608f483980990d923dbc76983b505da15340798441084e0c2c38f8fbd05f2016419c85970afa3f1a7b4c1a51baa374412481d101060184047905f1da6031c01b80710dbe1b8483c909b0d921bec860907f045e08b42a68683058a0afc0af80f3084e1b5c39e9107048d3c160cd86ba867b07bc303833d0ecd1cee3078608867b09240e8808300c21cec86a8dd11baa3a5c01a80710dbe1b8438690790f961bac37d90c120fe0a3c341829320e63b4c06381850d92059c04c80f30a9a0cf4215830b21fd1cee0d880670492074403080870106417c05d83e30dee424439d86e3045e01c416180371da51d9e12481d1210e3c9c1618f69045e060c39b86e300de01c478280350ecd) (q (ReplayFast.packedGroup 6 0x150c2b84f73884612542254f6f8a8642527b5c0ff05113da608382889ec310dc274411b819e05e208ac11b003204527afc3290b013d5e38b87c29eab0cac2c04f518cbe16027a2c4310d4d3d0e218845a9e1b202c782c6db0c653bce3d288229da71a2c8234ecd89e610c422e4ec989fe0c9c2304e9784ca0b52744c79f0f9e15bc73cc649089138d621884609c6709941444e2582e6067a70fc32b1c3710bc22f4e098656118a6ffc1fb051937c640587e70be53756217845c9ba71f9439e4dc9897a116a6dbc3310b0d363633b86ba93cb155430149df89ea0e8427349d989ee263a4e3c4b9091526d63e1852e93471a6409684b10915263e0b984e892df0cac81249538ab200ca49dc4b9123b01ec1c548e78f42112a45bc71d0d69223633990d690c3042c230482b8ab2155c01947958fca20322fac43109cd07b62fa81ed136a22dc17081c7111917d645b85f50f721d0c03f808304851e3632886ba8cab195435d45f583da26d449d8db7134614542fa86719b76139a2fac9df13b2254c430896f0cda07b44da85151b921e3435f86150bf617d42ff882b0f2a279433886ba8f2b239c3fd88150f2a18ac206853f092612cc350867d131d1e56042807f010617142e689c70b02160c18481e7078622dc3ca87450489239e04187ed1b1a1aea3c6c08500fe197432886790d221a4c343898f123a279424b88e7102a1e341e1830f138e374630686ba9b931b146e3c4050c4d239e35085cd0562271c82d88e693b307b44da851513be371c2738dc913b21afa6e4c1ed136a14546e384e707420e6c31349d98ca219e434389d913c9371e0f689b50a2a36ee32d86c290c307b44da851513be19d421884e71b7619e434886930d0e263c48e89e51b92218440a878d1b8e27644a94dc98b9a271c25e832b08b521863508493093e0ac422e8861020e239a4ecc1ed136a14541d089d91b921fac40b86bb0792184429f89c70926372e2e686a09b931cd486b89c69b8f021403f83c1081a12f429f4dbb83da26d46dcc5150d8536de0f689b512760204042871309b2136c4b78507084210a44c786910956121c29f8d8f86ba116a49dc081010a13c427c89a30e2625ba3b0c6730d751cce28386c28ccf15542c141ed8e661d8441581ed12761aec3588081010619dc33388e7084f203412c8757059507b639987611056109c4d181ed010a1aec36186670cea19c432b86730a3e25bc4f282d1138e263c4ef84a109ca19f42e68d8f1063429435044278d5e1d843998081010a20c4389842712dd20c63d9882b101a199c35d482b8d7619dc47382dd116d1d860f68081010a1b0c28389df106222344158db9134613d426f84dd12a636ec6db902f0ec136e604080850d5e13643dc87bb0f22208c3b0866d12a613fc4b748318102021428084f70a0625bc4d189530e261d843c887b890570b8445b47e184ca0b3a3b3c25905951cce39989de8e6f076c11a473383da1ccc39b876112a6183c30889d90e6a271a3b0c08500fe17e239bc08501061cdc4e3860d13b217c43a9c6150d811cde3ca87450f2601fc041866b0e6a276445b87371046091435881e703d624ec80d88e68e6f22dc16c82dd1276239c13286c10bee0b3a39ac08501061c7a399c1ed010a01fc3f787930e66183c394c6c30d82102c31344e1902e1faa0f6c68713ca1a4c48e865d03da24ec270808100fe0acc158886111ce0a2407080ff116e2234170818c89c31ac4334871d0d6a0b6445b41ed89c21a444c7868713ca1a4c48e865d01020b441678fd70e52268c0ba8177027207b2399c9530bf3103c1e041ed810a0ac40f688e70bf21cbe80d81f304691ca624d872689c31a444c7868713ca126c34986510cba020427089a30e4f142485687258f6a1c8e3e1853089c32474042872312760b4416786bb09c205d40bb8fd7027207b60f690a705363df2391c25b0d76020403f808309ee223416d82cb0eba1c6c0c5471f8a8a17ca389c42509b51c4604283f10f951c0e27a84ec8dd7014c04f46a38dd61de2303c2f70ba70d142cad0c300e50f460d990c4867b017c2388801203e049a142c55b0c0507be1ff862683db429c79341cf8112146428a80bb004205ea0cdc43709cd05960da80d502f105562718fde829f14a4063c6910d8102fe06d826502f1026e21b84f10a26139a04cc0cf035e06440bc4097817e01041de809a80df1a7c2e940498c1a1cca021c17902fa0374273403f80de01247bb803f1c3e04ec0a4813f028a3eac78d8ecd0362033409990b108ca11f47d68fa507e6417c7478035017a01cc36f877706920d0c2cb82ef1f5e0dd47d0403f843a3dac0e68f4d0102018404b8fa9007e02fc747905f00863b3204bc21d1ed607341b98fa1012e0dec1be83691f563ebc7d281430d3e15b42cb8f1b0ba241cc3f0828f20f2082204bcecd028e43f201fc21d1ed607340308f4d1f52025c766905f1d1e088401f8faf0132031c78d9073051e3e740408061049e069483440c781020184064829b02863eac1bb836d1f423e942cb82ef0e5e082204cc06502760f8c35183e71f5a3e940d9836d01763eac013814303de3c6a04bc21d1ed60204021c0c7028e010c13f8fab06ee3e8410e8f6b04423ebc1b6856d012e3e92024c06f02ca053c02480bd013239e482f81451d8102661e8905f0ec6) (ReplayFast.packedGroup 6 0x381c456816105b6382c12d80b30162022438e875f0592431c77b84c1096222c445585290a120a6477c4ef781120a6477b50c7a18e072445850c78926126c4558dd501c20622705ce07115a19a4358850109f221bc45882db02c2203441187b30f920acc856883f11561a4421784b109161b0428386151c1614c285ac08d0112108421284ed1159429620e83dc9ceb1f4c3a64e719cba39c414f8e74a0ef1ad438e818ca0c319fc33d891e9fbf21ec0b0894c9ecb08ac3ff4f538a8a15c27a7c08d011214542754ebf8116022443b89091222248c462816101de08ac75f4e999d3222427a5c853056624227a4c38f0bd93d1e2a2822b0bdd3b4e1c784d49da3128c73dc4250895381e046808909e60ada6dacdb51c0e210c07788529c0f03a407388d29b6b20ec43980eb10fd120e2118499089511fe2a2822b05f30e3c2f942e58ea21e9a15bc43109d900f601380b1027200f423d847f0d8500f67ef80b1004e04e4098803d05ca0adc85282f902c20b6c358808d010e022c769892b04b61a4411686c10c2a120c4f988c10ffe08ac4f7862113ce0b8c024860f13ae0f7433585c7081a223e40586db0c550b8e4f989c30166021c044895d083e0b8a3ffc6b1011602241658db521ed1d6e11582cb0bde1ade3f3875a890700f40588027027204c47698fdf0d221b043618483216a41cc35b8615090a429417c82db011a1ac4059808b005227cc3ff89d7009237fc76847ff8cd6202c36d862d0c5e17147a444478ffe202a17cc4bb112d0b9601380b10eaa04e215bc4bb135900f68528fdf0d62009c05881390cd20adc17c888f05b600f4161816105ca1a443aa822d0d8611ec8398447101642ac3a184ff048602544a642e58eaa22b201ec0b1004e04e401e888e85c7103c04a8e7a807b02c4013813905b61a4436086150d8611ec2428507045a19a43588131027641cc85a803d124e245440588230db61f24316869f0a6100f630a82db0d721ac4046808700fa022c04482e305ca00f47058f4f1e9a39cc7038f4b0126024402e8f4700e13d3e30a82db0cd21ac4046808b1e9e3d4c4df89eb09420124304855b12ee274c2a089e11c3617241848f5d90163d663e9856e9ea719a440586db0d3e18b2705c669117a22c425088a709fe382c20788a29e9f185433486b1016617a41158627101622f436d862f0bbe3d2620683889dab1f9c2f7460787da181a768c62704ea154c332488f8d7221dc34887550d82221443786150cfe19a4358808d01160b64449880b0fbe1f9c76880490c12156c4458541111e173414b85a09da3185405988910c4e08ac7f885ef10f615042a2888b1d87175c7af47958f2a17ba17cc2b7214a3f7c01380b102720be443b867f0d7219a4437887704b61ac4046808b0052022416c8e930d6a22443af86090ab60b242a082151fea00fc3aa84d311093a4e35882d920ed0be683982f89c17202c36d862e85f302c401381391fbe0adc3aa86b905f23a4c16d86690d62023404586b520ee382c3af86610592182474cc161134d3a4e17c875505b619a435886b50ebe0b240b088ac9c170b6c33486b10d6a1d7c164816112220ac414488da8eab02340448711886e147c27742f984aa096c12c828911890ade01380b102620adc25c8138856f02c40138139216242947ef9073056e22140588027027242c44888dd502620be4116899f21561c44223c08701160b0c74981851da10be604382f9039242ac76a81851d310be60448f53039242aa15bc0b1004e04c40e480b1004e04e48398dd5214a3f7c098813b010e022485a90cb02c20be448490a71d8639f470580ef01da02f415b80710eaa1b9a17cc027016204e46ea90cb02c20b6c35882f912ce431c14486611e920a340f386690d3e37fc4d88823202a1c6c22381889e930234043808b011239f47a788b1045602544dd873b129d0be612d816105b619a435882f90e23009c85a80b102723754098813b05c60b9401e84a10e213d1e1f690608e23022415882970d3e234c146821f042e3d2201ec08d010e01f401480891d863d7473e8e0b052e00f402e80bd00e23d1c36f82150e221f2c7b283ed0b6a3d62865c877111221fc250867f056221cc1468dff03ce222c43782d92116173444950c78562237a859c75f059142c60468089215f10dc27650ab92c612844cf50a79212128448a50a5804e02c40e18130a1371b742254fdf804e02c40988fdf038621e27efc027016204c409c84b91fbd425636d880a91cf239c402508d9de61122845c6690d422054843c7cf0fda190c2b84fdf920202c40138139026212ec4a3867f0cd20ac446381c920e6250c44f89371bfe0a34170893903ce087c2e68fdf126212846ee88309fbf3b3470d893306123f7a25dc68b0976411a239c63d0c9211ca83bc22b2209078e0f181e50cc941a61f882f70b3a0d2a831c24f035a4242081c1030519143e296850ea03f06cc05d4fed83b608ca7efc6af20293efe0338fbe931f10dc4c74fc78a8a15ca7e2c3b9076e39327e1c62d1f831b6c40d41419caa05047204fbf80d612227dec4090d7d16561f3859506913ebe2da82149f5b1f244114fab8c1e18127d2c4f7033d3e8606280c91c853e7636686e08ef7017c3bd4f9187ea163c1a24f8f836a035409c4f8783321aea7c1c26b059d3df63d187d31eef)))) (q (q (ReplayFast.packedGroup 6 0x173480a856f03ce192414680e1089d3c6e12d803d1c1611044a58669011a022c85a84f109f642cc1158fdf110a21ec1c790c71e353f7e12d866904560b6435886b50ffe1d1486c8fdea167382c220803d129642d427d84f10d72096c33f82d90cd21ac4859808d011621fc4428891084a4392859c25b05b219a435880870112437c4ab8e99012a397435a82992165437e33f8669011a021c04580290112012430485410ab6085401f90df012a20147fa8e710fa2134c4b189a913421734876c30f0add437e4a48ff5084a253285ac6b904b619fc16c86690d620234045888912ce42d427a899f084a058486f89bb21cb18242a08ff4a1bf096c16c8f64a16b259c444825b05b219a4358803d010e022c4a780950562237c85a89bb04563984863c2991d2542d635c808d0116012430489b10cc226fc18782870b9a079c80a494b8386071c4a589149e971dbc73ec7a50891252e159885a8883382c01e8441129639f47a581c31c16110401e894b1cfa3d2c70382d90cd21ac444288230f920ac44398f69020e198c32e90b50a62141c28484c50916220a85ac49300f6056a7a5cf4b056620ea7a5c087011214040cf810d05660ac44214e7d807a252c73e81c31e96128485a87a50f9214c4283808d010e022415982b11086437c0cf84eb01c2431a86fc50309ee066442788571bfe109442f830f0891431e225842510ad39f643f90b50f9239f4250808d011214c428384eb110a142444190a78d221b0a73ec87f094242d43e487a51cfa13d443d8535081e224a73ec6b910fe14ac0468087110a1414212844906120f6c2068534929714ac16c86690d6221dc4a590a71212208c3d287c91cfa070c4234e7d811a021c29a85310a0e39f428184f7120a24442128ed108920ef41db813d1cd139f604680870112067c27580e11da224424a5c087011214040cf81c3021a211c15a88c48883382c16c86690d6211044a589090d6a2034703871d0f6624440b090ad121a10bc8638e7d030614ac05881ca9cfb10bc0438089096239f404a86a71209431e24986a71f5f241404a818a929711042958e0b05b219a4358803d218e1fb440a90df12963bdc24d89610eaa42ac0b090e49def19fc77b86a09297381c01e8e0b0882437c33482d90d62431c3f68815056620343ec867f1296058442b90ed085e1a44258848d0d820cec30a8621135226942e685430b3d252e703803d1c16110486f866905b21ac486387ed102a0acc40287d104b619fc043802901121ffc4a5885721da10bc34884b1091a1b047d786211ce226a44d2823d0b9a3dda876c98309361a842e689a89297381c01e8e0b0882437c16c86690d62431c40687b30a5602cc058808d010e022c0148089215a439429486c30cb21a3c30482150c1e39c404a894aa1cb382c16c825b0ffe19a435888050fa220343d9803d010e00a404486910d821b0c3108507042a135c7388649047a15c477bc5cd0b923bda86fc66905b21ac486382b3101a1ecc35a875f04b619fc0c1852b0052022486f8e0721ca21944d38e99215a0b244c9842f09621a4424686c11f5e0a5c14c8eeaa1cb0b64358880d0fca02cc058822b0a8a17bc30a814f829e1b1286fc2d90d621ad43a2880d011a02244b9822b0a8a1ffc36b81610842258c381894921b3025412150c784b614ac33480b1010e022c15882b3218e436487290df12e5439615982b121ca23b443281071bfd439612d852b0cd202c4043808b21bf08ac78f8e930d3e0a642f28f20a1b30b644b589cb1c0e08ac4d081610ffd431e046808b009225ac42f88e31ed2041c33186610c121ae4830c4c508b9110670584a1216a1e9401e8441218e18fc33f867d20c2112c224890d01d20c2442390d380f6177c25c90d186ae0e1a863c4a10d620b6433490c712321fb440a86a10b9a249a863c03d09421ac429582d90cd202c404680870116431c78f89cb13a61fb440a86a10b963afc4e44f1f85b21ac487b8f1ea18f128429582d90cd21ac401e80b1010e022c35a87ed0ebe205478f86a10b9a17244f58ef7811a022c4f08ebf8ab618843054441894242d43d28441030602340438027002e022c04480491dee09dc07781190896108415889231d7e08ac3818e49012a241277bc5e5094242d43d282d90cd21ac435a875f1dee23146ff81fb01c20a1c22886610612161277bc08d011601240c1852b05b219a4058808701120acc78f88ed10ca39e40fd86b9050e3bdc33184ed1d313c7e12d818305b208ac74982cb0532398478f81851d62055c0e54e79811a022c024856711da39e40fd8661050d42d616c86691df31ac44114e79811a022c30489cb21a623b2705c6690d6200f444e867f1c16229c77c886f05b60acc158883f1132434445884a11cf2228c86390b501c2239a869c1fb0b0542d635882db094239e445190c70cd2023404482890cc6197438188ad02c2208c3dd90ad09ae22ac28389c69cf319a441187ed100a1e9440a87d10d42171485a80e1051a37fc0f388b3061e39e42b950b58896114485a8309061e1ae47ff88b29def096c04482c91dee0a5c14c81571dd6085c14650d1913a0acc0e4883ea19713c47a750c7811a022421084250e0622b277cc2b3038620fa705c89d007a382c159883e9c17382c04380891df221bc080819e9df30b6c33486b10d6a) (ReplayFast.packedGroup 6 0x15ba732c6930d85252e170894a9c170e841ef489d8aa622726dec7930fa9252e04a893790161e441e2491fa05e1fda48ac6170a9617b2484c31f065e00ca480c18f208a113a43fc019219d21ee046808b221920d63e887fc807b00f4480889f20b2251c334867f12860ac415988c7109620d449c85cd121224c443d86a1102a21fc14681c303ce21e4170908a9213173470381071ed224cc14686630d5e079c0e1887905c2422c80a84930612117a43fc79f01c203fc43c82e10fda1914225487b8942072449b48358cd20234045804903f637fc4a0828701c203fc08386ad0cc6198443c893105c220143d085e5011a02242c2858306121ae422784ed084a24ca0afc32b070d00fe14c8f66807b00fc049803c812303a4241403d807e071c0af80911182225c01e84fb106a3d3c4d6483591820b640e3889704b605843ff8f6513dd1ffe27d887e85c71074806403d807a0234043808b005202244ae809505c608ac4f790cb135a05847388ebf04290b8e043808b011239cc0b090cb135900fe048905902be096c01f87ff1c0e26b4460808701120b8c44b8501033e0404086886d055e23f2171c16105c51ffe046808709fe1ffc4f7860f064e0f7a3ffc4ff1c0e26b446082d9010e022411587ff106a0584337889711fa04340cf4835845613fc70389ad0cea0b6435880870112202c3ff874302c2225c0cf86bb021a184447e89d703d6090201fc09120b2230416c815f04b61ac44bf866d007e20d440587e710f627bc115888313ce1a3c36086150bde15042a289d70c223b0a44ec5d70b01220e341854b1fe921ee046808b0c1e18242a0855b1fea1a0c4f34835811a022421084250e0626b201fc0b3083e00f4048815f20b223044e1887b13e625744bf866d011a021c015801701160224207888313de00fc02489d706720c3c41a488384b6220a43dc95d12fe19b412d803d011a00ac00b808b13e6103c43d8339009227bc441c22b1d260a6478e487b811a021c045887b061e275c02489ef04563a441dd8fa890f7021c0458e9d1f4608f410b8f70906b104414d8f848d9b124c80044bf8a8619ac7fa44bb811a022427b84ea88831a1c26590468823104473583b71cc910461dc83bb1e650fbe34486a484bf3cb414d8f7e844f103c832415f81221ac404680891256227416c815f122a089c4888e07121219b441187a50eaa243412f8f730a0e038427584ef09ee198c43b828901de231212fc6b105b219b424a8390844f245444e82d90d62021c044822710ee097c28084af033e24340e1810d0a12211c462849d0cde0e467d6853084bf089c43b8915113a0b643588087011224243369049121a097c0cf80e104c33bcc7b9425f922a24342848909084a19b435c8503120a415c046808b0cb218247fd8922844f02c40c18161044e12ec0e54227922a133c44e82d90d6202cc05880890a52243485685090f7636f4411415f8122024c49540c9897e4002049c687098e411a048c03d1c1611044a580c910ee24540af809121962442048c90905b219a43588161084a1ad4406871d0f661f9438984d71f5e0fbc0b0883505b2021c03e808b011213ec493887f124608ac1c88e731dda1ffc04880930356192c130825f0bde1b3430c86f082bf381c48884f90cea0b6433486b10d6a1c743a2815f118a1aec113841112461dee115824088230b6433486b1100a1f440b0808d010e022c04480490c1e246449389050b9a02547bb8e7f0bbe247a113c16105b2079c143828d04aa03843ff823d0319057e15a81c9108d03267058441007a252c06482271c0e19a4159815f133e072442b415f84b60b6435880870112058435a87ff0ebe057c164823d052e0a6477582171dd1089e44482b3039220ea064ce0b088200f44a58f1b10f6032420889670456096c16c82270ffd1046115825b05b219a40438027002e022c74987ff08220a6473081851d620724089441185b2096c11587ff02c219a405880870116267c3aa8987092e3c7a064ce0b088200f44a58f1b10f603244dd82b111be19dc20890e9129d10464b3808d011626ec02489b1010e00ac00b8029076a025418783391cca0a6c4df8e870b9a08542ef8e9e8193382c220803d12963c6c43d82d90cd21ac40438089019225cc43f8949012a1ad43af815f044f05847a789628193382c220803d12963c6c43d82d90cd21ac404380890192089c4ab80950d6a1d7c0af8f4f1d31089e33f866913d61fb440a82270d420ac42e285cd1396184473c4227894a072443240c99c1611044a58f1b10f619fc16c86690d620234045804910fe1fb440a80c912b225442e686a1094a072442740c98cd20b6435886b50ebe00ac00b808d0116012443f8339007a021c044809502be05847a780c882bf096c72e82990591032604a82d90cd21ac43f6881510461e4c046808b009200f4043807d011226a44d0830f1dee3a3473283c51d3639dc2528497044e03241f2841102be1dea43fc08d010e429243dc08d010e222443f8fdf10f6220c44890a58c1e4292441c25b0cfe0b6433486b110461e947a7822d110a220c21284971fea112c2a282b101c2222c6ff88729fbf0b6433486b1101a1f947ef889104563d3c44284251ff63fc428386150d893f7e16c86690d6220143e888230f4a0234045804911160c3c15888731126)) (q (ReplayFast.packedGroup 6 0x5ea8bdc64d089545e62e6862ca2ef1e8413e844aa2eb057416851738f4a113a8b8c5430b8e3d728b7c24f0ec91f063d987c0a2db0d5c89d476785ae1d9a8b5c11d08ed45a659980ef1a69459e3f987eaa2cb19a43368bfea2c7154c2eb8582a2c306bc05d515f8652161a57dc2d705be2bea8aec2b11909456e1588c889be31ab46f8515995be0b6c5ed5157902a1a828a0c66b228145561588aee83c3078411c51538d8a1b0c34786caa2a30ac4632514f8d0e1b0a8a6c0cf0231452e1588af4a293205c3505147893629c28a2c2b115cd450e3f38914a2831ab48a0442785ae109a8a0c5451be1109e3588426a0ef19b416f80ef20ed44f65ea82db15b144ce35886ad17b1443e25084951815207e060881ea1c70334871475b85b21d6a831c06120c5143e1f4850e8b2b03042ca433d83560cf20e7c1b7039d1536127854c8b5710242d546d581821b5285cc67d2265415616d90549e37069c78d4e0b89ea382a73cc6751cf11bee0d586fa90130fb44044511835a1442400c0631001429627c8dc89d2313cc748439387ca0e4a838c1b7221d363e3488d8ea0db171c7bb498f89ee263a4f2c60d13c93c7e0db8f1e82ab06dc0aa50358bfa40d21d7c3af075a10c47dbc2fd08c13ed60a990209f6716742e94fb18c92136a7d3c66305a93e8e20580ba9f3f103c2974f798cde1ac416b880a9edb19741674f1d85ba3b3e0f582449d2305cc8934e218cba0b426e6cfe90485265613582a4931303ac24148b5895a116a2eec5dd07dd17562ea90b48c631a3c360448989721222038c07100d23de40338f1d00ca388409f80c5853602b67bf884480e30314056806b00ce43fc05b8065070604ec7d380691ef201c42cb8fb50b3a3edc2c58f1d1c42189c7cf822d21ee093c14f81a9223241c439d80bd079a3a42062c0ad00d601941c183091f4e019c78e8fb108d601a47bc80710b2e3ed42ce859b132a18c43fd87cf0bca15bc4c440ad80d63e9c0348f7900e2165c24984c9097202b406289851d0e0aae40e81238f9214d2062c0ad0992124c0358fa700d23de4038859d1f6e165c0338f1d08e23ecc35e8f9f053e0aac48990df103a3a1a056c4cb00d23de40338f1d1f3e0a7c151892880e301c405680671e3a0194710813f222d02b60918071015a3ed42e6806500ce3c74710813f10cd01c603280c500d23de40338f1d1c4201c40ab8ece8247048c05680691ef2019c78e806b053622d448b86970552277633085be916b02b43478fae8247048c6e689c51eda07ec47288b505ba27727b6c065016e01ac056838506523e9c71080251eda00e43038fa9075a373e2aa860d0b053736056898d1f692776056806500d237346e7822303ce3faa091c06500d602b41c28fb51c4202f47488123138a26362e689dc8247005419480a0815b03140358fa700d23de40338f1d00ca02b471040c580d63e9c0348f7900ce3c740328fb10712429423585df13c626347df80c512da128428b89b2818b415c34c829b123502b61ba8fa301570bbc01d829b227a1b7c3bb9079068a02b41054071853604fc06280372172048c05580a5041641b403850b9806e1c1c80e90670dca082c05390b8a27f0994168434785de0d1a365c4050bfe189a2e9c5d30d9544f609f80749def074477b513b8d2210dc28f8486a273147c7b0513780aa0462668c5cd0b9633426bbc5cd0b9635da89ac30f1f8d44ce24b842308f144c616f82e1169544be27c845c9bdb051c6f6512d954a29b41878a7ca25734c41878cfe9e3f037478f5129839a093c1025127886213a2892c1b70235448e2af8032a2431284845439385e20edc1c9511f83c208d20ecc1d9042937d66fa813f1d71447624c849d093e349288dd11b12ca126c4af511b8942125c4c25119816e01ac0328025002a179419c841f0705445e82c886a9ecb16747b2504d816e413288ac4ff08c1444e2128448a2231f0c29a4fad9f5a14d2887c4e502f544360d584710249442e27a83dca2131604883c65f08c1441603580690d2a16fa36ec6dd0d4141fe331865d092120660e88818a05f092483f4e318042005433b8675022d379e71883bb1bcd0756349902e83a707540e986d6a1ff197c32c848ca1fb19dc7fe45c18a8615ba2dec5c10cb216f287dc3a10c0543de3489056a1e322fc47c81eb13a943960f585748ba7004400185d2a1bf1f2429850cf821a072a863c6df0eee0d0a85ac6870d4942ce2118448a14b01ac03285e70711415e0358067085e1232826c60f0c4d049e1068705024d412634686a4a08f140c0e5503b89ee1aea817c06900ce09ac156500da09a11227efc06900ce098c1544faf80d601a47c2c5530b7d3dfe034806705451c862118721207640ca390c0eb1ee507c60e687790efe1c8483387e303e2082415885d08ecb04fc3b246cb8d96081a7b8c26b05a13d9e0e68f6584a2081a40fc4130f33207c3cc47758eea1e127a7c55b0c153cce17e83aa9e5b1a4c3604f1f89c6060278dc4d102d13bde124820c9dd70cdc02a85869dd310142fd83050759363e28b84ab0a7e10bc6c784869d87202c3f385ec9d631f9c3dc4e9f80ce04cc01380ba9d3b283404a89f89d3729242e48a469d3320543e7856e9203025417089009d1b1a3c35f4e878cf61a8273cc42f1cef1a643324e71870e43c41c54e6b8a8a) (q (ReplayFast.packedGroup 6 0x3f8c28390a718e54bee2a98584a5f3241497c815d20714be693890ad0a0e429c62652e18d5e19cc7b8815d10461eec93885071b763ec28efd1df05ba492c90a51dfa3ba1094357866f10461eec96291dea3cb0d5c8d851dfa49648d28eed24b22b53e9e97085d706ae1a542df8487223e3e9a8a8c69725f117ce94485f323be492c8a891e505ba47728f2c38f0cde1abc41187bb1faa20343f282b118b6136c063864923c94be61ab85bea3bf4a2492591de8be74a248fa8f711f06057411285f2a5ef141c85352ab8566070c51644db89aa4aac26d52f58566070c51352f397720acc978c1c314514b161c792c51fc54bbe68d866f1a2e208c3dd8ce71a660e3c7ea8d110d221f24976c7330a5d4bae16e91d8a4e3109426b4d598142067a5c4d2951a3634cc5c88ce705ba0e3c7b892711f0517ce5c482dd0be5344e35786ad1ab117ce68b8ce51a2634841c785f2a5d318fc84652e783fa16224c7c51f131d345e35786ad1a2d4b962ac81f50b0d3d7e2f28f5ea5c70b743f652e18cc20b4296fcd5b084a349296ec3fd25b70e6c1eb52d997e626d45f852d78846423296ac271059d4b4e033806502b54b4604482d0a59f0ac448952cd85622832538ca71215a29ca965cf7102d604cc151528f8d0e1b0c821840b0a5202c494749b5a15a14244da52c9977e4b1e1598a2ea58b1354955c15d25554b0e2a586170bdd4b0635786ad18254afe33f867d17754af629787c109b14aee0868288a56b4ad451b52b98566231295bca3305662f0a95ac2b3178d4abe032806b016e4aba959d2b1145e127c60052b1894e126c51552af883e0e12956ca21093a2e5a955c50725314aa6044808b05a54a9e280845d0cb64a9636186c108164022951c27100664a860b782d0a53f3dc40b78f71249205ac099528986564a2294ecb9d215a2e5a138c27104e600ca948c089010e067a925c26b0d26492a944d29125121404230929b83224a5e169808b20714a2694492972533388436152978a0236ec0c88460a52b1abc3568d64a5271abc3568c7ea34346841ef52919c0e05cc81c528f836e40e2946c1fd0b094a262179288a51719f433f8c6ca49309ac349924905594a26331865b250f0b440db852908161b027d8c26b1f621a4c81ac2cf206a1992942c80d0f663f8a941c2b1056a292a940c2fd075949fe1578c8ca4d30ac493448b5885e140445a527d885e22d293dca95202234f293cc4c3200149de2808101098a118a93ac6970422154c2ec85baa4e70ac4640527182ba08942f9526f8842116a8c0c611230149b633986111ff949ae15a8a42a4d30ad4522526784d6492a8f4cf830d3247a290bc6af242d499620780950781498e36c8384a4c302546cd45e38bc642d292fc1eb202949763db87ad2065496e3d687b6a2a7454c7b652598bca160292bc19102f54956027809ca4a7190c40547198e321c7481b86b50c8e0a0a91fc2dd03d648fa928d037249f192c141524d85ba2b22925d1e9059d492688f82cea48f0ac4922c2b5148d490e16f82dd1581490624988318cd220c291fc805246340dc3e88283246215ca91ec2af18b148ee1588af0a4730ac491bc2b513f148d61588c4ea46715640fa8582a4630c2407084608fbb0a5c3f587dd0b4148be279843100b20154230522d846a0b3a915c66f18c2480c5a85191a322121a914ce6b1cfb39f43ea5227884a48962118d3ca447171485a51a3a3461a82910c2dd1045487e1598a30a43b03ac225521b8ad23fd290cc30f2119485e212908ca42b0ac45ab521385622d52901c2dd2405484613c8ff4a41f01ec1c4520d8d5e1d2a905c095031d48260bd9207805a08d2902c4a11909480e0f591a8a4031f8c3bf51ff8c9a0a0a8ded1bd0fa947f60ba8dbb09d147ee12b86830dad47e633d8bc292a7128460d43358b12160c19a8952a3ef10347d651f58562317a8f9c697055147c63368c6d0846239a8e0c69723814236336908ca3db19b48f68822a2f740dc3d0917b050547be1588c90a3db1e944c451eb82ba06228f4d11f132936f61e18dbd0ae5479e35f91e58c2a17b28f1c051013d47861588c60a3bf0ac462551dd85622d428edc2b116b947661588b4ea0ef025483b51d7892e128469f51358fa244d28eac2dd23a70ac455a51d184ae0a0a8e7c6b5012a473638e818ea39702548e4cfe90489471e04a88230f260f0a8e2ce75050546fe3ea87d70ea21e948df8282a387172474351c1842216fa8dfc64d089d41de0ae9076a37b1e9422851bb87f20eb28dcc74f0ea21e9435a8645089d3bce7798450a36f03bc47351b59ada12546a651b3861e42ca8d8c6950b7146be181840107593db67b686c2a35b06bc1694b15892e2c528d5c4971a8146a63568545234f404c2b84ec38d5a151476151a58d2219928d1c8150f6a3f52270c91509c2460a8d0c3b307f20f828cfc2b515453ede046803302223eda8cec531204f409c350486189fe0ccc430519b8562324a8ccc0cf0221465e334866b18514656334866f11f126d63da89b4a32700b40c051918cbe16e28c7c1bb0175463620e853e9f631a4c3634639856231fa31bc7a50fa917ce7d886370c7217cc8c5ceb109b53ec64068df10f663ec28c4c68f0b85461e0f281db0b0546168bb87b6a307172c7435181865222728bfc5530bb216e28bec1b501aa) (ReplayFast.packedGroup 6 0xb7447c80ba91a301ec1c34477a086263c3978c1705ba07ac4c78d650a8a4a54348866b0d86031c28386152096201440591351d8610343e8874319e20e3412384770ae5233621292889023149435f423b8cd608ec223430d81e2263c3488041061a1cbc94b86c302ba1b0428391e910222d441588b3a902320445dc8c6514e248aa408c6151a2e0ac45f988cd11a22ff42e68bfb0cd608ec4118ec31cd646a43dd838f008e07a440884d6847718b43fd87cf0fd23d4c11d901294e3173463347c180f64342186c0f1131e345c348866b20862e446998d1b061a2ffc16e81eb0d861b042838615100a202c761904b0fa21d0c1c6838f081a3f1c673824708ef0c24281808f07b10c364c78d1b1a661a4413cc2650cee4a5c361815d0d821f842838615206a089421090131d62135a078c30d252e05cc0788d13249619ac3978477251609e46a08b93180231b469b854505ba095c84f4279a49603c494b8173061a1cbc23b928b1a2619ac24b84230f820ac46448b570a8a0b747fa827923e11f0694b8173249603c4397847709b72efc0e192c688ef344c33590431ae62e946a28c2125be32342a282dd26290c36078924b2086349462f872f05622fd2078d24b0f8203c4397830d08ee136c3b8c2b118e5136e33582b116a6480c2e68c7488ef128494b817302ba1c9c31c86ad05622d5416e91ed0ee10c36925929702e605741868bbb0566070c515430d89421c9c26d40f18f82492c94b817302ba410c0c1872f01e20c34189cc77055e070c546430d8846048694a866b024215145d88d6505ba4c12090c12105ba4a749908b6082432014411930d0f7642b464140f1a52a19ac6058c1711f623dc6198bc9221e108c28490ad0a8a1a1492d926b08ee1edc186831302421e843f980f11ee51f06925929702e60574335872f263a4bcc68b866b0f822e1c5388b8c970f15143358b8714e30b7441182b50f76070c5384b87970e2d4421490ad26434c343db52f397e62fc421485090cfa126c23b811d24924bca98ed29702e6345c0ae90431a222e4499082dd17fe09947b5929f263a31a289ac66b0d5a44d2990c15d02e64c1468d4241844a090298fc6a11fde3d4a541c4a5092e2a0a92dc685023e496a98ecd111a3629fc88e92fca6370e3438f476f8d0a095c3b7447788ee135a285c0af0f7a142a98cc2571fe94c5e16e8804a62b4c3440250bb811a42ea989c7d120d92a4663d82af15214c4612b866b261a1084918530f892a4b5a986c2570d0a1fca985c27305a10fbe2e283eea61312548d95307881e3eb2982cff72159404e2a285ee9cd71ab48098e6aa607218419082709ac71abc3568d62a6031abc3568d5c9dab202c2a28ed4a5ff0c9c93b52fd823e1a14214925b8a1242b423bd25b08ed4be620c80baa5eb3ac42f650eb80d643aa935d26b24e10ade2808173056d4a3e1c783bea26b44d440250438d0e4a5c361817320864a3c20584b70bb6189a978c66b24054976214850924ba42b2977c66b23514bb620f8388a0071784801515f8c22457a020c72f0bc60102397c72f0fc14bae1598a7ca5c305ac2058528a0bb0e3482e52d988720d3c18352c583f61612944c7a12512112a95ecff724e14aae3d984d6a5130384144526b8f6e1e8488951df86ee088a677c6af0d5a33ba401c7c9100540ce21485092065476e184908ca30b0cbc2c2503986520f5a020c041205b05cc94b4fa7856232724bec9090b0925e620183ac8f830ac462d442d8d5a1fb2020c041085a305c368d24b09b74aac5de442da51201042168bff084a30cc9368bef071e2d2c61092c122ca136c3dc87bb186a1e443f38823081e24541e08c2f047e1a3c3a98ff0885b49b40209289085a492c36887c1084a12844bc838f09b61ed43e1897d1713103c29a497d978e0acc0e18a3692f34bd45db47c191a62f7c81c838f02ba2ff420787c1094e4bc23e0d2d925ee4af2368cbfb11da2fac21284a120720574618840f136a301c34886c30a0e14bc3e084d68be71034283852e81e3097436880f0885b4a2446f8be511ba2fd460e838f084a40e426d816b0f721f9c60f891518361a3c3618fa30d810c660758ed080834a2493685f30082346c6ad83190946070c54a4319a5120104678866f252a2e7416e8d5b1aca346c9258c830632108c69e86910d8610ae28383908633095c33788230f92220c6b0868f1ace103c9764041a512010416e8b91174a10ac251831888572ec45c1838f084a136c3db87a1089603ac18cc1c31441010694a866f10461eec020842508560c6421684a312f110b694a804108560c64212866f08590c666b984a3063110ae02084250cde4a5441187a5089603ac215866f252a208c3dd842512f34b140e18a6e885b208c3dd92c519e910ae020866f252a208c3d28425089603ac18cc1c3155d010694492950cde208c3dd87930ace2e246928c691a6625e45c8897d19ce095c1c78fd51a22461497783bf0782124c0208fa70c9210ac2168df1063208a48164fa79a66208c3dd8fe31ff6220c0ae85071f4e34c28c2c40f1a6917ce2f9924b0562070c93547718386290a2f9d26d0be610948ef84a125c2492c9759185084a4b148ed46c98d921dc418b51db85ba476a970d1df084a1abc33792e110460ac43dd92f925fa0574962892320714bf62129271215a))))) (q (q (q (ReplayFast.packedGroup 6 0x497a8f7c407071147a68f48497094a2a22682c49f14f929ce539849f1a0947b60138eb0970b2e1424b84a514292e165c2849f142547a6686849f14f547861a78388a3bb2e445cb8499144135766ae87cc82c712340b18486a33f17242e68c2ca2b705cc27651238cb61a9a85dcbaf03d630ba84fc5450bd941ae20290baa08710741c14fa79f4e30c269dc425084634ea31cc639182511de2598476a05b2a441434fe38c261aea758c017022e4a426aec4290dad34fe5d981eb18691cfe39f82448d134aac40645db80f613241c544c78d12131c2ed86a89a5341ac8364d15838e01025d0c5190d89276621284291a2108ee2e3861704751c9e15a8a968e4b140422e43cd952e127c69f40f19d623f8a020c121008203c482187251ad905ae8ae8c1881e304848218041079a35fc07884a10936129c6948d4920222a8a078c041208604841e68d7f0e5e3094078826b23dd03c60208121079a1cbc61280f1208635fc0b58d492022467a0b5c04102420f34078816b0e4e35720b5c5010082410c09083cd1afe10c40b98e9109da100c0b5810d184a27643e043cd879a03c48088041174209ac1328d15024243421e6c3cd17432e848f48ba11f06447c07892a1132a196c280902d25952e865d0804101e23454090909f2022434284fcba100821f0468a8121213e126c4c7509fa13e1c9c4c7c98f18dd418624d9060a1a343449228bc0a1a30ac490f509f98f60ac46075061894e2a12820c49b1a113456020812120862eac3978c2905ba19bc07885010cea27544eb86ad252e1aec0ae81731abe20343d990ad1a9a10bc68a929b0c264c0c23049d98a0209ac331817313b213b4201816b02024a0a816c10120c13c0e0f582dd238a3f1a1dfc309077d048678181209fef0ac415a8a3e824304841e6c65d205a0f3226cc5ed1d621362781c12101e2140432b80410d763e4c3094e798cd648fa1e6d2970d864b84360416b8a0211840cf83cd075d04860b581211cf2410c8ee8d729cf339e4090816b24963c0a7d8c5cd19153c0e0e192689cf3048482180f102d639e48088a9f23d249fa73cc16b0242410c5d282dd0f82356c6898d450852492c64686850a8a19ac98c46d18d5a4a122afc6950cca0c4e2ae912285ff157c10785be84f30c24937416b82d6048407892bb2496136a0eac32108c105ae090904317423082090c16b02420bfc253849b04f203c41588e7920220754525416b82420bfc253849b04f203c433a831302d6070c50a43138cd60c4a17fc6d104f20bfc09080f10cea05ac15887271cf3492c6394dcb856a4b32368c0f10cea05ac13c82ff02421b44925872705622d4a368c66b0562480c2e6924b0e4e31d213cc12104f20bfc2678ba101e219d40b584930da24ac213cc1c3254209e4078867502d60bfc5d08dcb17761c9e168815d0e4d372e5d0812105fe0b440ae872717330acc5154b8d856628da189c69f24050bfe17f831301e12e1e2a185c923863fbc2b842ff81e21f0409082ff09262e34368c101254d0bfe5d081210f821b449258b990c72484c0f582b1213e4c7a0eac1d51cf210bc80885010cea1a649688f8324922e1c7d881e508f6042c22d82ff254504860788121062719d40b5c42f1a290486925816b20862e84168815d1b96057418984cf085204826e5cbc9181649740e18a3882d703c48218ba102d61f0460b8dcb23d2320a6e5c465055e49ea68ac691206a031a0b5cba1208603c43e08d650a8a34f44d58b9d252a14049688d1503d60b74168924b02d63e3c1678c83044a447c98882350fd6076c0e185ef152a02ec30a811f0d8a1b0477f84070d1e3c0c2ce8d609a2b410c3e08c1697434aec0784b998cfa19fc6354b8d8936129c5404b8b895a37525c3c50124924a7c2178dd508f63ec2548c1f303f200ca538c697042215741a885be8f8305cc168447786ae0e0213ccf83223e499c34c92ca81e30104078827908ee1c963978c190562492c642447784f203c4020929702ba05cc23b872f2496128453886910d86141c25087250f8129c65388c7b0e4e31ba538c7c10e4e263e1588c028f83303c0e18a9088ef0104078929702e64c040ae82790cd22e2c68a872f17ee0b7441187bb215a34248f491e0861b12e43e0427981e2410c0208d6d175634b46bf866d0d5a1cbc61482dd252e05740b98d5f1fee42b493892f71a9903c633580f10d22263c1868d1304f211dc94b86c3018e0574283872f23d229c45d08b4117322d5c2a284250cfe2e1a538cd1314e22e325c3c257208129c630a8a71170d2e368ad8c1c970f322c1588c1e88ef09e4078830d0e5e2fd48f491f484f303c44c7830d0d22410c6b989c31ab61b0c13c8525184247a464682af170d0c36078898f0d220c34397847709422e3494b86c323d205742838dcb0e4a484a6e5c4a1167e2cd4938867f0f6e2d2440b8dca971b0c3423b80f10e5e263c348866b252e1b0c8f480c702ba141c5c682dd05624a4c95e866b18fe480c84fc5cd19012e3694b815d09422e34392c72524e12e36960861518263054538c5cd047511de078830d0e5e410c23b8b4b1182263c5ce8691252e1b0c0ae85070a4a49c43db87a106322e1a23bc30d01e211dc2129043131e4a543978691252e1b0c044815d02d6141c29284d70f7629c25c3c1c310d6407a538c66b1046) (ReplayFast.packedGroup 6 0x25445f4859881e27c2370c299052e3c4a34cc021002a1b822d1c2b112350aa608c815a806f41644e08037130a221c46e82a90d324b3a154d0591382168c44388dd0cc601a403382a9259d1b86370815a8b47221c46e9059138226f42d189b3006e26140358067091a124c49a918312ca20543cf8773133a109415a844b10b203bc9964887a0b2270401b898500d6019c4dc89130566216475788870cc64142443ceaf20b2270401b89851372244c15988590b4626cc4de85cb0cf619a4035806720b60a1c7b589af115e079c443906d05c21f4c845880b09261abc998848c9d5f00dc34889848ee71a440358067086e1dca733c4ad20ad26e634c8fde926b00dc4c29059138212c415a88588ee7147c24845a3937a177c82c89c1006e261434a806b00d2019c03291051f5e088c2ad90ff126a26bc0f389b90926244c2e6867f263d00de3b988dd0b4626cc997877311ba01a403280371cce088c0fd89af0b4626cc03585bd0c2a41644e0867d053626f42e691791f161ff423591489ccf168c75a47738b4626cc03580691cce244c49a85df258d168e7578f7f12261dcc03480650b46088a757c77320b2270403480650b9226bc75788dd1e7f07ec1114eaf9efe244c733d059056227025c3c4c5265124d603480670cc2196415447738ee64caa40fc6b104b21b5a3b9c773006e047c42c85c520b2270433e84650562237407f828d2036221c0838935115e0b8488d87d98d6220c23b9c5c50b47079c01b9059138219f414d82b111ba07ec4d785430ae21f343e987d91036168c23591c286830dd4230429d9b663d0435e8f2f1e7e0a742368806806f0d042499059138200dc42c82b3056a244c46e82631fbe0ae482d869703ce26bc5c389b2806f41644e0806900ce1dcc40f8341006e055c8298e33122624d414b82930d6237fc1468289135e079c32e86611cce17147578eb58bbe26ca757c341006e41644e0867d0cd2166c7bb87cd098a1b5c21189649ccf41644e0806b00d2019c2df89b30b923cba40fc34120b2270499582b111ba02d40358067004200540ab81c31d6a38cc44381791de202740c28e668ee723741588772868341644e0806900ce0d0442c82b30ee50d0601b905913821194033834122364cac14b8f2a8ee70a8c48946e1838604621a0c06700ca056c82c86e1138100de2329059138201a403390cf006e3abc1a08f1122361b8608388dd05624caa1a0c06900ce00dc7578157219d00de0348067219e04ec0358f0b00ca37e482c89c1016e038401b815b0926131403a89650dc21ba421187730f360d0478a8223103e0dbc78482ef137a107c2e690f4903f41644e0806900ce3c540328df900d63c2c6d783851e1e0c2406083e7082e17344d7908d03f609f446e4341a19e019c03280e102b613144b280691bf200dc0358f0b0bbe17941bc8375136626bc7878f0906820c3c40f50cf80ce01a482c89c108ca216424f8f11099a2164033806500d237e482c89c1016a051415a8eaf219e23727cecf9d00e541262f39048a137426c3505331886e2672997c9130d2e3f7a996c1c3110d4cae7bf8912a6530cac7a15327861210341c2521386562272345c465223625ec24a89c0896b1a2c25a515b89ee456a538c5df14e136de3088db69c17183c705519789ee484a7a1c4f31e8544a633791969b1f13e46c748838d5a220a1edc66b07210f661ed86b907b13d9614b9128904f16744138f64a64b19ac3f6532386ae12e41c450878cd6421a990c0e911cd12d625a86a8a63b19f424f86a0a63316049198908924309a4144448389061b0c241892312421464981531585a6036c0bd46cb898244ba241c1c11246248424185190175120e3488c730d0e327c0e48a4b093e071c579868f192e19e432d84830d8a32742e59183102a4c5436584e7252620c41708b5ca62b1a1c64f86690cba0b3c62286dd8d620b6c3f6448389f213f429b8c6515e6072452580e9045a1b0c8a78c730cf21a3c64f84970906325c64e85cb0db94c461cd84e6a08b1094074844b208a4152982c5cb10614c0e80f86c2a5ef0ffc35f528d80f604b425c815a84db09bc13686971f5e154c5388909251a49ba2e1c6051fe6170a1efc087011a0f7a979c089011a13b2970c65b0cba037a96fc557064a1602965c6610cb20a9a183c4f7060d16ce2d98664a58f1a5c2df4181886210d40c05017835e060221cc057022d0c1e8589017006507fe21c830681f307fc07c44278456109a956d2ad17494aee192843308c1464e8c98232a42705c49094e77886e39da0dac1b50265380e0ed82389beb37d40a2813d1c054ac60da80d502614aae16e82d716d143e616b90f8a54f4a2c5a552a18cc60a228b2c66f22c920b641682a2a02f13dc21f8171202e48964bc84eca02f13dc91f84e9075a05c480b41f793b2489468d416d82da13a207cc1f724f603e294fc69724de199294ec7e50bdd4a6e06c8664a5172f741158c3281f303e4144528581f200ca93dc26704d200ca937c26d04de00ca717ce0508e238ba933c507247d06ee0cf81bb0301497e09682a281ff03fc146525d8cc60a9292dc66f084d492e2508c38a49303440698664a48b09bc152523f89ee139a915c0d70919484e21f84e8950313f435d4a7394e6125c2528a80a3eb0054012806500d60ce41c351f185ba)) (q (ReplayFast.packedGroup 6 0x118a178c2f1072a1dd418b49a3885e268a81ed0b3084640f2991c66d0cde28a2967c6110b114b1e06780d309d14ac62808460a3bb0a5c8ee52818c1a496292ecd511556126469851dd849e082a8a4c65b24b920a62cb824f10513ece1fa8fb2a24f13fc23151178b9a39aa882c9d7118207ac47e50ffa492044287ac1e3046543862018f32a19f12f489750c181b204e2760c38f1d81422e1fc9280a103025451042c984b60b2282bc1b9026d414614b8efea00f0a5c72f472385361c8a0dac0d503693ebe200830306b53e762c88f670e621dac2e741f18b2e07c41a24305860a13b4274858512f30bf44bc48878c1a221a30fc3f70c3d3e2e1d087029ef713c428a84e89703033409a4b7b820e0a32450d22317062e042e68b7b0b962df44508b390b8a228c1588b4f04db084434b826d05493d5628485309e8308441114f3d80b242041004f3787ca1052789c059040122862e288a1216a2e0a450c8a116fa172c5c048a191422dec2e68b809dab49ec01980f5051136a603d93229143171445088a31b513b2e34982631ed60ae48298f6900aa401c1534eb98b9a3ad6335908b0c7a18ec8d34eaf820e131422f4da98aa625f682d81fb04d2099c4be4491a5621242182c65f09d213b418289788757100c1d54b85970a47724e0c3b70c5526f616c932493670844151499d8bbe088a49fcaed05622b5a489c1fb057123c61d484e691c319ac76a48dd835e05e2464c29b218122be1f682f706851bfe0d586fe8ccf18342f28666910f1554302446f881e412a14ec8c9053a27c402d8887115e11bc46e88e111cb18342aa85e51ea92386464829d110e005438b88af08de070c04e803700b6225416f88dd016e02d403480650046275487882010446171484387fb0c5a18cc30a840f0d7e256c29483271c152376337806900ca005401189ed117e23744ea8201127e480a46ec0b70bca3ebc31386c0853b221c46488af08de1c5c02d8037056219f424d8f7f053923562799126853b01ac03284c5124a0a7440e87c90a6a103439088cf864e0e0a457c99905623dfc485446f9192221c38b805b006e1a2c7bf88af0cfa0ac4483846f0f4a2074492829d8d420a742e285cd1f5e245a457cf7f12f623744948f7304ae1e9c3a888cf05060b7c45748cf80d2019448948c988821c5a443c8f1119e23547bf88c30d0a1c5c01b806b00ce0194262900102b623e424d88c9070e114c44348c980d601942e285df0bca1a8447288e1102a20742a187cf0f9223242b748f19efe230c46a871700b600dc4ce88f10b8a125434286a1103a1f244d7c7330a6123c624a806b00d2019400a8023216a23e411188f104023ebc47291830b96205440d879f0db642cc9938632933b110447c4717933a1c5c7bf88c28e2f267442082b30e2d26767bf85a3133a0abc88b499da0b224a24c2d0e1255d259605e8606927f17141114935855e24a2489c1e70446179487847c18cba1f02464c9650a69209e1fa81cd104d21c61c6860290671ac4356893e8b3307ac836405b8b3200dc02d8691106621c4464490f82c242b2464c68f0d262322419c693006e126c41948c992260a72438c05b006e166434885070d1e1a4c43888c90936142414e88150f3e0ac4487846f120e13cc49a865b016a008427984e9038605e249ac65b11b3454c27348c98d2620ca438c6930b470ac415a8844853b0a742d148338562242a390c925081e240a237cf7301de070c43a429da3060ac4492405b806e1664348865b016e01ac03388d509361a3c47289350a0e142446c805b084611bc23688cf09e6139c1c688f109c223ac1d088c9083e103c79b405b8d22235401b89350b321a4c461868f11ca126c41986690cf201a4033806500b61c8440a881b10261e7c36d87a9130a11e419f829d1bf236bc78882b31082131446788f121663dcc2e5803b1e2a17941bc81c311c23c3c43885430182039436b825d1f390a763d48679093611e434988c30d1e239433480670b3a166c2cb829d0bca23848bc88f0930b1a4c4618471053601ac0348722926b166401b869111aa126c34788e50e42244e86f881c8e43460c47845998b321c5e82c88f88b331a4401b871720b226643498929133a244c39086bd0b320a6c49a45998d1e278c349892904ae19e44bd84230cde01a4010801511ba070c7b981190f3a3b2c6d485990dad244e348871720b21a4c494899d13321a2c4bd8679006e01ac0348067130a244a4cec9990d1625ec0338021002a21ac08b84cd023e03ac75c4985884623747b9879d0f520a6c23c49139e161c8e14c8f7a8e431c5c82c8691133200dc390850913561a4c494868f13c625ec34586790cb601a403384710e46133449a89130b1a152c78a89ed06f20dd48158f0f10b321644f8491380d2019c6d78257084619bc36b879d122524d6349892912f6019c01080150386225408c80ef052e3aca391c9e3016e01a40338f110b3a165c79e8f3b2232277c31347218d221c5c82c89990d1600dc349892912f61c8c390893510d52596184840d070524d63cf89139ee6237607788af83862252443c0b700d6019435392ec90b3103c4ad47178d22196c01b80b700d6019c03286870d26266449482af10d613140ad86a7038603844ad889510b21c5c3e1841f0a6614d423484671e6d1c5e16f8717031e) (q (ReplayFast.packedGroup 6 0xafe4368e9711fa4dcc157892a837700d417180b10306072a01ac3ef096e27bc01a80b305c60afc20f4035806a13141f781bb0a02225c15f895d05c6270c70389ad0d5e02340438089071e116423983090656275c33589f3081e247c7ad81871d4111ce70389ad138602cc058808d010e386c4cd85290a123f2c7e883bd1d49116601a84c50376171422c891c83770b8c1f780351c0e26b44e184c50376141c284899b0d2210bc6ea89a320e6271a0ddc3ef006a06ec17182bf08e6257470389ad0d5e270c4f98475071e12d625b89ee88eb381c05980b1011a103c7e88dd90a52247c184927c8377381c043802708ea23f474b8107128e06ec16d889688eb0b7c0e1889688e702cc20f42bf85c600d470380b301620afc7c98528857f00d415f840d09fe0b8c1f789c31c0e26b4357891306ba0d9486e92ff08c64d944cd8897020e1424898912920950afe0468087064e0f6201ac13b07de0b8c489808d011225fc25b8473096a00d44d684f509d500d61f7897f057e00d41f78913098e0d5c4eb936113cd00d60468087057e0f64184842505c60fbc4e189130676266c1af8363092a1424859903d1c7249ac755879d0d0a00d405e87a920de11d215fc42507de12dc4f786ad05c6270c3368913067600ac04585c5081a0d741b2836921ba39c44cd9181092a14244da89d70a5e3ee42a287c31e9e1fb415f8946a1bb1a4425b891301660d5c31386be896b27bc05984b50c4e257435689c30166023404489f3083e103c86e89ad0eaa13bc25d84eb1336108433188970d721254968894705b64234184830f113a275a86ec08d21b912d674684b4a1bb0e3c7e883570a12266a25ac0b3005643bc1ad447387de12dc4f7897f122602cc015850708e60d6c4f387550a9626b421284b512ba403430b89f2896b0fbc2398913016600ac1ad89e7004e17144f985c713ae0ca4308858926be3ffc25a91370cc24a34809d2d1007940361c792f509a9131e046808706520f62239c3ef096e27bc4bf82e31226131c28386ad138619b419d89f306ae46044cd895d092a108c207852f0f861f143f687ad08e63d3c4a382d91181131e28383ef096e27bc356897f0cda0b8c4e189130676275c2a284c706ae266c24a84231e9e251c8068f2d12554036342825b21b93d3e74b937311fa24ac12b868521b9131e34783ef096e27bc171897f122602cc058808b011217142da835700f614a49b3808d01124dbc152866304c6088c38188fd03ce257416b9134896f0fbc9ae89d713e6171c7a789e6896b0234043850309690f76046808707ba0f7c2068309201912d61ee835d07bd0fbe48980b3005617141f784b706b50b8e48980b30056171417184b5098e0d6a7a6c0ef1ca10b8e460936f2382071c44b808b1f06251c04680891e5a432c732822d0c2a18844d68507133627bc0b0842904563d3426b84d905c61ee44ae86110fce404c4eb4ec38cd63b0a7a7c6211e9d470648980b300560d6c4f389f30b8e275c9ae8627216d244e911936b26f647044f3891326c54dee9bb936a9e9f02340458f4ea6f3197433085b8a6ef3a5c01e529d8ef608ac94e873ca6d717149b793770d2e4daa9bbd22313ce2304045936f1f06251c47e89f30b8e275c9ae89ef0a96185c11585ef0fce3de29bac09507891a3634686a8a6cb184419483dea3834dbc9b285c50aa647029b8c6610b09277632e89dca6db39142b68e4ca6cb4db49b29370a6e7022c7c15371a446279a9b7d2a900794db604580890b8a1a3c9b582d300794dae10885bf0cc20a9274bc08b01123a5a9b4c8bd13d608ac4a1497d8d1e156c4be536785a6251a171c08d010e432c4d6838f05c625729b2d22326c7275c9b0c5c713e50cd63088334a6bf18442c045ed8d5a19bc214838f261a1fac2f6412981ee04a4258815aa20f13fc19891071b6d4d76045808d00914d6e28f90eea6b319a42e58446a6af0b843f653558c2a1afa9a9ca9f081e29ba1cec39d0c054d461588c8e9fdf3fbc836534f8b922aa27fbc0ef1fed4d3620284e6a697467c61185cb184d4d262729008a68f07341044a9982422a624cacf8f132a0592861d0c300e94d162a18f5ca6872c940778d24a237446c4cc53418b962a9299fca3903d62a9a99ccb1301d62b8299bc4a1094a2a72901cd2d235334d42e38d30a317172c2e68d26a28334ac2e48d2e952f12945424a8f8ed20ba226cc4d9071e3fc4324918a89b30e3c26c4a0184b2270611582ca8c0b06cc0d79298859b0b340aa903489a7185c4e0891484db1884302424b8cea092a090d33902424cc454d4121942e17a41368a9709a60b8416c8a0102422962269c26d152e15143568a9d0b9a19ac347933f240646a44068a2f03ce406c52c822b22824cdc41884d304aa0a1a269c4930eae0c2436b82cb0886134c53a8f43151d4cde33f933714894cfe1368a97153a445e3359116a67b1c0c89284e6a67705dc168477b85b21dea99cc5dd153d4cde108826305493a267449156a3630d5c8d8533586ae18848d8c5df23614cce2838e64a6631a3c997c6210d8125f631085b88bab013c04f426d8bb2154c42d803704da25f4517426d8bb2216c13685d524d22a7a996c4ff0662116a995ce651e5a4c9e205901ea0531a4429386c2964f1a3c31085ba8eeb173459343958cfa142481443178982) (ReplayFast.packedGroup 6 0x84411182d50401007e01a801f0b9a071448c82b126ee238a00fc1c5003e1abc0dd80350cd20c1c47a869f0386224c23a8805116e4ddc0838263119a2542183c2770376071403d8319006a005c01485c50562249c10882010445071600f81bb26ba215c1ee83b5060e27ac1c781c5098e070c44941c5917a25dc0468087004e005c74b81c511ea046444980951e990c1e9ae88b9003e1abc01a83dd0cd20c1c40587910e8620343f287b307de0e3c42b85c510de11cc115877b1fe237c40f386290a820efc2c2447388e6229a437c6af0cd220343d9893108e7109426a850708e50c1e9ae81bb10de12d40e18306896b12d446382d9113121be74b887b038b071402043efa6ba22ec1f782dd05b223b474b894087df4d74437801f10ae25cc35781bb006a17141f783090d3e485a1f7d35d0cd2201481b8553258a4bec47681e707de250412c81c3050603bc44843ef81123dc4158892287bb4d741ee8957230221ba1eec87912b2184400f885712ee109445e86af006a19a42e283dd12860b648c0832913c23ffc33d854b07de09647fa43dd806a022474b8f7107ba0fba43cc0350b8a172c43c88a1129224f49688661122124f68c0893c9293171401a888503ce007c357866905b224b640587430ef52446194935e9143007c01a887926ba1abc33488a103ce07ec1f782dd10161d0c45c877b125922e60449296914306ec01a807b0b9625542e2822304224dba442c329259d21e601a85cb10f222e21f7c3ef119521e68c088a090df00d44f585cb13b5215e17181bb01661714262832b123a072420f483b8a024a42183ce9708ea21e416c886e803f007c16ac1bb1d964dda0a6c6ad0d69007e00f81bb006a009c00b85c502ae053416a81191c0e236c42b89a90b9626941958553204a0ac47f2891085ab070c0dd401f803e2212015c6690721007e16a81bb006a20ec9ae894911ea07244f586ad1c0e25dc33489bf0942007c4cb84230386224c16f91b6803f27ac356801f011a00ac00b8029011210dc18384ef1126141c4a6c2df072125263aa894d05aa00d42e5883b26ba381c3348961129223a44b889db132226dc4aa86ad0846103c29a8fad22ee1f124a4c0351c0e25344b082d510764d740dd86690d1e258c4a7897312ce25243569306929f4d74334899f11be26ec4a786ad104622c438d8dd9038622224cfd35d25521b0c2838391130f1ac4356894092c7258c43dd2a910f5258e04380891f4925864b084970942261a4b0c9610936259a43dc87b05be0b8444c487b90e60b5c43c483b9c0e06ec046802b002e02242e28339107613c426484eb0a76247241dc83b1c0e254418c801700560ce401a866901660234044841f12c64bcc27786b909ee141c43d899f0b9a23d44df889313d6128429882df085a1f0a4cfc66911c6274c4d8888b1396103c25082df0d5a3eb24b1c035063206ec2e2896311c601ec1c581531fca0ac448c4963837600d42e285cd11ea01ec1c581531fca0f76158892685ab381c01a808d010e022438184f5084210dc275850705aa442c1ef841d065225444b183dd137e17344d849639fba17348eb42d581120234381861106320224045866305aa00f41089148910b221446d494d839206ea442c1bb006a19a405985c510ae26a49ae85cb134e2694356807b2302253445682dd1b6a258c3f688230f861c6c6ec8885038a267c8558b889bb30b7404a80ef031d36d6262832b1226107c1c549c78422497a294c5291cc926d621184970895131e45e9369098e2562171c61105c5268621280e90895254601a89770b9a25aa18cc0350632274c2e589c886330c6401a48b7a0a64dda263c08d010e022c04480951d1e39cc1c78161128111d674b82e105b6227a171c4ff06620f7a0ddc03505c606ec1f788b705c606ec1f780350b9a11d442f82b5006911d630880b1098e0ca420e904707bd0fbe01a88f50b9a172c471918111d106ee17181bb006a02340438027002e11d41f788f511b6232c2e688e326ba23b41c78899038e04444398913012a36d47284857806a26a42e689a0907700d44ac85cd12a11166195927c87df11d417181bb006a02340138017011602240e3811107de4d744da8459056a3e0c41d884b10ae213c43281611d8126d600b802705c604446da891389f212f470443ef806a22dc01a85cd07dd22de15a886888eb00d4171808908ea06ec01a82e3007a22dc25a895d1226268e15a885a92bb1abc3588932922719a415a8869109e103c999904a916f19a446f884311ea236c4658899118e129c357840f096f0b647d644b585ae0b7444f44759ee2116622c88430562211a22cc2b525710fbe15a885e85c74ddc13182e2863317242e689e085c74ddc15c80b1004e085c41642bf916e41520ddc0b10376432c0e541bb8112023427b84ed0cc6196c0588027216204cc70382bf1d6100d6058808d004e022417183ef006a06ec4d68e07039613dc85884ed1d6204cc32d8663057f3a5c153803c83770fbc0dd8897006a21b417189c3057e251c18c88c1007a0b6482980e1021a25fc3368ed10f4a1abc411431987de0b8c01a81bb057e251c47e82d70cde225c4e186af10da02cc046808b08b22304115880b10461d0c3d2877b063244144bf850126ca27cc4ae841f071e103c7d444739cca00f222cc3ef0969)))) (q (q (ReplayFast.packedGroup 6 0xfc42678e4f20463942129c2d10471049677b88250e59018e09282a10042009c0048063067e02ec729812f87fe0ff43634063825e393c03180d51c86049472581a501ae03646ca82a10cca0a3c04081f104a6396c1748e5307ce1bdc3b481a503e200b486d82e71c920aec2fe823885d303547218125051e392c0978e4f04a6396c010802700124272129c063034a02040f883f50dee1da40d281f105d104be09280d701b236541508665025e00bc2d781a784120d6c20386c6824b036406b802d1b2a08540928e4f0b5e16dc33241259b2a036406b802d042a16b472d858b01aa390c0f8833b0b7a049412981a71cae100c1e98e50824b0fd4061802d067e394c1fc83fd0436394472b8e5905ee13441a287850ef2392438787831e360e5c15d812484a736542d6800d1bbe396c1fa858b01021b3a0f8c2531cb6169400482170432086c7228ddf1cb215340f88e5287a7393c10a82170b160f4c72287b11bbd094e1298e4a8b7b008401385b3801202ea2d6c5ad0b65169630e8e468a171afc32c8602835b06b472543e580ba01ac296849307d20cfc0048d9521221f2c3718797210a203c1f2813b02820ed404683030802123c267850b08ca0d6c2de81370b4a006421f929e8b7b0174296833f0012424428586e308d24214720813b02651536004821b1cb2007c85f840902a2393a209c039042e39121f2c33f081a39441dd83e5082511b600f8e58800b1cc483c87810dbe0d14002807487a7088410c85bc86e739640a88e44868f093c0338e41037306a43b240098372394c19f83d31c8e068400481b11bbe39048b78e4a867f030423641b98372153472c833f1bbe0f4c7238e4b0dce47720dcc7310f02153472c833f1bbe0f4c723837b06d20dcc72a8e4f1c9a165c1a3846708d606e472b46e78b2e22422a6c33f06fa377a0dcc1b91c8111ce1b38e4e882b087c722433f87a6391c0d881af1c82390c725829f067e10542a6901d000611ca30ec24f1c95186e8318e4a8ba339042c9c29f1c950f4e1e9800d03620b046ef43d387a61c0472581b100de10521e9c6df07a611b60068dde87a7085c1e98e44882b06c40d78e4120f6390a1e1c7bd0ef90d2627c8460867f06c4160c13f1c810af62388348849b163c8618348841310241ad41f1803e029c85f87f907fe0fe47278e5b1ca2163c10c8ddf042e1ec4722415187ce00e425486e90f361b9c3f186df0eda1ddc06081511cb618a42c78f91082a173c84482ef07861e2c3f2861b0c3a093438f4151807212a436f8777080a102c7288e57211222bc233847108da164c2c684651caa390405c803909521b7c38681531b26365c09981b50186390c78d8e4b057a0b047fa41278812189a037c2991c81003610c800980123954006836d1c9d003609382211cb2007c032800d1c8206c484e81f11ca5003672382211cb2165c0048e5506ee393417781511cae0fcc1a2877f20ce1df480e829b0412003437f4009824e391c1108e59003e019419f8e4d0012394c1ff806f1c9e0bbc72583d11042395c72083f3053e20a2037c6fb0013049c72382211cb2007c032806f1c9e10240048e49017620840d78e411c96390c14f872a824f049c19fc3771caa088472c837306c6394c0378e4e824f088472c8e471cb60cfc10e8126867f39341108e591c8e16443148e53043a39149b68f670e621e043b585d11caa054472b836907ee393c177833e8ba31a7c2e846fb86d2394a093ce4526da3e72004c40900ca022c72580bb1042093c0d081b3035e390472b829f1f420024547870680131bec1b68e54800f001c0048126916f035c94d470586be3952346c46508e21a32092c5e90471003e0078011024a1c1410348a78efa1dfc80e9067024a003410348a180ca02ea19fc3450b2e0cfa0a8c06503660db41bd8e4f1ca60dfc72c801f1f460542449c1b902651ec601c86068d1b04e472044a9818201ca0f8c06f1caa0ddc72682ef07ce0874722936d008e07c419fc2191c8d05460378e5506ee39341778e5b0c520874449406f80de0cec24985c5081a0e02037c01f00ca22dc17b8e5100de22842028151067e208405d8e410366395c29688a70e121a7c0a187b1095105461f3834908ca11ac72081b102a23a7a037c8b705ee394424985c507ce0cec72d858f0d3e01bc1a4846508d6119c7208e570362054482b813305aa1a3410c80d908ba16f492e406f8c52163c03748b7916e396c2c78f910c5201be3bf87e300dd22de1f388a10686119423584671c82395c0d8815108163a7a453c065264e02ec4108e571c9606bc7208fa105321bfa450c77f20ce087472282191c8e22667b28e4a9127163c9b68f912402173a3c2c2f710121e148478f909033020c40c43c7878e422a448c3691c9d1bbe04283e50ddd215e356885690f33a6c527486f90de21e455d80eb156521e607380e9167521be50989f501de282a0b6c4f702d9215e35786b1198920ee28183d68f333f1476e43bb8f323b941dd8e528f330ef41db8e508dcb03043cc84748dc3016419c44c780ae046223ac3b71e6d11ce372807487df05d489f425f8dc2097a1eeca05161e03ac56d43bf836e137c0be4319977e2d5c0f58c84860f036c0bc42d58796137487041c586ba16020ddc10d107500d61849216803f06ec0e2807b0632005c01485c5003e) (q (ReplayFast.packedGroup 6 0x1ce00f800d1bbe002484e8e530176101472884091c9e42243c086e9211e02142058e5707c60cfc30d8e4700e600342098dde80df01d472b83e9067e085c722803900de10242008e5b1ca2086c72c862900e61b943748e4d0f36105c296870480eb101c037c063043611b2031c009217d003e2aa85868017396400785a71c9e16a4723837d1bbe162c1bc83711caa393401d82ef0012052405580751c821b7c0338777213a002c1a2400f9cb20de472c800f00ca019c0348ddf1c82056c0a080c51c8d003e1ff81ef0bd2002484e90bd01123924721821b1c8e1d8c725400380ce0cfc72980a9014e002400f909d0ff243140308e5b1c9e395c3bf858f20ce001412680030072081c72282171c8d0016003800908ca119c09981531ca9000600f833f1ca600243fc8e4f0152029c72082c1000211c472b90c500d2391c2cb829b000a082a000c2c11c82007c19f8e5300121fe472780a9014a029c0008e57218a01a47238597001e229c1a240018582390400f833f1ca600243fc8e4f0152000403082bd00d2165c72340018efa1e0480e86e9221a000403a405f80be391c00f833f1ca60024033909d1cb616448ee87310f020186004833f1ca6007c84e8e5b0ff202ec72783f91f220bdc728405f803e0cfc72980a7001201a485f909d218a1fe41fc8e5b1cae393c728858f05ee3e443bf87bf0c3e17a42f5911f1c9100461b38e59003e0fec03585b28017023400f8e511cb20fb423940079b2a00bc0578e4f0102390c06d80dd000e0f8c1fa83f307da396c72b8e5109ca04941d94007815e393c0308e5b000e395c0068ddf002239040f8805f00de002c06f80d50de501860038e57015e393c0318e47001607c4030406f800e395c00580111c82035472580af1c9e0044720846b1caa018c723805f03e20a7c06c8e5b01be424437190990346165c72c806f02d1068e0088e4103e2017c8489099211e018c72380af03a2393a0b4c37f1bbd03660318e47015e393c0088e4100be07c42ce80d92122423c84c81d081b302bc72780631c8e167430a80071cae0204721802f010602140f68e491ca2100c27283b30c024622031c063000e395c10c8ddf015e393c0108027042e086c1b9901e81ab06a472540c388064d22031c0071cae008401383d11ca5002e010802700120cfc05d83fd1ca5001e0038e47015e393c01080270012392c031800b067e394c84e8e5b02d2163c0b3400b9c9602bc72780c30022390403186ff0e121e040038e47035611c40408e4301b607c4016909700160d2c2c582150d260a9a003c0d5015e393c06c8e5b0b3a004472081ab08e207c40618169000e425a06cc0111c8206ac0578e4f08e207c406180d901be164c84b40df8102390c017802d010602147248e51080a17fc11c8177076502060d28e5b01be391c0088e41034607c4013800901b2020445087651bbd02060d28e5b002239040d18081015e393c02f81f107c6101420586f91ca2395c3c082f708e20d0a0d2c0af1c9e037c723859d002239040d2829b02d106960088e4101be391c14d80af1c9e0fd40088e41034607c4040805f0df21e0437b906701be391c2ce81d082d302bc72780111c82030c010802700120cfc05d8e5307fa0fe472b833d1ca1037e008815d01be4b84016821504de0a9a06fc0df02cf086c72c40df9c960084013800902d20044057815d0b8a037c06c858b1c82068c0408e4f00be07c437b86f90ed21e04031834505ee394486d82eb1c920aec2ff81e081bf4b849bc85b90cbe037a057c0af00c6392a06bc3fb1ca5035600885d0815f0044720805f03e2030c2de83e3080e10041fd84091cae39447298e5b0356021419f86f9212e1e6c2348e5506be0dac7268e590c5211d2037c07300060812031c01100dd01860068fb31bbd004672580631c8e018406a8e430102035c0f880c3005a069400880d9015e41f42de83e30812102c20286f91c9e395c728878909a23c6c17b82c302ce0e5a057c01101b2035472181a500c6391c030808103e200840138009015e05a61f180ba824b17ec35e866481b300840138009067e02ec1ff8e528023035472181a500c6391c06b81f101860084013802d0012396c008833f0176394c1fd83fd07f2393c72b8e510b3a134406c84671caa04943fa87870c3e20240b3c5e904a63922092c33f1ca60ff472b83f91ca21344054907d0f7a059c28681830a563ed206cd06907861442008ce5b01aa390c0d280631c8e018404081f101b205a437b80af2122419c3de908f024a11941068e4f0b3a0d2c00886f4841b119406a8e43034a00840138009090a11f472b8e550a22143c26784d11ca6394497c848e824b0354721808103e206940318e4700c205a437c87890dee1efc1068e57024a16742c88e4f1cb23ebc1b38e5106c2394c26883931c9904960f8861f0bd20492106c0631c8e018406a8e43010207c40d281692122423c37b9067005e0bb4727859d052e0746881820c82d3035c06a83f707ea0fc472b8e4f1ca212047d740d98d1e0362092c0d51c86018c72380d7005a094c7248297024903662c58e5b01aa390c0d280631c8e018406c80d703e200b46ca86650ab6094c72481d1058605a411785eb1ca220640178021004e00241f183eb075a4be47294169810207c40618739212641f4378816907ea) (ReplayFast.packedGroup 6 0x4b04609850908e614ba1f8c52d180e19f41f98c1d093630c423a881d0f920fc47aa8c1287e314b4603867d05e21a6c36283e38a0e0fc2178c6150a5a301c33e83f3183a126c618851107c6189461580a71d0e205440d879f0f6a1b6c0f08beb0d4e2fec211909b216601148bc8beb0a5a301c1f98c1d184a0bc42428fd518251446313868f0a21100620080a68a5b1a44288c8eb11da0a7a287c3f3183a30c4286c40f2221142e283919c89cb19ec2e4883089530fcc1e943e987d242ca242c4f50c224604194862708324b6a240c507049911f641886a10c863a621f8cc3318620fcc60e8c070cd214841f8919d014e10041e98beb081e412c20f8dda85f70e2c17d838887e30fcc1f88c1c88f710848b580ae87e3124c24d83f0880310046184475a3061a842008c2a88e71f0c1e987ec88db0414196845e87e70fcc0498c3288d319b447344678a8215ba0e6c5e50399110e18e845a87e7110c1f985151826145c6038429258219a428388eb11da071c56e845110462f643dd829f09ae19748ba445182c21a22221c1c715ba0b845a3442786ae464220bc5e511091056336932088270d5c34a842f090d10062e6918118490fde7a183c70be90fd67328bc487e707247328a35178a453c1598c3287e3400461943ed8a860c3c8d983e98c6e15ba0f6c1f503d90f96170880487bb0c3c21180e912010f4e5a382d905c22f640208adc878703bc228418981de06221dcc1eb1eed0ece2b88e75068d0e5e1588c988727088c97d821486ff148c1b9437d8176148431183738ce21ae4285437185c202547f4824686d718847f9860a86b713dc0b98d5886b313fc22d4163891a03340b1434ba2760d847a1434784b20b5c1414345a0aa3d5c7aa43438c1e3ff219fc615018d0cf6348833c853f0a7c361400f8c1a003a19ec51f0d850c162218ff485ef1ac412d880685db147c175c43713bd0ba60f587cf0e92493c2b842c58cde128c07582e90cde03ac16242e98c9a239a173c49b263d0b061158766857f11ec82b42bd88620e8499e8460854f184400790a91c150a8634785190c4a1afa14fd3270d810a2e17082db16e505fe3368ef282f305e40bf81b709cd09be71583b91c51098e2088f3084a7006c0168112849f0f7412780e901de28ca127ca7901ce2fe2126c68f0d85092625483e7218d08be02a8051033d086611592c2841b2014321856e841717bc35b82c6840f0b6c15f4205819e05ea0d7c0cf035e05ea0f8c60f21f507be250883083db20ac2c241e1881e18aa0e8c4b911a1073698c92331056242497341b9a0b617949b841ad8b0a198414541ab866644520d4c5530bae46120a9c1530cf21b020d2c63f0c76239a0c2c55d06b216e2026c055009a056a0b4c3571f09054e0a981690cfe31e433e8d370cf2068c0c28c0c8347098c85182b8830b0ad44e3812082d3189433e867f045a31ac4c089831cca146c05d4167a23e47ca0a9c67d0cf6355c1168d3882a300bc00e81108283050407480eb15bd050658880e717f904965d98ba5081e2e0a06bd11d01ae12942538d0681bf0234201901e81af447406b8d4481b3107480240d7a23a128c68840d581aa3adc0a28e0081ab04f409f8df2818b031454f8a7f092a2a32062c0c5150629d2062c4a1228d02be32d8663054d02ae33784268153171c2a1862b106a15ba053cc2b0b9630c2052c25905be07ac500822b1d9e06141414081885e4cb203ac2e1238d01ce17091ca80df0c9c89340638cb2196c4b740618c2a221a02fcdcf060900e6306823112121bb2008c2d917a500363078040801706bc8c98e33019e495a004c6af0cda4af2003c6610cb20a92002c6170a964a72001cdf5028605246f640018006394c031800080070044000c0011cb2393c001800b1cb6017c72383711c9a0bbc41384148007000c72780610012394c0028e51000e392404590bd217e391c0338e41001a377c06a861d0da9001e7278061001a377c72980051ca242243bf906700be40bc72340059ca6000c004808d217e391c19f800d1bbe02ec1a38e4a800700040308e4f016e02cc72c800d1bbe002410f821b1c8a391c01c80031cb63d9c39890790f021b7c2548e53218a0fe472b8e51100241a40028e40800700346ef8039000e0024005840b1ca6395c19f85950d1a0a3c00140638002396402f8e4700c6102472d825100dd018e035800d1bbe000472c821f1c8a00e402f8e47039a001c00490bd1c92020c12484a90dbe41e410288c9051e390409c848500c6395a030c00100be391c0308e53001a377c72c821f1c8a00e425486df20f22262037c4070802395c728808500c70d84726836b1caa00346ef81ad07c9018672c800b1cb61674239405f82ce00060068ddf0012007c000805f1c8e01a403182171c8a01bc727858f1cb64274030406f801a377c03780d680bf000400f80090b22165c72d90eb1c9d000e9a38039105d0006001800d1bbe01a4723806700023904725824f0371000e00f800d1bbe00240018e4700c6085c722805f00e6393c3fc806f1ca5017e0068ddf0002017c7254073801a377c01c86071ca20fe4030c1511ca5000e0398e5b003e002405d8251003e00346ef800907c6000c2e98e4f0ff2101c2008e531cae39440d686ee800700346ef80070012000403080030efe04ec83391010261))) (q (ReplayFast.packedGroup 6 0xe241c391f5079e06724acc7810d3125563c0869900d2019479f47819292055c3c048a783f6257c4ac895f114d1e060348065044620a40e480370972124c035905305121e0432e89dd135e07ec0f387c512aa205c4af89c5230625624afc5c9131925660fd89ce80b7016c4d780368d33072403380650d32250414e495785664c7448549558f861f143e788170d4212844b4897520da25b24a8c6791fbe253e33f867b0bbe246a4a4c1c9053a232646482a892870acc1588840928312c487b493d9f3e078428393549263055c71942a980ce12e40e182a8872b126c1ca49278f021a82345c68b2235248e035806720fd24660e782d09203129407483f6848f02541234825904a215424b885091a325ec468911311db26643b989aa91d7141435d48d18d1642ca466c4f31c69232625690f6917b079c33348bb8c2e029a45cc6af1009057e0358065098a057a457c3091e85229e2e589c4914317342e389e291331ad4321857291230ca42d248278f46171c4134835899612e44cc482f8846486c8464829898a041c96948278a863d62412c4a5093e257a410c10d25424ac240cce9313d9203e035806900ce1c8c792480980d2019c0328e15053637ea403c7cd100301a403387f985321fd614b8f148fc713e429f47cd80d2019c37dc6fb1f011efe30b862a8a2f145c7df47bd83e2197c4ef47b1892e42ca3cdc5430b8e15ba3cbc4311d911e2e33591708f13490c5a182e115b11e1e3e687d70eae1d143a880a48f0b2b1c16f8b488f074aa414f47818cfa19fc485477d85b20b6c5644771898a10f6083905325a64ddc7b486630ee210f23bcd0f50c111dde5a682e115c510f62368ed5063a10f23b8c2671ed11db612d8259177d1da6308833109fe44223b2c1e71109037606e8d588d53178426186a8810b0b7c04247638a02118a39cc6590cb6130c4b74731856a285a23ac6752492114c23a472d9682128459d472b82c2496a393c08922c11c6616e92168e1f1d143bd470d812a0002042c3c301de0b92041c66b0cda34b203fc08300fe02147474709897a1c1e27c846281af3f6c23040c581ae031221fc5b308bd0b9e33e82e6887b3f6c7574411887e10f401942638822098c73483bd1e711c162a586172019161e89b84c70b0d1c0616d82d715c11bfe7ee8d751aaa125469a46a38d62153a2d6ce2f1c79158e24b8d04812f16b43518096817b02f47d941e38ac649f435c842f0cea18240f192d90b65158e2b085630b6517ce81585f313bd00fe14d803e8df70a6c79746f985ae2ada37bc2b1145105060a08a0701de28da37ac6f50dee293c24b8a408def12642528c768deb28fc62d849f18d11bce5b08b4b055e2882378cbaf1766171c5d546ef8cde1c640c743f7861e46f487643bf9e3e44941df845c875f0fdc2c984c5075a05441d746ed880a3cca374c43502211b9e996865f1b6d1b9619382bc8dc7131403746d58c2a07c2367c4c51e891b2625190448d8f1abc3588bd08d6f19ac36e468d8cd639aa103c6b1040d19c620786328c9b0ca42b842858c420a1231bc27f1d7118a6070928c86cf00bc00e8118855300540108065055107161b381c48c3f2ed457180ef187103ae30f80eb1449187e07380e91799187630e933901d2039c5ff461d94fe28240778a388c37328c2508ca881d7186c57c80eb13f5186e07780e714a5180630080a68c0f0ca415343618b0e0d842c14601960203bc65b448b886e147c89c869102ca122a2ffcee909cd0b9617282828bf71c9c60c45f5a336309a2e9d15905ae0b7c58145d18a4a3ef22dccafb0b722b5a2dec17909d916e657d82db17a516d63b880a68b6703dc082803286d7156c1b543f789e60fda0c4c2df031116be1a18040837307ec0dc446d898a11b22d6c3e71f1916a62958152830b1a540c241278b6a049a0eac4ff03a9169e2ad8b268b4b15549404595895a387a2c9c4f30be906be0c881ae8ae31834376454f8cf64c122a6c66d1e9514be33691b884771ab411d452d8cde4c32288c01921c5143e27a92dc89c7148c8fe44a98cd219bc60b447580aa413a02bc111022a015c7a14313821603ec189447389f6184420e903887d3150c2e4849707d1100618784a11d110fd62808101098a38221f9c52f09aa0f8e206838d10750f4e2ef8da885ef1b6c0f042ab8a864c242e3863721d9029e05390591865029e2968c0707e6307424d867d0556029c178913307a60bdc5f543d38556029c178913307e630742968c07093619a41e987ed0a1d0bde20084a910610bc6331865b0d86138c16842ab8a5a301c33e83f3183a126c6188c1305562fac23a881d0f923d52155c3f3183a30c42078472814f23ac47682ab014e1a3c14f42ab85e20fcc60e852d180e126c33e82ab0d410bc6178852d180e19f41f98c1d093619a4618840f17d611d427a8815103a1f241f18a35098a2fec21185310a0e39942738bc522a62f6417b83f50a86223461243f587e63074618852d180e126c33e840f17d611d440e87c90a62141c1268c2a87e3150c2a786c887c730c41f98c1d081e2fac61883f3183a14b4603849b0cfa11d440e87c90a620acc28383f485e30bc42968c070cfa0fcc60e849b18620fc45f5840f08e60f8c242c6a11e0a206a1f1c52d180e19f434d80a707c63a32239c3f3183a14b4603849b0cd2) (q (ReplayFast.packedGroup 6 0x234201dc05b0cee1c5a011c09700e201a403380650076008c10f8e0f027e3bfa011c06700d2025c15180b5038e01c412881b90cee01ac032801500460e141c392af081a124c2d790fd04660f543078833015a0acc124813f047d02b605a81c7006e035445f80830551025e128805b00d601944358867087a0a74056867f043e0e141c3840d0926121201dc09700e209440dc867701aa02d4035806700ca09241598297052622fc4ea897b01060a6c10f8385007637f4187895b083a16bc87e89450c1e206201dc06500d601c4124829b043e0e1412881b9056627544f88677016a019c0a281c71e5e203c7918eb31f0e4abc2e3803b20be0f2473189651e4d0aa625b8944853701a4033803e84933dfc06a8929120e12940388251037224a448b889b124a092447f82d91d710926492892904a206e448b85cd01aa241c33b80b500ce406c10f8f35061e240c0c8c1c70b5d025e0388251037202d40328023053602b409e8143027e025c7bf8929122e24942e68df70322417c89f8233049102b602d80ac84930a6c03882510372050c09f80971efe08fe0328929122e226c49285cd1bd6388c11f8eb8812f01ac03285c5043e177c15c8e11123624a449291830b3a3f0a038c25101aa02d402d806900ca008c0f38223050e0a3480d82b90b8a198c32e8233053a0aa42448379091a00dc26684651246141c82f8191012e01c414d892912a24672038c06b00ce0bbc03882491e4a3c6486a8ef080e3019c794807121aa3bd2177c0671e463c5c86a8eee84930f9c0338065008e0bbc7c682490efe37ec8338f64812f01ac03480670a1604fc7878f0b1cbe3c1c04b8f088a1701ac03480651c3a378470b8e191c26025e11e8096891b071c05a448984a2079c143865d00d2019411185df016a0a3433b80d5038e3e1c88c846ba09a1b02154c0d5016a01ac0338493091a071c345429d850e1974331806900ca088c2e2901b01aa016c035806710d620f4424895105b21f64249848d10490946128829d0bca087c02d806900ce0a8c15490f11286230c48b81eb11350aa60338069054600fc49482b5118500fe01f90511e010a7600a80b500d2019401182230402071c4c2425180b6094443540d5816a016c06a88210e2d0356193805b0e2e02d405b806700ca0434829828d038e087c01b841f017a035439082b310b102f602d886b087a201c42240b580b602f405a886a817b057c05e89b900b602dc0358065016a219c41e8839087a2114170867f053a00dc15481e7043e07ec42e91211d7221442498f9325d90aa60af80bd00b6008400a828d050e044c32e8e66853b02f42598516816b057c05e805b016a01ac0328021002a0aa408984ad1cce3efc32e81cb0a760a1c10f838882bf0a740af42a9816a019c03280030966072a14ec05b04a20ad402d806900ce250c15188c2817b016c05e871684a33dfc2d1884082bf23e402d886b00d2019c1518934817b016c035806900ce02f48298dff051a0a2410f89dd02be21ac4f889991252275408f88a110023cba0afc0bd051a087c034806b051227740f38dff20a6016c453815f10022114492891712363fbc4ab415f80ca1f347138ed7028a211205ecf7f00b6008400a8113013a01a40af82a91072211421e80bd05360a641288927102e370c244425180b62154035806908d61c8a05ec05b108a215441e806b00ca02f4249849b006e094404a829d109909460348067200e398a05ec43d00b6219c035806900ce0194493881b102e1b6c31684891b3236c46c88daf04a202f2244c05b107a19a41f244718a2a1afa21ec05b10ce01a403285c50b9a088c0fd885c8553057c159890b093e226c43a805b00420054089809d016a01ac03281cb055204fc25e8e2d1bd211c404a8e39120614ec46742a980d6019c03284bd1cda0254481829d864e410a0afc05b10d62664494811f00b6008400a811302be052402d80b500d2019c0e584bd1e560a5c788415f80d2019c0328df9052e202202dc1c905521a640af85c5043e016c0e1843d09120a3414e443d83920aa4249868b087a0a72244c489102a19a428581070539142e010801510fa046480d86dd125d016e0af821f03920aa434c85c5038600dc2508489103a1f2440a879f102e142c070828d00b5142e25086690ee63dcc45483e5110112267bf8926855307244a0869902be1714244821f114a0aa44a0806b00ce070c4dc8287203621f448386630cba24bc170867f091a1ac49204489806e1a640af85c500d6019c25088c90f02142c24447819372253a3b9c63b0c8a426a34cc9490d32124c0af821f03860a345bd901b12aa2254070897b051619b44738423084a23b234cc8bf02be087c035806725a607240e180e1112a0b8434c828716f6406c331865d12f6251424686b10d1626641e7c42308d1057e03480650042005411183cf03f61dcc96981c302be04623b9c4930f0201a40328223079e07ec41486af13561dcc0e4829c90531e0445f806900ca088c1e781fb232a23e416e87ed0f86072402d43cf8f0227c445f806900ca088c0f3806b002a008c4ea82010cd6070c44a82e1079e124c414883512f6108c4aa83e511ce1f44070906d051227744f149558d6224c44a243cf802a01a4032822300460f3c10047818f0225544ac83cf8cee10f40cec06b00ca) (ReplayFast.packedGroup 6 0x7c2e2818526f20092498c93117aa0b645a149c58b8600960128288937f3a7451e49bd861e252a4ddc6490ae526e617082db166d26de2628f42935f03bc16f8805115240dc8ff41698d2a05a24d5d237159526a616e82e11595269633e867f18e1267e1598aa093330ad4524447189e211c24cbc83326a126461588c6288e3196423848ff91fe240a4c6c2b31465261644d8ecc93072d7c62b894b15e92606347929700e21b0c3608155836e05524bdc83312ef25cc4bac2b1171925ce5e38971856a29324b6c8330be925a60b082c092cb043c144496396b232445778c510d5a252a4afc68f053d256e5af82d9188d25665af82e115e9232680d828d1192255e35886ad19b905060a08955822a00024a7cb5f15ea253c62b495198ae0ac45f6491ba22630523c2c78512360b8456f494f812a25260778000928b19142244943a11a05fc21180ef17750b9616f82e492830b8416e8acc926b0acc649493185ae0b745b5492f90664342494c32b0ae117fe35886ad16dd11c632f85150bfe11c2191c32326bd249e92481128337066c774935a924b0cc49af419b8a3e066a491c32b09f212f448541ad83f606b2485c01f0b8a20ac485845a923709dc16e8784922f12f4852882b121710cc484c43511d9241e195807b098a39c42ab8433204920ee1c28faf107602741ec4903968a0b641708bd700822b6a47fc2dd05ae0b7c5b68041158523e699b8d23094e29f2478c2dd05ae1e140208b7091db07f40fa80328d9712dc365443981a610e2415c5850b12197c41541ad803e17142c281ad0aae156408746cb8b661b2a46cc4a1092e33a2467c32b098a233a468cb151619233e2e292df003e160432f8559087d2326070817e91870cc47a8932c917f12c4040477f8d261dfa426c84d152e342245bc8b71a16127c53c48b7894a125c54348a985be03bc23448a789e21aea41ec6b110792296262920e91432354201889a88c311741b78460913710c427988958b7a033c276416784d63dc47c1917d02cd220633a84310cc91b460b086d080970cb41c5804b08c521f619d90b890ab410468e412b82560a8a087c10f10a90cce27f8433096e16cc199846290eb21ac514849f17e121ae24b84a51455211621888448553108c154440b9cca102c79648678d6226f242ec85d1a86127c54e485d894e126c54548419082088a42cc353241d215607e803290a3108c20a484d893e125c53b43138a02007c2e283129093189405d48458cea48bc8794313906a0c4c5c5484194e2084434b80790b7e0a9241ec6ad19a520e60708346906b08448a846e589fe1b92172c42301de0b942254833803e09ba415c6b908b520a6207894a904b19ac7ae48198d26399479682cd1f0503c60b0842901e211fa407c16125f9078e0f18071001520263478722900f183c369409988623b3404c8f7a900713e47668515258e015a400c40f111d1f660d881368f9b098c09f80218042379c1db83bd1bc91e0e28d87818c4e1b123bfc51b0d850fbe80b819e86fb38ec09f8f3a856f1424825429d87420ada139c3a1053901369548931009a0996348829e81eb0bc446c404da552099413787e1227e0a1c7c78e33009a076c0df80f5035e00cc11a83a906f9078e00583ef039505560aa817b04e640d2038c51500e1002e89f800b0fc1005600a81e288eb005423a40d7802a035a393c0150e4d104600a84108e4700543c1443f802a10fa2d9c0150b650df600a837c86270054189429f802a0a7a01cc0150071037e00a80de8abf00542af4721802a420a38fc01521391c5e00a929e8e1f00544154699802a4b52345c0151da9073600a81cc8c87005495145f7802a463a07cc01501f1170e00a927a8b7f005493745b1802a4be22d3c015152109c600a8270866b005419a45a3802a3eda29dc015121114be00a90bc8a2f005480f43d1802a0f4205dc0150175142e00a8fe08067005401944b7802a3f6a246c423092e4a22244c51513bd11ae00a865d053d10f62a186811a510f9e0f583b28087010c27543d5861e100431e863f1cfa15ba1e4cf1d1ba61c7a1b5c55b0b850bbe283803a8553129420a426d8c1e09b214ec60f05090a6e14d8f5283471a4c0d1429b8e1e1f5a149c423245109be00a932a84a325f42d3848f06d5092600a9302847f0b6c2a741ed8a5e0a0a0cec09f0dd6013c230415f813e1bac028800e828b03bc84d4133802a1044478803281ab17dc36240bd8c86470c2e48e98816f00542d840b5802a40b2056c0152552407a04bc4f521d101c6361865b09e22362035cfc103c101a640181e080cf00540f640658c423a3202dc611200900ee3578ff8806f0c841ac4025802a04249424023916e04ca010c26f1bc5005682c8065043e079c05a8023002a035401280970672140c02d80210076045c7188309016e01ac0348067038e1aec0ce82a3017a00dc3078493099a031c34886270d8616fc2838541015a01c448b40ad8ae6437c3ea4065816a008c00a80d5004a025c19c850300b6008401d81171c6201a40328287044619742ef846b0d75025e00a805b01aa008401d811700d201940fd85e5044500ee01d802301aa02d402d806b00d2009400a81c702be37fc14682890672087c4ee90fd033a413406384cc80e302d40e3803700460c2406a86c30a0e14c43e1879f0566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d6158896d07a219a44198c9d0d5a20143e8809b0b8a0ad452684c5123a0c247e381eb16bd0f461e88397872e2dea1e8c8330bea026c1e88bfd183e12843c28833178e19fc05386ad0cd217143f688050f561e841598a371b5201ec604882f08461ec414a830908f20cec1c243d1906617d434f83d08923147c2488f6087a320cc57c83d10adb0b7c8a543d1906619a440282b10f42319c57a8bd90ada0f0a090c2b11491026e090809b1246026c27c841d0cea3f8a1d7cb2d0b922ca2090c09b106604841d7919f07a2172c5e18c2306560acc3998a3287a3026c4198b7b178e0cac1598fd907a228da1d7c69f075d146e30888c2875f048404d88330b8a233c2e5890b0a360ac41d78f93056a241c524499781c223321d7c8ff081a19a4158882315e2321c6298b5b192e1e4c83292650a0e0e3c1d78c7c921717342e58996919f04841cb809b0ecb20cc19582b112e61cce26283d1919e1ae4485439790660e5c2e4919a8243026c5a38f93230204841e88b0f0b9a300c24d8c1887a3048405386ad168e4604347840d0cd21ccc2e6878907a23062399c121014e1ab4347840d0ec9048634f8b472302026c09085cd056a1ccc35693010d9e2a8a399cb47230204842e687890d1e10344198669056232141e8c73320c904865a3868f081a20cc00f87850d86141c2d885231ac619a415890651915026e04d841d024226f41e889530b962bfa4dec121014e1ab404d841d081a19a42e289bd233e2b0c2e588ff1846306c832832926be141c32c86c29587029c356841d081a17145bd832926be19643b2c7330ec926f609080a70d5a026c20e840d0cd2460434786c30a0e1d942e6878920ca30623b2c6690f0a419460f41218d3e048441987651352172c91d49a99066452a3b2c09b0d1e007c8c086c30b62149c0908833164e1cb62e6914a82431a7c09043d1883a007c8c0868f15861b0c29385b08243026c20e812103a320cc2e281d10b9617341e8851b8d5a142e1588c9687a30ac45fd8765191d074641985c515f20e5c5f582b10b92079c4428c928243026c20e9181003e1a3c36185b10a4606dc94b88570a4e141c16f840d106619a459382b120ca3ec204dc01f0136172c09081d107a2142c56d43d183a20484116809b0b960f4428d8bf9092e30121e8c1d1014e1ab400f8121045a026c2e5850b17f230145e28851039228ca0e8c69f003e048404d85cb10660744285923a83a30484116809b0b9a172c41985c507a2074416f82b118c60d9c64743d1803e142c09041d18d5a050615884828243026c2e5840d0b8a050405383d112a61cb40908ad109422b5a090c6ad0cd20b84411879313522f945fa894b12861294184835703a204824d4c4930942126c5ef8bf124ca45b41c78bf293072efc2508bb887a3050405386ad0136172c206866907a223fc7d68c1a87a3007c34783d089030ffc20f41418d3e050404d8833228a172c419866905620e4e16f8c4b18ca318c62f86ad0335050634f809b0b9620cc334801f02820ac41868af1156a2b9457689a90337120411341418136172c4198669003e171416f80ef0562050418689af115205fc1e081e7084a0c242c4858525f61ae40cd8c7c861b1ab44af8c968283026c2e685cb081a20cc2e2830d164d026e419839301462be404d8b4917da2ff456f80950392050204dc7850cd2208c158809a87271e1420688330cd22be41c98bfd183e12847d64393937a103441985c517d6079c158866913060c2415a858507262932609c8331926172464c49bd881a20cc57c89bc980f0ac44cc4bfb85622bc43348c6313da26ba5f5d14b05622f663348c8b18ce12844d74b4595b60b845a24bc590662e2c17082b30392282a5c5c9a916692c3616f91d4929f03bc4da49438942125c60043938ab201ec1c943c18cd2208c3d280ef06ce26d42508c6c86cf19a441187a5128603bc4d78309136a079c97d8c7081371e943c980a3081a2d7c5e38c6715ea315c64e894f01de02541b389b5078246ec63a838f013632024b1cc6115de2c3458a8c6e861b19a44b18c8f06120c3486849bd8cd226f41588b4917da309c5c58bfc937b20cc64988330cd22d7c56e8af5137a315a5c5c9bd15bd2dee8cf8c2696db173486843d187a21b0a5a3c68f025e107a593c2b118c232445778c6f0d5a2c5621188a88a37007c285c68f0d86146c2854b118c2a3a32587cc1f09363022586cc61092e31ba57fcc1f09422ff257dc67d0cfe31ba57cc6ad1f4d0fe633e867f18e90ebe279859307f20eba56ec83318ce17346304ac39fba173442a43e1864e0f8255bc32d00aa118a54ec4b708860444019831d01ad110e262845d098a110c2d94a978cfe19ec6474a918942126c6864a8f892e31b2541c60503951d6e12d875a90ab475c42a4a778cfe47e24d2c67b134929c652284a518bd20ee48e807b097220ea51ac4251da5281625c91e0878f46bc1e3838694030b845d3498d856226324fdcfaf24c527c64f88ac305b62db24f8c2e105b22bfa4a9c95317f127b664384a118c527ae0bb930a93c7046c14449e18a02404414649db987e126c61d49d5821a2084144832d063a170a4e7c9cf05b20b5c59a49cf969a0b745da428d8d2a0d5c256842f02c62e2a0c2c10903f207cc4e24109850e0a3408485c2804b171434a835705fe) (ReplayFast.packedGroup 6 0x4e0e980e5002609a40e3804a81cb09a401285cb1319009607280250137074c609402581360094009c01f0b8a094c0e1801281ff03fc2e28f6b003e06141a8821713b9039607281c3004903960e9804b004a1dc404d82ff105e45040258025003e171408181d701ca104c076c0ed037207fa17ac68b005a02d20ffc691049106e625c841910b103b625c8669094247dc0dc40e585fe05fc04d882f009600940eb8669101a1f9424684a10cfe108c1b383b503fe239c84682f501da03942b489cd07e235e21b3c423009600940eb809b05fe20bc250867f0d3619a467c81ff2432192c6be88831af10bfe2e2801f04a6012a0ffc66905fd06e603d891d140a0ce204dc1c9004b20cc04d802512e5026e4ba8025803e06e44ea83d106ce20cc4bb83f908760f440dc88330cd2026c64e8c1319261ab42a280250c2a1e5464e804116be08ac623409b83720f4421d83f911f2007c1598aad154a0f0404d8357004a29b430a8ec3030a0e3418d855d03fd0fe6419897710660fe41e886690aa20acc64e8c930a1631d22a8c669155a2a94545850b8d5a151417fc42305fe201221dc3d1003e10ec15083c08877007c1e882b3087512364f4873513a10f464bd8269803e1714129c1fb050e198413382690a764b120dcc04b07a206e40d6c32b035906e61e8804b003e37fc82d81b904a609a429d4477826a2e0421a912e88770a8460944139a9617246a743d183a6304c15983c1a69e2a921d7c4ad08250a8634782a104910e4e34a829e86cf4bac56e430d88d6123217fc48d04aa3fd20ebc04d12ad07462358288820707e4081409b861e44d40f388c88097012c04d883306ce07442e592b683a3012c41992b48137012c009883301362e2c5e281c9056627da04dc09b0026074417f804b014e248c35688330cd2171440287a103ae2b445658ad3092e0acc85989f70612176a0ebd1810392075a17fc5530ce6007c2e284b30d2a0d5c23b82ff0a7610ec915866483af1ab40eb8b990d5a075c33488050f420acc5148a0b144e1ec418492fb0553079c1b841d79772288c1548bba83a3012c009883303a217345e081c9243d0746025801310662f1c0e48b8c82ff0ebc2e587748097074402581d70b9a172c0bf80131066248c9a8404b83ae17342e2817f002612f404d84f9009620cc1b39247097a19d4489855300c643fa0ebc2b110660d9c4b8417f861a20cc0eb85cb1322172c41982b50242172c009809b106617142ed923b0b9620cc184850b01de1ab434f817e861b0c348c08311013e20cc1b39239022a0ad47fb82b1137e00021b3c1c900250c460fe81a8861b20cc0eb85cd21a2075c2e2809b1b52162c2e68833003e0ac418689628617158c68784a51515075e419809b0b8a1a7c461419b93722acc16c8acc8027075c04d819b06220cac00985cb106617141858bc305661ccc519430b83360c2c188c1d70336004c2e685cb013620cc2e28c1917822b64611831105b620245ea4311814e1ab433482b3146236a439988a518060c9c8d7849b17ce089c28385090b26303a0ebc19b0026172c04d88330b8a0c440eb832b0e66301a188c1d703360c2e90986b90b8a0cac2a985850cea007c0fe81f5153a035c347924883af20cc0cd80130b9a026c2e281d7064e1ccc86841d78d3e20cc0cd80130b9a026c8aa82b501460ac46428b5918a2291c04a840f098a3aa20cdc0130b9a172c04d88330b8a066c0e98c2312062f0c1598a3303ae0ca4308888503fa20ea0ebc0a712a619a43568c1b260e2fa20e9c01f12bd066e0cd81d185ba0b7c41991d28337074c0e8819a83a7066c8c081d28337004c2e5809b106617140eb819b0562318c57889ed192e0ad407786ad14920d9c0bf807b09720c241c5419b8562026c41985c5033608a46d4825d94e212842538a3e845308a45478c5e8453128424d8c5a8337026c41985c503360c241148ae713562bcc6d486ad25ae2ba2114c19b0612026c41985c5056a09746d4822884bb28fc4678a4a8453004c0eb85cb1066007c2e28229061a0f020cdc1d70026172c4198669003e171497d81e7061a0974572819b15d9097633489af045319a41c941d78026242c0e9c8330026173404d85c50562324435690d11b52258a009c09b07a2004c19581d310662f1c2e285f483a70f443b2801387a2026c41985c50ada2f1c00983292302184444281fd10762e32009c56d183e0f443c280a717da20cc5e38bfd09421ab456f809b0cd217142168805101a208c35a87ab0f421c6c1598a3700f6004c61681d3181212e4907838b235e0c2401584492226141c5a48421182a13bc04a815d0315074e33486ad100a1e8421187b111060c2414a887d0709004e4198bc70cfe029c35688ef11e6159c33485c50b1636a42e78b4918121dac21187b11ee60c24188830b01ca4bec00981e703a60974114855103ad15b6419856d106624ec4b6c2b119161284633493b813620cc2e288c38562230c4b682b5061224ec526496d98ce2bd464e88cf81de1ab40bf48c398ce2bd464e8c7501de1ab41e745f585663f6448e8a3687a31e141e845b789e603d21e8c8330bea2f1c61380a70a8a1ab45bd83d1013619a400f85c5100a1f441598fd9146e229403d891d061215cc0f382230b6e0a7a417cd6b0b9235ba399c4c5123917d62fa82df1351)) (q (ReplayFast.packedGroup 6 0xc6c1a6496592c225fc4e1849513350f765d88b311afe354c69983dd1a01256e0e080ba927734d45588b331ace411467047f58f9a32c45848ce7208a33c20dccf6302863bea07ec25f01fa04fc3fa8f2e835b13e40d681b91b911c868f4830b0476213238fc4a70942214a1cfc39f0e750f3635088150f9e20c41e6906d13e10d3e256831d069e0e1a2d8c5610c150d362d890a907b10c0675c893a833306f40cc86bb01760d344ad838707121c8430983010e3e182a4b1cd611cf634c24adc31b0b620e124acc40f1e1924ee2e5893a82ff0acc60940e582fe039416d8cd092af3e647dd8f3b1ec643247e449439f5e0bf41d2841f070125062e585cd12772a841598c8e901f2ccc6aa8ab1194233846ba880f1acd24be6b88cdb175e0b641c8472185fa1c841c14923850e4ddc2354921850e197415c877da6ee0a7a145c77d05162c1248bc67f03dd1e660728830891b2cac6af8cd7208a34b21ddc3bb0f323b6a1bec48d263e0f320a4c37d0292050c702490b84c62c246588b8319e208ac0b08eec8b5b170c4b243a3874613ba1acc9a510610c863368206821f38dc71185eb1c7d03f671b85ad1c1a134469e40b589fe06e41ac845d064203f408780b491f3184436948f39a22047c63448f18456157a477c2e1048d239e1158b9087ef03a42e3854307ed238635688c291a317941958916919f441c19884ff0c224aec85491a08e6b10c439a82fd09d923261c692669187069441848418422177c42048b78cfa126c41843b7876e0ef475148a5861201d2450d14310150c163348305106121f6184881e90b34814630483b9c36117c0ad81b1218120d65dc8bbf07aa2eda106c815102e1f3c106482f8c92113a05fc0bf13c5208627a848a903f12c421783588fc713cc22c44c999ca126c67140d98c2213248c0832908e6107406c8faf0db20e0a3d5c4290a491e564a18bf109362fd23bac33b0705176e34785db0cc90cce30882e306624cb4972833284f31ab42a2856f04f21b5a3b5c33111991d9635693568e7314241f947358862489446a472f80de3d143538327083a10cc3f1905f201e0f62387c22b04723a5224bc9fd092e27fa0ddca29094228ba07cc82103760c9407c40fb821603ec387469996a239ec5aa468b8c2e078231ac42106b1043e331810e84a7179412941e3809a078a2ffc66f103d17d62ef883487ab12841ea42e985ba0ba219ac3230669176e32e8db882d3175c0b4445385b2250221cc4530871174627b8e248b9f178439c456d8d2217422b1c6ad014d0c8e2ab8322810719a404141d588660752228c6b108a1157e3568794841b19ac10641a58c6a069201cc08b0071157635688e0857b13d415e4551916e4972292c66f23f50426954869881f303e4084450b91a2128424d8b0a826b2e044908134891b123417082d91601124616d8ab4891b2dbc16d8ac48877176497d44278c22160a209c413092e129452a441394a6127c659436789ea0d9a1fccfc30d410fc644d83ad0172046c45043d18c4a0922133c52503fd06ae85884370abd043e133810f0356170a1b3c68f06ae10dc2484269906218fc33f826885eb170c17a4269850e0a240f380e11d7211a463041d786ae1a3c2ef8381083e18941fe842683a706ec4ea41b98cc610d421980b4835b0cb418e810f096e433a06bc6b10d5a17fc6d38b01012a32b2025c2d905ba2f6a009c0d704d2012c0e381ad01ae09a40258351002506b606b82690096071c2e581d301ae09a447f801281bb1ae4332924901b903fe66c85c919a9035e0d680ff01ae004c1b381c702fd06b60d681c701ad06b62e585cd002606b407fc1b901af035c07f81d71066004c020895a83af004c419895881ff035c07f88330b9a004c0208c4105b22d6207fc8330b9a004c57782e116b1035e06b80ff03ae070c009817f06cf0b841b385c91751075e07f801303ae334402080130b9617340d6ca0102fd03fe06b80ff038606b21a8c04106a106b602580130e5e039207fc01301fe17340d6804a81ff035c07f85cd002601341e6c3cd15fa0b845b543cd85b20b6c560436785c22eb20ebc5cb0b9a0b645d340d781ae075c4ba435191e20a365ed82d91691075e06b81d6835b010449840d781ae01040d685cd00260acc50f82d914bd06b600982b314320b6452d40e581ca2c0c16c8ac681cb0b6c1708b7081af004c06b82b3140e0b8450f40d78b9a004c1598a0305b6078c52d4013835a012c0e181ad0096071c00940258d5a120a009c0250b96004c41981ad01ca06b4419801301ae1ab485040d7804a19a4419801301ae06b41469181061a09749838bb706230ad451e430d948a0ad45df41ad84d20a3206bc013004a172c41981ad01ae039217fc6b10d5a3112072c9991785035e14681ad003e0cac2e292fb00960c4428081f501ae03ec2a984b70ce6010441980e4835b06b4146c0250026173441985cb03a6323a076c4f90519004e00982ff01da1dc40094275a0c20f32009c1d3002600942e585cd133d03b6009802501da1ab40e98d7681db09d407682ff8386012a13ac0ed002600940ebc5cd125d03b60e980ec8373007c15040ed802600942e585cd003e171469381b91ad20acc550810301da172c2e68d270cd2201400f830d1a8d06e601280130b96173415981c91541039613a868f0cc9) (q (ReplayFast.packedGroup 6 0xfee24a8c8c87df1ac425f43e9892a33b21eec6af0d622d9a1e6cb251626125458b43cb8b8a15c400943c181721e0a1d5cd41093e2a6a1d2c0b90f0101a60348b88874734941878cf483f707ec1f7439f8d5e1ac452b43999a22346c4878d2487174c4c402438983b21cba17dd1ef05f50e1e19585e510550df633590e6869b35346968f731ad90d166a88d31092a35c219ccfed0c110cb65c88ce7012a2c4a18ec6b10d5a337a18dc39119e90c0e19688cc860305f40db86c282db148c0b642f5874a188c301428ba4aa4682144c6bd0756180a143c54101c909a63df905d09c1097e2a185a081ff18ec35880ff19a9094e9258c3e843b324c2e58c8e83f7014c05041f989e612b424541858d1e18842ef818483e71abc27241e58a2a36ec24441e38d1e061207fccaf199a32e407f840081ab035416741d98c1e3f9a0e8c55b23c906b616781e52459068e3359344833302546e641858ab63eac7f985ba82ff41c40bc412f8976104427440a181420fba089cd3311ce32ea081c481071103f68a08d3481e3085411140e584661cea05fc5c7156101362a1800b8cd6469a002c1a30016071c0e4937700160a8482c867703c6013449181e703e607ec0fc85a7035a170c14480e101a6033c7bd80bf0cf21a44072818510ae106c28c80f109f614fc249800501fa2abc5588a09152a29845538a211556293c2a2861702c21d6a07ec013079a29f45458aa9154a3df44da400580164ddc15080e5030a106c28c80f109f614fc249867703c6248c0fd81f9009a169c0f981ad0b860a2405f869101a6033c7bd851120b2040c246893b000a171c6988b2f1ac2411466d4005830a106c28c84fb0a7e124c0ec80b901c2079c09787d50f4a258c089834d06be0dd41bb80fd090631240028b6082271f543d2906b0226489c225412f9ea641b46c241139a6234cc30b812e8207002c9bb82a101ca061420d851901e213ec29f849303c6013449185a703f2170c14480d3019e3dec42b81fb0cee07cc0d680bf0d2219e407081e700260df40bf86c5043a087c2d583850612040c69d844d00261e8c08987d31b063ddc6be417f802609a2089c7a30fa63d4c49a41038566319a078c00b26ee0a8407281850836248c0fd81e31c0619dc0fc804d0b4e07cc0d685c3051202fc348867901a6033c7bd80e120b2020c288809d03ce21fc1d8810301e2044c24b8a73040e104a078caaf14122a3454a8a61154e29bc0788a208207040c5c285510e420f740a1890a8207040c0bf806d0fe903969bb80e50015044e0898941016905fe081893b091a0664913844b0f461e9c3e9870b20da052c6a8811f1935040e081894102fd06665898cbb1722339c68d88f3012a058472e4135a44e11a2097cb131976346c47981611df9044e08189a90169040e04189a912ea040c6978d0f18ce34ac65c8d190a863ddc12d8d5c820734ec22587a30fa624d42ba8f77061e33f2072c95b0a32188c36240bf8492249c28c86fd0ac902d689680e4809b4ddc0058031005e00740d6811303a1002e05a81c3016a040c9bb82f500160a1c04e804d063602fc347825e817f0924097839907b101363b8804d04a6040c17a8287006219dc0cc8411053e1974347869105120a2c05c80bf02690a2e03d841f02ae087c17d428788d60a1a0ccc61311d504d629083a2816b002c9bb892103e607e43be868f016a27148108184816b1df432e82890d22248400581f3046a1f840fd937720b219dc05a81d3099a066205ac02f0efa1974144868f1242002c0fc81fb26ee19dc10e8113063a0a2c05a821f071604d41c3428b805e044c22a86bb0c26097e0c280b9073225c20c2c0bb0c4e06cc362413587f6107a072ca8b155229f41f48aa480174ddc4cc800b0206013417a8561053e1974143828901ca3fb41cf40e5853e1a3c0ab81bf1fda087c05d89430c4616c2005c99926ee416433b892103f603940e98185099a0a7c32e800b0511039614585c5124207e40fd899920b219dc0f1877d0cba1964347828901ca1334089802f043a39c47f683390c1e1cec1e586ba81cb24840fc877d0cba0a2482f81e3051607ec0f98999026a4ddc82c85ad063a26ac403868f19f217140f381d92042406410e841f05f60e1424983030f9a21e412f80e5152a2a342848a9e81cb039418083c0851724840fd899926ee416433b877d0cba0a2414581d3030a1334005c1990f82002a0ccc21d1fda087c0cc428b8efa1974144868f124207e40f98999026a17a482c81e312ae217449081f90efa197414481e301c207ec0f9899926ee41642d689ab101e201c18e868f0cb2196c145849308b61ae4119821f12861822145c68f03ce0a2c4978d6d19ae2cac6a683451abd203e4078d751aaa1274558485d924207e43be865d0512078c34781f3133204d42f4905910ba255e06284cd0226033c11981d9043e255a42ec92103f21df432e828903c607cc4cc93770b5a26ac403868f0cf22174810821d0a2e087c20f86c505f6185424983f890bb21744cf49ab8752226a497c98d0cd624bc40587d31eee35446b885091ac126a635083cd102a1acc35786b1210e330a4cfc9750f3126669bb826490231a44311881093231a4413386fd03fd263635786b1199124be4058391125e1f4c8368d6c92f71abc3588cc292eb1abc3588cc692e3) (ReplayFast.packedGroup 6 0x3cb41168615088e0c2a1f8c6670da20172151c54b11e109ae3e6826b00ba14e4732426b8146199c02e80050eb6072413582370bca114a135c26b1f0608d488f802d054606c44164169842205a217ec9851d9a3d0c17e83f08dbf49242c346d18d261ca2229c1151f763dd47568ee7047a21ba0cdc19b08a60b7c37c41678d2e09ac7c18f7102ce447c73b899523e518664bc8f4286ab147c732405d80ba00143ad86190cce0d5436f81ad0082273c17f86d08dbf186402e83550dbe070c12e46df8c3201743338041000a0d544e782ff0eb61b4601e88310cf20a7a1aac05d0cce1864002875b05621b7c1aa8041056219fc33486a1102a1b44020913306a21fb236fc667000a186402e804105620acc33f875b021e1b440e181ba8da344cc41886a100220684091c81d081e048a321c7230326388230cc1c700b916a6339860d1501169e35786b1187915b6197831f0c8510b645c8c1487d70b5c5b343558a0211641fa92b2866f246c5fe41a196720b645e5410f851a043a008c0111681055659f82e115a9050656886dd1799049e16f82d715c5036e16f82dd1569030620780951b3e3c3202ec0db0cce00143ad85e50146050402e8785021e25b43f082b101820ac44188c6715ea03bc0d2410f814e2ff460f8bc70d5a245a02ec10f0926017406d81410bca199c158825d045201ec06381038446049c081410f80ba2c343ad86670bca028c06d805d02820ac42d480c10cd2169c786840f15d903063568da716ba0254579405d81b60504002815500ba01fe19b84a100ef046c56b405d82aa124c3338005014e158c06d8141014617943ad8669100a1e84216813b00f6088c9b7911f088e3c3430a83eb0c32185c206891d241e0c248d7807f021e017406080770dbe1f2c0d090bf0ada0d5460287b117f110b612e82b30375055633380050ac605043ad86730922066c94b842d02aa4afc1fc41558d22429c063851f02a90cde36882df05ba2aea0a0c141045a036c0028145828a1a6c15881c90de905160a283371771051615981448efb08b40e4887488e307245134145828a0cde11681c910d505160e48a288283050458681410bca199c06d80050eb60514865807108e208b42c286eb01ae0a841ac41418cce00143ad86730ac6050419b807103350506418867b0cfe4afc5db8bc3096645b40a046d196760b8456845a995ca312c62a80ef11c1169e33488310fda18fc33c85ab1152317a248c66910621fb433c867f176e16ac5df442d814e185430b86c10d1e240a19bc19b13024a5c1e0817b005a00640178235021105160a282b11062050431f8c4b11522b920a2c6af0c7619143568d17028a2c720a0c6691062202c0a0863d0c7e19e42d487e71ff60e3c28391e681b7036c0d6c493070d054e0a982df05ba27d20a9ca0b05c227da08dc2e10b4d036e002811b12a2046c333875b01b61a8474386790cfe1c8c64e8af519322d7c62382370bb210ec04a822b0dd63a5206dc00502361e1433380db102a19a46b187ec82371d6c08d81530d42460c33e867f189a314c482839282a7199c0028669102a054c5838acf15721ab49714153902a199c00286690f5e036c0a9417f8a0e03d20a9ccef0fd9046e333815301b7036c21884f30235036e21884f31c0e154c2ec868f0876017c4408325066e036c138817f0499046e2f2832b0b0a017c46686610ab248b408d41538f9a199c3ad8669035a1a8431d863f0cf219fc39184910fda16ac0a98c8915da1b4461f41ad8f9a199c002875b0cd2206c40e88170db61f240d6868f127a10b458c8abf15ae0b7445c442d9a26205c334842d07ca169e16f8b40835b20743e4881b0db61f3433380050eb619a42d3877d0bca0cac2c286610cb206b449e85b88efb206c36d881711721e0c3be45a7903a1f2440d86db102a1f3433380050eb619a436e85e5065616143308659035a24f42d3863985622f4a216c817102a19a421688b90c711f861588c568283050405347cd8bca0cac25e882a89a7029c2698ada8f5f0b8416f8b388f072c6c30b8b1c8f0306fc345477d83c222e458c477797c60ad45324771928a1fb23b5c38d0c2a27923adc5c51b9e004a397c1611cfd06d611988868047008c0da889301720eb4275472190b6214c42783d510bd0a9634982a489b308ac26c471399620e3c66443a5874a4ab237ec621110d1a2e9ae83a28cef2a541c78a6e896312c470d43ff87fe0ff436245db8186454a2e1ccfb1abe0e3c6bf40098a1200222ddcccf1976125466043a38c4602ea149cd251ada35cc6a283a3052516c612d82d9138116b611587530abd120e34284828b571f0c3fd893c89b3058426c44918eee0b6424845a7988a30fc61b868b18850b2e0b082cb0bd61c4a07fc97503f203fa2bac2250acb0e340244551886211c42ed453f8cd2201441887a10c7e19f433f844b18b514665c88b97092a2e92223c669088d144625e872e89c3004c6488c6519120f5462a43e987d233d21fdc3fb18d1125e8da8d2c87f70fec63b448d861e4d12244c429097d120e3d79032847f2c846b48ccb047e35aa240c48118ee1a0464d44818d061a146a8446b8ed6233a22acb97012a33b220dd1ab1a41104e6a98d73092a34ca200c32b001d0e961d284a7093628521d2ca17093e2e4a1c4c4bd0711046e08d91250749)))) (q (q (ReplayFast.packedGroup 6 0x84427286b10fda0ac42d58b5e8283017410680bd000a02bc33481410c7619f433f87ed09222f844e38bb6841b02f402e80af06e63ad40f5820d16fa228c33d88310d5e1ab45bb82bf16fd083675a81eb07aa0edc3498e650e46141c29a86b10c760f741068b648a6b19a441882270cf62eb21dbc3d51d6a07ac1db86af0c761a8423e881b06121b6c3388b8f136e2e6a272c2b116990ede15888310cf62d6a1b9c0050cd2050431d86790cf61fb45f485ab1859050600286a1106211f435786ad014e05044658be3057f06fc05d83a3057314841d38372828320743e4881b0db60c2409d81410e46028c32e86910ce20b4429a81ab1fb2176c1db4141828226dc36340bd80ba00140578023017a0afc18582b8857f02f4057800500460ae434987230e5e2e8c5cf86a316d10ae675a82b1063102f6057805d000a2f9405e82bf183502f600282b909ca2fd435780bd0df230322a7c2111cca001c0bfc5f50ded017602e80af02fe153c3498e650e46141c2db86691d6a07ac15a8a1f141e1bbe35882268b6f3ad415a81eb1421153e75a81eb1b9505fe75a81eb0e61017600280af00ba1a3c0bf80af000a0afc33488310fda19fc3e18491176e4ccc29844918d1e00142d588f510822f1a15fc00511be307c3778841092105fe997856280bb19a415f805d0cea05fc7328f2d0626141c30a839105ef19a4358863b17b60bdc35043f18cd220c4113867b185905fe3348a770d4220c440a881d102e1abc35887c90a9e1ddc1f8817f0a61153e298850717122f6c2db842c82ff13cc0bf405d83561dfc21c8bdf144e03a43b9805c857f2f9456b8c1f18362d045178771012a153c33a86af0d6202f46068bd3061213cc7a188cd062603d415f85d5177e147c6cc811f18011dfe56883d5159d1dc65f28ad717ea306c517854312010876419821c8eb728c42538c188c9707ac9304629881e4d14411888f06121e4c30a927d24ca1ae443841678cd2201400590370c96150c1418c530c52059a39ac00517d91cbe0f58eb4841b1a8410686f9861226da21cc669260e2e2431d90268617084405a42b9861e040a0a0c669102a10e40a040af839202ba05ac07b133902be05a82b900461a4c732877f0e4614547968507015e0c2c15a885f04dd0c2e30a830b11c60e8a057c6930e46066c73285150efe08b439782b51cca14543498723073e08b437b840b0efe20cc37c84f901763a7c431883f109602bc2a182591cf11be633486f88e5f066c3498e650dee3cb436387290746210c46b88e9093e13921dccaa90772287a38bc0a300011be640287d10e2e1be45088a690b3229b238bca7d1426166453c46f9861e12348728a1a8def08444d99245112502d600280b5004607242a8cb6d12ed0c0659e82e115a507ce33a80050d1e363c2a892bf0dde20c40f987230146289c4fb8a0b145a289418080950bbe1cba377d3310ac5093e0028976816b02d43478723007a0a8206ac24f227902d601180b501aa0a560e482918926028c34e800521a214f46c7880308ee119c14882b1141a292452181eb0a861abc00542918a7a19a45058a33145628b45138a2313ee150c35788b9085202543f98291052a398a233c2b3056a127c5dd40578cea3b347a180570612119c92441f38cd20acc15a814715962cd48e78bb681ab02d401184bd039213e433a800521a214f46c78803134a07cc37787230d761974309891901a91bbe1cf883083e714f415982b5178607cc5de453d82a60acc15a8b8a816b001405a8539839212ce11684858d3621d415886f48243048451943f78dee28fa05ac0050046072425990d107ee054c08a8485014608b44d280b50d423ae4418820d1bb636ac6d183bd04fe289a242c40d045a269424280b489670724002802321a20fdc0a984b3134a20c435785390a7a1bbc51682b114850fde15982b5159625cc5db8bc307ee2ee2377c1c1219601c402186c50746371a354d36f017500469558010825f13dc097456189e61cd2033c01b00cd09b62ad826c85eb158417a4037886600da2e7c5cf0d5103ce35780f2802b005425846d18fae226234bc2df0ddd0f4634783d08b7f126442845b9800a43ca21ec66b087914ee339809688a30b6c228435186a21e1226cc5e5120d0c4e40c8f7083530c4c4f04133835204ca033c02900cd03ae0c180ea85ef205440d82f707e1114e6b48d7903c233da21cc669102a0fc41ea85b917ca0c3c10641ab83562fb21f8cacf0dba2f2a04cc493000a02643be43ab8d622002185cb4317ce2b640538bd509b2303a156c1610b61093e16f82d715f9084e1d5849b094e2a220d5cc1f07aa2ff20d4c089011a13aa0b3cceb093633ca081c66901ba2054350863b25d103763cf877081af1ac43568cb68143108c2ff405d9062230c33d824e80470174002866701ae0fc421d81a922c6071c02086b9063e0cac34b85530ce6070c8f687170b7e10e406e80a10a7606ac0118213055903ee32f80fb2561035e06b832b08760fc206bc0d70cce017434d816709260fc408181690189059e06b866700ba00143ad86730d360c2c1f885530876175c3758167046e114c2fa84cc8617199c02e86d10bae01ec7a0426b8c4e3cb2081c5d700f6040c93a40d784d6124c1c3826b0cce0174002875b0ce60fc42a985d70146059c06b819b0392) (q (ReplayFast.packedGroup 6 0x72456b82e704ca2b4a095cacb056627dc33f887303922b5c4c88ad309361a8440e87c917122b7a094c675085e0d3c094869503be11b401940af871a0894304407f861e113a035c0951e39015e24d8bba802b008c0028057002a1a3c035872301a901ae00a868f0046015c035872300fe20cc1088f2d081604ac30a8621107a111c4e980ba80ff063400a406b802a1a3c2a78372802b008c02b80050f1202bc0118057002a1a4c391806b00fe126c11f86b112f60d5465e423f80463cb430a8e65106619a43f687fb0c5a274c1338d4a80ff3cb430a86930e4620cc6b58ccb0d62111a035cf2d0c2a1a4c391883300fe08fc358863b19aa32ac03586a0847f19a441887ed0cf61fec229407f847e1ac4665401584ea1a7c0118057015e01fc13a8493057e4574250849b00f60cfc01e80150d6225ec65a81f91979005624d866905621fb4411885918a22d646478aef192631bc3fd8793081e1a443df926526ea32441c6830900290afe0118057015e09d4002866918322f9c613849b081e300c3488723057e2f5213ac02300ae2a5c057800504ea08769a582b1043909d600286a11036207436d87c902d609d429885070d8a1854316919a84eb2f9c3388c2680ff02bc0118057000a19a41b988330d263cb4391861500fe09d43ad835512f61fb43fd85fb056a299c0f08aa480ff0dcc79686151cca141c3498723106602bc0118057000a19a42fd82f700fe0ad455286ef14b50bde5f382f707e10dce02b8005004643420bfc38f1d4d01fe15a8a6680af001402b817f00fe1a3c391819a8697141c032428f976a0b6c565417f800a21ec137407f80ae0014057802302fe066c0d587230926197434881bf00f60b443548f8f0bb6056c10285210b2601fc0ebc2b1045106ae002819b0e4619e43c280bd0d42206c40e86db0f9218b430a86c50a0e14c408d893e82ff015c002853c80af015c0d58211016a001e10880071cca1a3c0bf41ab80ae06363478723007a257a07fc5df0926001495981d7067a0c24128868d014d01761588a3a80af001401180bd00ba02bc0118057073e128424d818d03560a3c349872301fe0dcc0f5834a86e739945ba88a304cd0d2e24981670d5e1ac46df861b194e0d2c65240ff9e5a185434987230816399407f81eb07723de43ef86db03c22eb41b98b948773227c28b40ff8cd2421c3fd81e101fe1ac412c86b5001640543a8854306120a0c69783b91a9d03fe66c8cbf0a8603fc00541ab831a015c02e839f00f6126c2508493015e0cfc0d591d903d60ac40b386b1186d0cfe95487230cba1a440df80bb05a2176c7c7815b040a0ac4290859318b506ae1cf818d00ba126c02b80af035613947bc82b10db62d7c5a9833f03c106ae33481eb056206ac35882590d6a002c80a87510a860c2414189ed18e20ee607084b0835730ec1298c4315c610bc2a1809508da002c04f8d9a831b015c02e839f00f6126c2508005031a1a4c7328f2d0e4618540d588cb04ce2f820d5c66907721fb435881ab166d0ee63ed87fb03c230b460483738cf6150c2d0820324bd06ae46383b8831b0014057805700ba0e7c24d80c116722fa45f6837317c10306002849b0cd20634954872301461a440df80bb167a302456983ff01810636002849b0cd200f40c68b37167a2d243588691081e1d4c447418d800a01ec24d84a10cd20ee4358880d10461f943c9818d12a62b6c6028c2d0d2207e420792651822252c1c6847f06120054053418d800a19a435888230e3620343f288670ff6126c2499345061206ac7a184d3012a19c46048c15031a12c2269c00515be2b4c4c884d28357219c3fd867103550ee65ed8bd7159a2f345e7823b03f204a421780a70d8e11b405b8628873f015c02e80af07560ee434987230a6a2de4679839f195114d6057805d00ae0eac1dc8535116209ba29acf2d0c2a399428386930e46017424980af0cd207ac84385350d62002c80a86490a860c241878b231a3e3d0c2288d568a6b1fec3168ccc877302bc91a80af0cd2013439180a30cba1a4416882cf1f1e08947eb921503d600fc7f5864b15d9013690a81eb0562321c0268c3e8757124c0028669183e2d0460d8be515ae08ec33d8543012a029c1d586931e5a1c8c30a8bd30d621adc9a2888f0fb601ec184840d0eea167a1d5c67b000a237c56b84930cd20eac5e987230cba1a440df82d10d520e8c7c7807b0d8a056c290820487571ac43b6848d10464d1425f8bf50e360c2421089b708be30340c6c0e102c2063202bc05d092600140578669076e1a4c79687230c2a14d425084a70756015c5348a1114a20e7e2a181eb0b6d015e1dc840f03c2223c3fd86b1073e1f3c02b8a5287730ee452f87d31ef10eae51b8a270756289229ac0af00ba0edc34987230a6a1cc40f582b51532013452c45b78d62002a29ac0af00ba0edc73280052566237c13343b7800a08341cb8141094e001434d83b7255214d413283a48a6b07ac843897709231fec33843b7a59a07ac1588a3b14920136358804c872f001410684a7256628dc5198a0b06e708ec0538311902240a435442bf8d623c32106d26925910506158831080bb0014011805d00264cc405ec5cd072d017602e80bd041a050434787231d6a07ac15f8b630d6222dc1588b75138e2d3a15fceb503d61a3c3918669016a) (ReplayFast.packedGroup 6 0x1e7c15882e90d31043e087862d0c2e23fc5fc81ef183504ae1ff812b07b2065c88a412b8736037c83586c48253101c20486c4824f14843128e8c8243097415880c081d70e848ad40c1837612942538bf4817b071c012409b966a219c5da404d8d620b5c3f64025800a0094009804d0ace02f4404818481331b6c0e74025800a013401282b10136026406081f90e45030639185390d221e5204cc09b09260094158804d018200dc04c81f901d61b3c1938f9300f6048439983830bbe069a090c41920121b0a075cf932565026601e819b056202646c781c905420ac436382b30cfe28b45128a2b1466096c24440c18136124c01282b1009a14e41148aff0f2a030441080a70a8a096c35882b10cfe19ac0cd8127222e1ad4182875f17e60ab459d40c181360094158853906221e5204dc04d01360094158867f009a03040cd86a1102a1f3c0f18155226620c2060c025056219fc0759133018103ae01282b10cfe03ac350881d0f922054026866b0336049c07f847d0dba0e841848bd30256382a075c04d004a0ac40f286c70cfe03060cd8830804b0094026809b8e46197432c92a90c0a0b3c168852f00ae482427a852101e9015e30783a307390096012804d01d604840f980570182026c24d8f93025231ca060c04d00ae1a7424980c10cd608fc2d38805206e3e4c4ed82590dc61a9c99880e108420d1c25f81eb16b5015e7c98056847f0e844c241f98926448a0f9c025024203ac09d80c10cd6260c12986b104b2202c40287d3206e260c2b381f309422d440f590e51eee0c2411f41f395da317c18c81f2824303ac0608025009a19ac09082510b4e09d475a8831101618f433e81f90fa607ac2b7887d16a509d6060804d0cd6026c45b88311016201435a863d0fa61d0c81b875f0ade0c2440f8c73257e2ba45a980a518750946090804d0d9e03aa04dc56719122efc61f8aed0632026c5ab4121818219ac09085a704ea3ad441888050c821e8412885a70cd6030441187bb0d6a1d7c0538acb176a2ee45de8bc70596111a13ac1210b4e03043358eb5106220143d081f904a307ac13f869883f318fc5658bb514ee2ef41a5845082430134075812105fe0304418867d03f214fc95f863718e907e602684f50972122a094d2f116a50486060860f05da0e8414289a506b21ac4322861f213630e2075c025009a0c3407584a704a20972075c0250182013407581210b4e20c47c982908243013407580c10dca0bfc41881f9052103ae06080eb0b4e0a3a075c0c1009a03ac17f88310c7e19ec148828706ce0482075c1150182013434d82ed099a0a4441886b11b5603ac5714025809a009439180710cba18140948145859e48241684025809a09d401281c90a2212ca012c0250b4e03040a281c91b1e20c4148c67d257e0ad4520428f906218fc14383f7144622a44fc4287856a2b2c20a8bb884eb013413a88070a7109d60a280250b4e03040268d8f030a0d620a2c0250b4e03040e4822d12ee3ae4418853f04fe4afa012c04d028a09d401280c10a2a093419e835884eb0794026405780ae2efa128c49b1f262902114cbd309422f320f9c0ef0505078e0cd80fe828b124c0f18f450289078e27a85132319074694180a6839f0e8427a860f20560f7c206862b0c2a1ef41bf81ab8a4202ea0c6c62103c5059e92a8e0a82ab13fc21883a1057a16f4184802d050e15ba095c5f3013a197c00d80e4825313ec87486510cae0b440e786c2824f066c5668acb15a22b5c358891681ff19ac3f690870d8e07ac1ee40db82aa0b7c0aa82dd15790306093828e809b159c002804c80ef00bc0bd404d80ee013406085cd0fc103060608077009a0ac400a81e7189e2b944828c5705be050475c84a1093601ec6258c4d01b6177c09440db828200540f38c4f15ca0b7c62b807b1d72126c250849302ce1ac419f8c36818301dc02681c90281026e3c38f5280ef013403b85cd0e6901de026807701362edc1598a2717ca232c00a807b0bbe0304250849b17be04a45f040c18e6a2b3c00a81e70f5e3ae204dcacf002a079c04d80a70f5e4bba04dcbe917ca232c00a81e71eee1f4c40d8e87093626445f04077809a2edc1598470809b01342e680770562026a03bc04d00264cc48cf404d81b601dc06082b105be00540f38eb501fe0134391865b0cba1a44167822903b611b4100404d81fe00540f38eb525de0ac401e807b009a177c09584e1191204a424d85b482571a3c310825103a22114114404d83ce3ad42498669009a0f5424d812b0d62002c80a88050a860c2481b8c6318e220e470d412b987630e4348842f0cea11b42dc40ff802a079c75a92ef056a0ac49348a4b076e126c310855b23622902060c1c9002a079c15a82b105be19a44bb8a0d1d72124c0608a3b045a2024148848481830b7c358825907ca405481b8309061e0a0c070818c80ef03040f980770336202439181ab0d2204aa060c1f3002a079c9778eb5014e03fc99880c081ff0e5c40480fe818303041d541f383e6072429e41f384ea00540f38eb5052a07240f94275802a079c3be8eb4847f28fc63190d30451063638381c9147d04ae24d830081b704ac396812b002a079c15882b513f2072457680db25de2bcc43b81e71d6a126c4c88ae8825704ac2e68ade82572b2c439801503ce0acc4fb812b014e))) (q (ReplayFast.packedGroup 6 0xca4054c0eb059502660c1860680a707946468ca10742183c64a8005050a0bb40298bc9193631dc21882df0b8e31a407781171ee60c2404c87a280a7060c65082a30612277c7c583a10c1e24ac00282851792326c16f81690c2a1af40db80490e7632543c580a90d621034624910b02ee014c05b41b785460c247c589df036e17f41488c49060e1ac4332878b0ce63252148c2a30612277c7c582310a762d841668f13192a08446c5878a82d300145e482df0c1e0e841428c9b19420a8c1848291192a1e6c3c587d70c8e1d445b0821102d20a0a151cf8b13be06dc307892b0a1e02ea135c92b054109261788095030613cc07a819d0a42107c6cf421183d600145e441818ce600aa0b4c0e7149e038407786e318d1058e0f582590a8a0b640ae8181058248c43ac412d897a01ba072c41d07c102ce510822b14c102c6003927e811b0d5c34a8162811309745274085896e117a015c6111fcd00a699f8a20803f0d0422e4017805a002e00c8200800f001400381c90016005c0b480170016084413780891ee212d49ae89870bba02c4046830b03ce39940e18287054a45242838e0709da09544b286b9113a0c2400f4017801609bc00b80290491002e0e4800a803f007c01588df12ce0214444401f91fa25fc0428896801709bc059904904de02247b8808d002e00a400588e31272272489489d705ae007c0968f2d0386080445986152596005407282a31395007e137800b1362007c058898b09363a1c40a879f03860a1c4458e07129e25aa003c00704d50c36280845884d709bc18680b3a6ba02cc135430d800a002c137885f11c60ad482489d6860b4d4c5584303882e008a180c22525850ade35782b685ff13e426086cb096e0c9422d410189fa04041988316810312ac04042f7a3020bda174c2e914410bde20e84730c220ca44fd900485d329bc08a861d01461c3450442e78d5e142411342cb8c22155400783a1067105be350881b0db609a201cc16f00710a7614e8559124906260ae8188857f152c2af42ad884a1abc90b906500760c241f1429d864616cc3b44295806e1b9c484932c852315540f84253966203bc69941a79a6203bc59740e381c21b8a045d1312499021e5c880ef159101f63589094808b08a414840278d62094a005c0870ace00140d3826f0112005c013904910da23f47b889470016071c44b811101ce005c0458029011244141008ec51d7a0b0c763400b810e09bc8248089034e3dc44a389c3000a23f44368567220a23044f982d70d6220dc00f807d0cd60b148f8804d0256002c02287c3028e038c2a3854917120c52148ca3915c216fc605428fa38a41b20eac15103a90a1e205852884fb150c1f3410b82160c0a13ac6b10d5a29720c8c1910f35094e335848c84a31f6c12f41a7800a09bc0d393730969069e0e4844104de02247b88087128e09444f3800511fa023401380170cd6069c0e1928d112e038408c889b040e26b2128c26f002e00a42b38249800a080418541a793361a042a1866b0d62096412489ad1c0e25fc4b281a684931a04244423f986a171c617419183221f52114c70117ba0b7c582420d841a2d2c16c8bdc841b0b7416b8b7283f3150c1d941f383d6002a0d3c42324220f3a0cfc4230d0215320c8c7a50899045e2a1866b0ade4d143ea864522e503fe610910f17fd021e0d3826f002e00a42b380050402021c0e380150ffe1a4c1168e650dee1ca2043c26f034e00140448f71096a009c00b883303e6045c0fc8087033e03fc0c883551086234c46f8873118e1b2446d419f8e3e268c0604087810e0224281819e83f3159c39082b511a6237c1ea88ca83e709bc0d380051c0e02247b8895d096a20cc7968615088e21a415a88f4834f07241378017000a009c0fc81a712c2070c0f941a783f209bc0028017004e070c08c928d01ff02247b884b50162023400b8029106603fc46b81a7115503fe2b38201002a3dc4419867d0d42205440987a901fe1c0c27a80430a0e11ea0fcc26f000a159c00b80290402070c00a8f931c0e02cc058852883e7046494641a58cd63dba0c8c2b5034e284c43781a50321078e46c84c883a307ac09541bb80aa08020d7d17d035e056a095c66b0255069e16e872e832320c475a827f0ee505c635386e900dd050633a860f08620a741d088611f16277c0b880b703e21af43bc40eb8c1e140c32a80ea8267001404d41239522106a087c4f7232e04ca04dc567004a026c0e18550817b048c350409b817a06444bb810f034e083401285670496184c0de809b094e126c0a082b12566210c4c84141908e29041d180c681370644106810f028206ec5c487c30f8a205c35086790cfe1c8c04d41bb944e0acc5db4141856a0ac40a08a0d05ba10e20d3c20d034e0ad40a083d507ed069e106883505660fdc1ea8a268323070c012412b900a4944005410f821e19d40128807032200f40de829f0d52196c193812a824310c40cb410f817a009428181c323da06f4090810e82ab06f4090c60f0a06194c3c680570491043e01281c30a0647b40de810f053e02ec32d8196821f00940e1850323da00940e181d10d5a048414f868f0d22043c0aa41978a424c42087c485004a01044d2810f056a49a413e827f22420fda0aac9a522ae0094020885702aa043e05389a50d42206c36d810e82ab) (q (ReplayFast.packedGroup 6 0x107417b838518520c240c8406d80da052a028c00505660abc3558c0b023e23f406881c70096001c25e84f911a211dc61482cb1b66150c79d8149028e01e475d81110db2034c0678e6f061206e40c388248097012c15782b3000a2b82025c00715ee0ad40028aca806f03a40738bb8806b020404c860d00a23054339803717fa012c3d0803515022b7c0808a37094a2682080c1c9006b012c3d08817010200d404c809d185a014401b8aff066e0414743404b806a2d2402580510cd210b204ec6210d1e0d2a04cc03517b6014460a809d15be058404c8007178e096c33f8013014e00dc5fe84250d5e19a45a485b103de1d643ae8c1f0fe61eec2a58361049a30b204cc28d006b02745a480810132029c3068051182a1abc339866915be00d435d802b064a0aa45f64035806e2bfc3c28adf01022ff40288c15000e2f1c33f8101102a1a8401a83ca82032d240288c150d5e19a49ab4099806e19a42f4801301322bfc0038bc70cfe1a8440a8b4900821d9456f409983920d9a028c10100e22d2402880a717b608ac0978adf00a2029c35680990102008c0f38bed0cd201cc5a4412f838e04060808051014e1ab4009803717fa307c0f7867f000e2f1a080c785051a040460f84f101320204011817303ba08bc28a812e82030144295835080a302043068673114e020430680990046079c01b8bfd17da19a447a8aff02022d241388049050a08940ed8c2d0cf60144208915b15be1e1404a8073048a19143a088170f421a84082844880a32d2404c80810046079c5f6805900aa01441e585d11d0e2b7c3c28815012a1cfa138c0810132008c0fe83a90102026401181f511ea0404138933b0065040608084f705fe0cf460442ff8ba62f6c358803715fe2ff404084230cfa1e64846810586120f2a080c0810c1a1d8404040a981520a9a04cc4f5111a020201bc081013a2b7c01b8bed169202543c2801523c604040f38099183e19a447a81f503fa12dc19585e50b4a369c05388b700e63024112822b095a2f6c4b78661059d040604e8833004a309c06cc32b07950266040803711ea008c1b381f503fa0bfa01bc0370103026c61340378662020460f809d006e0a9c60a809906e502760e183668103020408083668103020406c8366806f00dc1aa83311e8613041b3403786aa0d9c23583310c2213fc2608105006e02748d04355814e2b7c1aa8373981222fc1b34355983e0d5419883cb0cd219f435088150eca2d2204cc67d06620f2c1ca809906d710341c6903086cf001c4bb43618a0e145426b8c1486ab126c7c98c08869f013c067819502210d2e2a9860d0dfa0dac7f68360868b19ac01d433f83922152100c031003a0802165d34b0595048e0918412866b00145fa8335000e317c157844114e90cd6692800718be0ac40028bf4864b13ec27e8014862f30d416b8ce085373e547e9859d1f990a567cb85971f9d06d637681b481ff1e5407f40bf817e4d0455340bf8b9202fa069c1150222034c22d42498cd620320d3c1eb0535026e003809a829b0c8c476833481c745a461a40d181a20cfc59783171ae22ebc17080071936361c0718cff012a103c0028c2f0cde095c1578aab029a35ec85d8249050603840d3893700f61314184883a834f2ebc19f8b2f1b0e038c67f83171ae2103c06886af034d09265d7833f165e0b846c380e319fe0014617866f062e35c420780d10ea240dc35a88b9034f1ac46b0824919b505360038c9b000a30bc1578aab01a2279c195867509b2179403d84c5085e018c415834f03be10fa071c0d10cea0cfc5978007193605346bd81a7000a038a0d3c6af0d5a358404b8d8481c730bc12b90bb0cd62ebc1708805206e0abc14180e31555053606880071936279c0028c2f055e2aac262829481a30c94698833f165e0c5c6b88baf000e326c12b81a701a235441a28f7305ca1e9c38e814d1bb233fa0a6c27721760d546bd40d1867e069c0038c9b04ae34c43368b2f175e0b840a68d7b01a23614356834b100a40dc141835583ce105a1a5c0d11b0a1ab419f8baf165e33fc698866d05c21ad438e8dd881a305346bd8673067e069c13b8d31165e2ebc3068555069633fc0af80950002161c06880d323490d2e19f8b2f05da1a446b083210e46336a0a6c33f034e001c64d825704ee34c43368b2f175e0b8485d834b050633fc3a8814d1b0a1ad435782ed1ac105365d7866d067e2cbc170814c86970ed469881a722560a0c8df874f0ae61e944174317800e326c0028c2f03920c5a1a0c66f10090cfe0028c2f000e326c0e18316864b001461743198a120e4218bc2af15550c46337804c8617001c1578c68860f2bdc0778c68859b001c86842cb847e30a2160c22d2052072c34880c7037a0e8c39442a58ff21bea151cca10136324a148c0871695022e045913115c1098e4f2848f22fd0186317863300c2004a12ec54503d60b7433582831e061d1c18486350dad07ee2a985d9084e008a0dbc50b079905de57b8b6124163162044c08904ba31a42518c8c82d32bb404a8b5682830fa4673413d877604f413141178a023b343928763086a07ea075c041046d02de00381328133126c8d14053994202640298af7192a0e84307892b16c208440758c490d6200145e48259050a0bb40a08c9b090231dc63485c70846069204cc09915ee) (ReplayFast.packedGroup 6 0xa94098802d046503ae01280070e46181432e8691026e0b3c7eb82a48133001401282af056630d4001809901d6181404481ca81d701f401282af0566001400386f30b1623f45ee820d0d62096c07580a72516152c10c820b0fd20a5c3fd855f020201e4082c40f0c5d04060a68417005a380c10a8dc081db45942af40eb841a15546e7860d0ae2244419c8309065601e41c69165123d026633980050c2a185c053860d0ae2279436282d50d75022633980410c86374203ec025000642d402d82af05660014610405b800e2a7c9348005145d00960018007004a00dc02d90b51919016e00382b5000a2efa029c00500c101360298c82806f00dc00390b5000a01846508037000e42d40028061192a24ac5e49129004a016c4048c490d620b5c12c804d0d6a1f0c3a8807d01120a0a03ec1470a62141c1e88e8c80b700dc00390b5000a018464a8bc92252009406885c700fa016c04c906d0f9e124204cc005216a00dc030800701233254044c21116c101f60038b61042208ec16e8c9f0716014c3578c8280c3001c09990d0806f001401b4039800e1abc3588c8318921f043914037804a42d401b805b0006001c03082b50de6328416e807d18921c8c32e8605059e0b440e5803901d501f62078007056a19bc358804d0ff618bc30a80c718ee12749834061800e009485a803700b6000c5e488c5166a2f1c33484a70046103c0fa8089012208cc5da807d00c1024600388091786172c21c4089800e273c170804b0ada15c4020405b800e2edc15a8c58806f016c27f926d0c2200940018007065222142b8858103ce1964352804b011200dc04882b500262ee459a80a705c2238202dd26d0c220094001800726ca0ca48c088850ae216040f386590d4a012c0a6805b0112024415a801312ee29dc053816f1785024600380811792327c89886ad0589016e30883290ae2460419187690a363e4c067828b092623542838091193e1ab402d4091934a004c8ce405b979219bc4a6402b924a0cc417180fa804b00ac0038025148242d45278133148e19a47c9832b0fc628f401188b50ae24a4c0f389f906e22832012c007216a293c0018a4500b6292c00986ad004a22da02dc007216a293c0998a47125200ae003802b004a001c51f8003148a12840998a470ce600145118a4d00b6004c1e5860d06120ca490b8a43207627e408a89bf0dd6252202dc133148e12843368103061215c452586ad0fda07bc33c867b0b5629248c08a3c805742d45274025800e001451182dd1419000e0038003004a00ac3558a4e8057009400181c700561aac504402b8d560014001802501222a9c0158a6f156228e412b80290132363c54680ed152a1abc214843d01a2202402d40ed83ca144204cc02500062ac451c82df038e1874141874d0ea21f4c83680d105be19bc404818d04ea1ad2048c003004a00ac0c08a6e80570094001802b0d562882015c02500061aac55881c7000a025401283b501461aac02880030056079c3e680288057000c00280251472095c33781c7012a014443682e1000e00ac46880ed154e2a34342809105c21b443a282468123014425e84f9147219bc1848707214a3d0c06980e108422a5455b82830d5e3a0c3a885690c9d01b604a82e1078a1e3c3c887d124a615ca015c1c7000a02540128051000628e412b886d05c20344341802b01c20a0c3a687d320da2344553402b800a014443688d1219e2a9c05f84211b4e0692012c005038e001c0128003059a00ac158884700da005451e91e31d3a23444fc8115129228fa036c007038e00940c082cc8057071c0038025059a19cc0158003038e27dc0038025059a00548f1822d00da2894047c0071446202451b821714661f642e582a480db289c505809503ea0aec358806d00261c3c053406d9416289c33485550c1a15c4036833881030c2c5ff4079800e48f45f740518c3a2552010c0951695000e11680050042000c3558051055e23f4150406d871a229202dc18d0a21014601086ab0006001c13540218006071c355804b000e009415a82b3004200145e08115006e07ec8c08b35176e478c3864021800a0acc15a81c7000e00945e088c511a1000e0e3800700a200140018025056a2f04462802111a22ee2010c00500a2001c00182b517762f0c0e384670d56012c04887a5103a460c4bb4003800a01440e386ab0096001c0688481179231dc073806d0dea045463480910f3a1e9c38e80031b5a008412a825900b63122010c4230cde0b9436b81e70a96150c64f8dcf1929000e35580d1000e120400280511792071c025806d0dea045463b8c69084602443ce87a90f4e1c74001866f0b1a17fc62480210dae095402dc18905a1008635780711905000e002800717920b7c0738c770902034423c811d027e063c047805b1f5e0084001836306d204f403c402186ca0db41af802100f30f6462c405b811e3b847718def06f60ddc76f8ed9077a316402d8ca10b8e3252036c4f9038e1aac0258005000e01445e482df01ce24ac06884bd11a211dc64a82a30b8e052403c817100da034c184879b0faa1c6c0bb406d9d76050c77340518d56001c1598481055e071c02580051816047c0288bff0c3a0454211809109321e743d387a90e1611e419d806d000a03440e38007186a1bcc0408bef012a1c5a040cc0b0846))))) (q (q (q (ReplayFast.packedGroup 6 0x89c16b80bc828f130c01b84c515622454068868f23022a9c9aa909e828700140478a610fe21d7c0598766825f00dc26284c31562124c25e8a9f00da141c2568a8d0a122a54002808f1d2229840678aaf11aa0574059925a819f0b5c358866f0862277c9838a6e80db00dc26284c3097a033c09781470a0e0014504808f05be164c553866b144200a403687970742038455781110d5a40dc1f2406d9442282404782df0b260e342798431156219ac54f8a6f060a0674932806d0f220c2440581430c95051e09784f3086200dc26284c31562033c553866b097a282454f886d092628841708147155e05245378099033a089c6d285230355052619381670f2d051e51082e1154e19ac54f86ad07ca419481b83050f2e0384002808f00520442097c037098a130c5048a95025e0b7c081412f806e130c2628a09097a2a7c2568a8d085214240678aa70cd6114453084930d5e203401d90650f660e342068305215a13fc193815d07ae183c94b40cf806e130c25e84c514122a7c55884ad151a124c0678a950d5e10a42848005011e19bc16f8227025e29ba09fc5a5155d04be357803b06d64192067c32b006e130c2628a09119a038406787c30f921d24081866f05be04440f3800f155e1ab441141118506001c12b8a4e819f0cac46684f3086200dc26184bd098a282454f8ab1092604bc9178005011e050c088866f05be141c0678f9f09da29bc1c6918101a20a9c55786ad114104be19588cd09e610c401b84c3097a1314558843b001e0344557812f14c222541c689150fce3de4081412f801e2abc2a58ab10c2e2824002808f0cde0b7c2af8225235a072a01bc4c5006e04ba098cdb7004504be003824e8207001404740c1800a0ac4047405b83a6023a01bc4bd0986131402d84c5006e23940294037895a13142498037000a0304543810314c646040304103820619fc0038a40818313142568037000a023c5448013092619ec8c18617102a206c3e786db03c203045428a1503d63d4a01bc67d006e124c00983f8817b023c16e8a0f0082054a01bc493098a00dc05e84bd000a185433e8013026204bc4184131811e0b7450e861711fd04be002808f0d5a29ac79688f902660ac452340bd802619f405e410380261a8440e87c910361b6c347893c806f131402984c50bae001404782b1006d030619584ad098a124c5318a8909fe18448c0816f150d027624993290926025c04e81030182071c19584592012101c83a410389260cac6dd845a8183071c19584591e86116c32d841f20164bda04ec32b0926025c2318f4308b605440698663003601540278023001e0ec491682390d9a2abc04c811d01663a3a04bc51b0dce184493683310aee118c77580d2811f02745188097011e173c51c408f811e0274518812f146d025e0478a37076a025c2498131200628e204bc08f23024c8c2f18a33011e49b44fb8673146e28e48c1881714160f943578563012e28b2047c08f146202760a490591471023e51b808f147242d404785e11471023e2f280030046030408185c50026172c047809d1465040e09f80c1820603045138a2f0bca051c01b867f0179051e00985cb0aaa051a0a1c43109d2233491791988207050c18681028297382c21888cd069e3e2a0a4c56700c1040e08183cb144e28bc20789f70046079c33491e31416054c04a8149111e01cc4058615044a1e4444392650bd6029a0a4ca27145e103c35785631b4e367c516860d0aaa0de40e2913a8207008c2bc81030026172c0a3d3351465040e184832b145203040a981028287210c19583cb11a204fe515867d144e28bc95980bc827b0cac27c8913097a01540694131944e04be0979181146619ec09886a110361b6c40a83290c2219a42d28a0b014e09a43b2850313ed04c6421813d1f2604c4060413da566234443a41318bca000a097c5cb0b9a28cc8c08a30823f16242c0855711d9047633b8aae8203001c01e40eb860e2f2205ac71319bd026653790811411020610780b480f313e46c64045813204ec02280050b8a177c06881011869011604c8045008f177c0684045800e04ec00286f300f2022c61a8005027623f40658bdd0d62001c5e4868301d630a489480990b8a01146108047264a0a5c3ed825f0c2a031c3628c0b0a0e12741ed404581d6001c0028bc9027623f40658bdd04b61ac43418c2903820e8c85b8c0b008a12f44018489182d01165ee86b10276011404040cb800e181435481cb07462e8203cc0050132171447e81c7037a055461083a300f2031c605849d186a103c0654101800e1bcc5e480a701d22f743918605252e345432e81cb059e01c490440e985b208ac07440eb8bca0262074c25b0d06152c30b82190fba082a04cc13b004a0acc157809901a2001447e895e81972e2478287c68133009415782b3000a30d42c58099059603aa023c25b0d621a0c15982af11f623dc02586dd097e09249a286b507161fec3ab82f30e3a011c0f482c7059208f4065818f0ce203a418a40eb800a009415782b30b1603ac5ee8c2922521a0c08081b3036206f436282a50096185410186dd04a104062c58005004a0acc075820d000e1bcc1578bdd0d6244a403e88fd000604041608c0b0fb2047c24e8f211e5e4c1c79d928b058601e42668efb02aa0c9c15e817c820303ac01280071fae) (ReplayFast.packedGroup 6 0x1abc1398a9482ab00142b38029144228244778a6e822f4cc406886b1004e2ac40028567005241b43e88a211412023c33783e4804f00140478197029a09640c88567156221b4014815514de4cc406880bf051e009c0708a7f006e045a0d5c9911519065e0028ab10ace21b401481950ffa20240aa81c7017e29bc3388a9e832b1f44836880901a10646002808f031f0b74510410981c21874073c03700dd02c6510814d01660b647f5402197de008457040898d5e033a023c005007300e415782b320b2011201cc03902120ad409d80250112011a01cc039011304ec2f38024807304ec01285e50071012e0e380888073042415a8007192a04ec01285c5194200e402580e7031d00e60038109056a04ec0128c950b8a00e40b180b0831f024416f8543000e3ddc14783b30faa0954624871b23d60b42084c13b004a179c09d8025008a17940304077821201dc1694189818a1a540c4829e831b124c80080c513220626436897f0946270a0c3c6af067a346a0b1c2dd02c502c603080b082ff1abc3d54147800e1aa203ccc030562001c637405580f2072402a407980f2001406cc69b01fe001c0eb4079800a015400380d9093601e206cc007000a015424980d90656052c0bf88d7028d05fe0a5832b056224340a3c1f50bca13640fe84b70aa6409206cc007026600144c7407980220ac406c4055802605fc02a80050d5a4acc0a3869b05ba0e9202ac1870926014c0a584f9038e000c2bd857d00f201543834147a5660ac4003814708ce22dc520417f842602dc0bf81870312127c43288d08313264c46841878d36031405b80030bca21320bfcd49093e2a8a0bbc737262a0b3a07ec0fd2316480a05fc0bf15522a840b9c5cd01a105be16c895882d30b6477c41678b8e0fb202cc0590b71036606c8441191903662628133190a0fd45c3832b01b231e419985e511ca01ec0518733189e32241e3816902fd058e2a181f280ab0154069414d829a179c02e41539ea600140f5808e82a300dc457414da16a01765308005011e001c02e40d381a6118a0a5c6e70045052600385b4828f001c934414385c60a72090c4f5024104fe27a819680cf00b4033412f806a30d208dc6af0905037633680dc8217196414441038a963d2207cc5c500f900460089059184102be4f581cc802302bc56b811b0022306c07c80a70d5a307c30b935881f302dc60c8891016e30640038bbf056628bc3c080b71832008c0f38be5015e2b5c3348b4113ca221c3628225080601cc05686b1017102be00384da802302bc998800700221a3c5a084db0e46004c34d866915ae029c05c86ad100a1ad440b875f01f205846068007177e19fc35082b3092628bc081833d01fd040e19982fc81f316c407c40af816e3062008c11b0022010456b407580e602bc03a40fb8862233470582bd032a3e2a07cc007177d033e3379220817b1d4c7a340b9800a2f4c05e8ccf088202e205ec007187e001431c40b994b2001c1578c3e80e3115458b4043a196256c05c851500e213c40e38043080a1b12058c0070de501b61a380071891016e45d8c3480571794015403b8986001401b806d0926130c25684bd006e001405e86af0cea02c404587ed0f86016c07382af040e00ec1898c8d019e31da058c493098612b425e8037000a02f40588493098612b425e8037000a02f40de8287019e0abc63b40cf8d5e3d5428487c507221eb416e903316c102f66108c0b1eaa1f143d69033000e2f22058c4c3006e12f4058406d982e0abc0038c8280b72c947aa8b16807733047aa8cce806f001424984bd098a130c01b8a9f156204bc01d8a6f1f3e1f0c03684ad151a023c337831114c2288416e82e7152a016c085845706b5016e2628037098600ec53784bd153e2ac4249808f0cde12b4546812f14420b741738a951f3e1f0c1888a610e92016c01489970221016e25e806d0b4a010201dc06d006e1314261886d064e00ec55380fb0c22496201dc4c5098612b425e806d00760c9c002808f006e2a7c54684930cd6016c54a86af14420b7418c405b8a02052c55785230082023c53082d704b215142188567144202cc0148163246213b43f5931a807701b426284c3006e02f4557803b14c23a4454a86af028628840678aa70cd6208c16e805a819f131401b84c3019e0c9c05e813e819f131401b84c300da00ec5308e91152a1abc05e8aaf025e12f454f8ab1092629bc7cf87c31442033c4728aa6819f4c9416e8102807700dc26184c5017a2abc55884bd153e124c0a3838d00762a540678102807704bc03684c5098600dc2568a8d0852288416c834500762a9c33780f9011d051e01b84c3098a02f4557812f097a2a7c55884930b262a540a1814714de3e7c3e183110205051e358806d0a0213142618037064e183c51083d705b20de441185710cd62a9a0a1c4c5098612b401b8a8d085204bc03684bd153e2ac424987bb0f923e7c53783270c1e0fca05ec12f00da12f426284c3006e2a7c2568a8d092617a435680bd071a164c54a811d08520c9c0208a2114c20b640a187ef0fca1eec3e4824907e618445534143956208640689181154e2c447a340bd80da131426184ad006e2a3425e8a9f000a02f40a387ef0f763f5454a8e9111aa05740a140bd898a023c33786ad0bd204bc25e84c3006e2a7c558849314de)) (q (ReplayFast.packedGroup 6 0x7d43028025021305dc042c6050bca19cc472860d0aaa1aec48885050a6e1a2c3624025a55215b42d28d14803b036c00284a9004a007418181170562042408e8085115a09bc5aa411d926609bc61e410998fe269c137408582120c0c0f3811710ae24b200ec109135a09bc64182af03860072012c10901b60094664898d0109045e0fa85e50c1a15542d28339122206d2088c03b070d02165ce8b1f0bca00142548f79100a1d0c81b80851b9e22146b28cf104564362042c9ad000a12a40f381f503fa0d1c07080ef1a3600ec1958084804b042406d85e5000a12a418181e703ea04441588007004a30f457585a7039231e440288b7206e31ac1a380e101de165462e411180260f2c306855506720ca40da410985ba0faa06dc0db1abe001c1588c7a81b70014254800702662e7416e81eb01b6197434780d120da0e2c3eb898d0e8a090416740db83d60b7400284a90e4633244c68f7907161f9c06880bd26623592065d059000a305c06580b7181d032e00385e5000a305c59f80cb09522ef433f80390182072400880db17c6042402586c702de2f42084cbe30606079c2f28b3f15aa478c04a8da706e1036e2f280cb000a0ca493681430b4a036c5f9856303dd032e00280130b9a172c0658c0f1822460434782628197001400985cb0c423042060c0250182009a05fc521269a1b12059c6c50c1a279426e86ba81631a1c002820d0f82022a04ec6ff0c2e048a04cc4f521ad025e009807780aa20c202ec1270175011694386c2806300e4013402f82fa05ec00c8076805309dc0224027800a023c013802f005200c4218801d05be0b5c504805d1d22456c01b8618803b007454f8005011e19bc0138aaf00521ab40178031060a025c1c685930a0e412a04bc01d153e00a45378027155e1ab45588005011e19bc017803102a2247a018c01d153e2ac40148a6f004e2abc01786ad000a023c3378a95023a0644405880d123e1e443d983090bf23f5454688b5013100a601784ff000a00c4002808f005e19d4510801d004e2abc356886d154e00a42d7814d04b2069c05f81a904de039c01b8a8d149e0384342825c805300140178029011e288416e8027155e1ab43378a0907ca40dc08880e101cd00c601b8096805f009c557809d000a023c0188a0905be1874356866f0d6a1d4408881e7005d027600282e900632ac4002808f003a009c5578a21008205340598a9f24b600c433786ad071a0b740ae809d0a0602c454a84d110161f9c96180d102d21f240c48530816342bc27580c508550276002808f003a009c5578a21008205340598a9f24b6057416e8031071a1ab43378a6f023a13dc85780c5260d00c600e8027155e1ab4002808f0cde288416e8031013a02cc11e80ca813b009c5578a21000a023c16e801d14fe1ab433780b1013a00a46f886490a96034421d818923b50276002808f0212009c04e8aae8163009c5578a21000a023c16e801d0d5a19bc0f380cb03ce009c5578005011e0276356866f016100c65108027155e00c40f381170166027208bc1e70213009c5578a21000a023c16e801d0d5a19bc065c0410c3a054a04ec027155e001404782dd0d5a19bc8e44031800a023c510801d004e2abc0188041016602741e4926d154d0276013801d006201040a68a21153e0014047866f14de2ac403ec1690f2617e2018c00505d2001430e8a21005e009c5578005011e0b74356866f02a500be20b8028803b001406581c705d200bc48984f9005e001402180cb004e02740e3801d013204742ea80371d4500be00280270196071c02184f9003a026408e8a6f00fa2abc55380290a8a36f474085d5022d00761d88031005e007421985a281f310ec06840cb8a56009c5578005011e03e4510810901962a9a084d26d01f3009c5578181154e0424002808f14120b7c2958a21005203e2084c0050211054e3a58110822f0c24384407d800a023c51082dd00fa009c5578aa703ce14ac08b80f982221d343e980f902a5045e002807d14422a9c0138aaf011e055430e8675022e144430941558a56032e68a814d01f2069a03ec0cb0ce614ac08b857b00f9045e00286bb150213e430e40cb83ce001404780cb206e063c08840cb83ce06040e38a6f14421d044778a08804f001404780cb029a05540f38117004e18741a390370329009e0aa81e7022e2824002808f0196053416b86b1004e2a9c558866f10da06345378197206e044407081fd03ea288404c84b703562a7c0b480730f2608942b285f88357000c2be8348832f001404780cb029a065616b86b1068106360c6875101960534002808f05ae1ac433786b4831b001408b81d5004e2a9c198815503ce023c065814d05ae21b408880e1121244520aac027154e10040138aa70aaa457c08b8027154e001404c815f00a1045e0138aa7022e49b4537411782aa140408b4155804e2a9c3068760801f103c0078dcf0612171448f876b111d045e27b8a951562009c55385a9153e032c0a68005011e0b5c337886d031a0b9c0d540cb804e2a9c306867315620014047866f019629bc0c881170b52092c81d8a9f031a2a543579306822f009c5538005019602640af88e500a1032e0138aa710da49b4065402795620014047866f0ace06440138007149e095c08b805d005206543a08155100e1874147880501a2) (q (ReplayFast.packedGroup 6 0x8c0198015000a00e40018027037e001c9b783a305721aa200ac01d000626340028039004e01ec89481c3045207240df80070b8a4dbc95280a3006a0e8c32d86590d8a005428380df0d72009410f821b0466006c0168139003e03840ab811908b60c2401f806512b2068c67d40659b0204bc6708d3f03f100fe6b680b904fa004200fc039004e001c0ad801f09260dd418d83bb01c603ac113803f04fe004201ec0050072001c01180030c0a1c8c9b7865d0d0e1a4411080bb05a2009c1d1815d0392070c36280c30572022c0d7850713ca44a401b801d13b21abc344403b99ae07ac5ee4035974a049415b8b96806707241ff841e8047001485a815500461e044f280df0d89009636280df0c15008e85a800502aa06fc003912900064dbc354829f07460ffc09482b90d8a196406f860b1fae483c012803b1e7a477a00bc11f0535002e3088f5e8007002c0018101053d002e39180038016019401180350392005c2bd8002802f002c032802303fa07d401a81c90d221a4c0e08137038e196432e8017000a496409e831f022a00cc1678085046900ce01e817d25c200ca032c0350302002a01ac065001600d400b8079022e008a03cc00b006a01de30686591ebd0196005803526ba197416886910bb627943118098806b1a4402a80130d261a3c33c865d0016005c334800500ca1cdc16788570d42205440d86db00ee49b403c82b1011e004405380351062185c0f081a080f3273c3f6407790ae0154009819b06b1019600986930d1e1a4432c800b002e0014011813124da015c0cd80d880b3152c0bf400b80a6070c00540158d821b140a782f50215002e00380590016005c00e86af000a04cc06a8077012e00549988a97043a050c24980af02d6126c03c869100c9025e02c88070182014c00580050266035404b40c180160164056c03d1321025e19f80ac80ef07240294059800a018403b86910182001c09980170016001406a8097152e004c00e86af097201644184077800e04cc00b800b00ed0306003800b002e04cc116807780262bec03b4059815e3e4c2178059002902be42c867f056200440f78bf6812f002c0028097205201540cd8007015b005c002813315f6050a04bc68f0d8218940a3400b802e002c02bd2970e4619743029209059d002e9548017000a1c8c32e86590c0a02ec16782d100ae08c40bd800b002901de4bd800501aa01da032c42f00b1005e00b85230a42051a00bc0af002e12ec36186c50cb605b41d140178d8602bc3628623012e02b432d89df002a010c348800500ca0804104801711aa1b8420f821f004a018200bc005002e2372057c097018213dc05786130f1a1b0a060ce65015a00140998097126220f40098043015e0054100801711ba035c06084ee81af02b404b8e65026620f400983ad024e101487780d6815f00140568e650266025c49880af1cca04cc04b80ad107a004c8778e8d01af01541ac40af89ea02ba060c431086e2154059cafb106102be12686c30c4e196c05f40ad808602bc02080ad1eda1cdc00a84f501e902be05786c5015b148405640afa552188c05d852302ea4a6204cc6050175025e04c809725520bc435c84e3017e02ea04cc097255202ba04bc0070132008c06080970796004c2bc857f01ad025e00380c1029602cc0a4860d0386025a0a4c099004603040a580b3000e19cc81d80970aaa035e19c83a7037e1aa2059c0b309720302059c33d0bca02ca04bc00500aa035c04b40d980aa0d6406bc6b10d5a035c30087728167010c0a5800501b2052400980b3018105260608149016719cc0594149829219cc0a986bb252e137c7b691870469054e33981492076001c6ee809682930304306801300aa1844011857b000e377435c81c3012e0bc427180bf0d51025e002819b012e19a4002863d0cf219f433f8149187616b45a940c182a61a6c0028039043e03020aac03901810266339809882a719cc04c8022829700140a9814d0295054e279867302a23d0c2bf86ba82a300140a6c039006d012e3aa86910972012c0ff4143816e0074357883100264cc410e40a18d02028208fc2950b22163c7c4408f823e004401c808f028605440a681c31689054633986af182202ce3c080b2829b001c53b8c2d0cd2208c3e4883107960ca45c48be8828723944a9411f802223a4009856311fe22dc0a18007178629dc1598831011e254c22c85950656179435c80f7023d050e002814300721104543414382860014602414381a2001c1588c70823b4b7c2d985590b0211d42c140598cea077c02c81bb08bd0426002811d0392042208ec187000a2ffc16e91651a6a20343f2814302a204740a64151a14e4a5c19e80410a4e05ec903802e829b34cc3488cbb022602f410c8d2d01a2031c19e91630c2a346c3088ff119cd050e4bf8990823b34d401c80270223079c5ff8cbb22ca0b7435883351ef21d0c3bd8d3302d21eec3c9897f266203441c58d2d0aaa183419c838d03862c4c9328ce7074226441cc4109807229fa06dc6730dbd032e00280111a8a0cd41728b24809710dc1a9851d090d00961c281590701007600e80251ace001480084cb00722a4a012c005182a001c939401d8196416406d801d009600945ce85e5000a12a458f81091b9e22140889295252e33c483b8d1a8213181408440258606) (ReplayFast.packedGroup 6 0x34d4207866703ea08540f385e50cb22e4400680b10c1a034400291650cb60cbc02c835f06de005c35e810f16260cb40af8d9f00e90166197866703ea08542f2916500b20d749838dc51bba165c6eb40598bca01640aa403d801a02c40118025006a00f485987a30f22108c0048257001a1a1c34780d1000a459402d87c1110634046c48bb11662103c9ba405b863a4c3a02cc07b241e0bec7d784ef247e3e3c8a6815a807b00d4211800904ae0034343868f01a200148b28309016200f444185a51a0100f60068309016200d40048025000a1a1c8b285a50d0e108c12b868f01a219644418d890bca16140f382e516621f0418e9306806b002412b800d0d0e1a3c0688025000a459434886591a2233b401e8309061e353402c85a50bca2e5c01a8645088a161498b81e722f500f634886871aaa1a443438ced0cb600f422483c30c8a2c5c3e08cc105ae089c464891e807b1a443438ced081e196c3d1879f0f221f0c3fb83c51f3e0e34283923f00e1003600486870d1e0344012800522ca1a4c34881f7001a00f46888c771a7a095c002805908921e940448b9680b333b4184830f1a9a16946a98035110500f600686870d2207dc34780d1004a1a4c01e8c69191a320c62c850900b211243cf87c31f3e328202cc309061e32542d28c9f0e0a328201ec01d0cba19e4343800522ca1a3c06880090d2207dc006803d00b2008c2a186af0a5a1edc856815d04ae142407982d1016a0b5c25f4059807a00343438009004a00148b280591a36339c357850917220b741138d3480b3007401e8009001a1a1c012800522ca1abc284805919f6360411382dd175501663438009007a095c006869103ee0094002916500b21a1c34780d1000a00d44418d0105ce362202cc687001200f428486af04ae003434881f70d1e034401286930cf218342f285a524660c2418f82150a9a40f4085859b0b1a3e6a01ec009001a1a1c34881f70d1e03440128679066a356c67a803d0a86152c6b68d730d0e356c19a8009004a16945d283090e3100f635782570a9a0c241878d6d0b4a35d46b986170bd90036343869100121a3c06880250d2600f494a805b00be01740068335191a35b402c82570f3a2e944c481eb004e070c065405d83ee344463b85250f3a4874225802701de070c58b400d8d0e1a3c068803d00b6017c0048025000a4594349865d00ba31a4641850900ca0964624800d1ee61e743d991752159003612c8c4918d20c1c13d800d05590196343868f01a200f402d805f00ba1a4c64a92950d2207dc00291650cf21b5c01a824880bf150c2a58d7e80bb0024343803d252a00148b2869103ee095c33c80351fe9016e32c800a80b335146468d5b00b235ca01ec6590c1e3d7c01e860f0d0e1a440fb80090d1e034400291650d2619e432c805b1aea27cc6508d551b02359c12b85430d5e14243b7811b01e61e94013838d1ee6180c8b486230bed016e01e86871a6900f634380090d1e034432c803d1a361abc02d8d2d01fa058c5c8405b8c1e3d7a01ec6870d2207dc004868f01a200943498679007a31dc69e86af009a353493688a9162d013612b85430b8e12fc29281a50f3a0a04225403d8c1e1a1c34881f700121a3c0688025000a4594328803d00ee357c6b68bab0d5e142416e88a9055a2caa01ec03d003900fe2a182570ede10f425f87a505023dca01ec6af0b8e22a40b1834315910026343868f01a2009400291650d22194432d801118162ffc211812f001230a416582ab17de00f41848b4b0476029c01f86db06860132028c6590cb607c435e89de809b0014045804d039e305a026c6af063100fe30787b90f8e17cc60b86af0e72022c405403d904e42ca004c0050d0e2ffc3488c0b0846004434780d1004a459432c865d007a1834004820d17ba1ac4846830924b1002630686910d0e001460586510cba0b4435d801902ba064c27a808b0012305a01ec0051696029c02d80350a96157c11282cf251500d61068041011500ce0268c9e805b31dc58a8af6804b1a1c34880250a321a4434380c500f61bfc012802d092e001407f869307f6095c34780d1092619740f582dd20da0a3c3e980e102b63e3c1688f790b7500b63438691000a03fc349802507f6095c34780d122ca19e432c85e51222006c0198dcf005a048c04e9295003a07dc2a59167020500ce34386910cb2001407f80250d1e03442f28911003603140e181b70046006409185bb0066152c19a8d45174a028438a8dd8806719643488687000a03fc01285e5122203140e18019036e079c37f803302222e42019c49500e203bc34b402d8cb2196c2c186b900be02fc39340258d221a1c00280ff0d26075a00dc1e302810066391800320b24aa400c8605004a0174068833d0392070c1378023000a197416782d1013208947eb8f8f0bb60ffc290808b014608d439b86c50b26006c30a9165229a01ec0ad8223092617141ba85e5052600b4681812f22d20eea016c069057e3402012c0190386181401187230cba051200cd2a9053e00940e390590006010c011822d004e1814002865b0cba0b440bd8019013e00b430e805100064a54002808b065a01c424c8134805b010c10290ce804b008c0208a8280474cc400a401f8006011c0134015800e00f405680230bce008c2f28003007a001401c802701a2)))) (q (q (ReplayFast.packedGroup 6 0xc4ec40d3800623f2065c0031255031e0018896818b000c4cd40c3800627ca060c0031a2102fe0018d54816f000c63b40b580063302059c003181502c60018ce6815f000c62c40ad80062e0a055c00317dd029e0018cec813f000c681409d80062c2204dc003164902660018b32812f000c564409180062f72047c00317fd02260018b90810b000c5d9408380062e9203fc003118101f60018d7480f7000c6464079800632c203ac00316e501be0018ce080db000c6244069800632ea02fc003194101760018b0480b3000c5cb405780062d2a023c00315c100be0018b16802b000c0178cdf00b6000c0178cdf002a23e400c402f800627bc13280031aa600f4598800d1ae600bc00e890f0f761ac400280a705be19bc411402f805e000c6a98005014e00f40068d730cde34cc1298f730f4a05a45d8402f8006011c0138b8700290036001800c802b000c00280a7002e00540f58bb0802b01040018017000a029c01e8b3105be27bc00a805719be0264017801880af000c01e8d73002e00140538b3105be19bc4f786b100ae00746c4838b049203443d983d1121e031c6a9405780060014053803d16620b7c00b86b10cde27bc6c4838b01a21a3c12686c10a46212201ec003008e00f202ac4310039014e175801c809f139c00e404591aa0072021c561119900ae18e820d014e2d2c0088bdd254e2b845f78021025e202c039840f126e1f9c0f38309043203e200bc0170055010600281c900c1005e00b80130085005e00b8cd7175636040028c29225233ec0118d7f00822cac04a80451a5a03bc015852b02d201f405587a5071a170c0ae8711069900ae027802a808b01045958007002e011466b4017802e0062027c1c91ad9011664a8005185244a40228d6d03920172020c04103862a9a022cd8119f61ac415d818305b60114027838d0b2626142838493044d013e35882db10461e4c9328baa808b1ac467d82db0d6a1c7400e8161031602545d5404380822a9c02c8bab000a30a4696852b010603bc00b8cd7064205a400e87a5067a0d32020c13b0057001403040298056010200bc017100e016a00bc0051852005c01489d70132016c017c12100ad005e6c089d7000e325400b8043045a35fc94b801d252a3534214895f01a20f0402f852d038e1fac180802e805700ac01140318086007200bc01703b100ae00b83428053005c2d74013a4f20014009814d0055004e014801300a500a60098027005200c2015c611002600ac19384ff08b601bc069865f1dd500c60188013809e00ac0228069003a001c19384ff1f261314371810708b6038421086d30c22183c0cd8013033644a43578823101a1ad440287bb0eae1d4402a807700ea01e4141825700d901e604881eb0ad614b45cb40758256074403a80910d0a2e5a03bc01115c22f744878c0a80eb20143e8880d025607440488bb104ae09e202acd7f18522cac66b89691755004e00e86af016e015400980b2809f01d40e4804e80eb183c288404f825a13fc072804f097a00ac00281708057074c015803901cd00ae015810d064e49dc030c0610061011603a8003008901d600b8388808b00140188069064e13fc7c984c508b6196c331804480d305447a2406589ea007202ec2af004d016e004872280a303bc14181e70bca01ec21d806701e1013618789bb00fd012e06d8000807f000c69a4035813634fa012c5c702e5005e00b80248067000c67a402d87fa101c90740258ca20a7a00bc0070cae404a00ac015000a029c00190591662094c00b80031ae619ac0048723063a00941308d52804b000c004872319be012c1908d64802f001400190590061005600a804714f5005600184411a65002634380030012003600280390392009a004c003000a1a1c8b286590012003400a8051002e00cc012802d0d0e1a4432c80350016353201ac6870d1e034412b84230162220a016c00b1afd0096019802d002e003432d801509ea4bcc028813f00121a1c34780d1004a00148b286910cf200d46b98d53084600fc04c831c806b1ab4343868f01a21a4433c804d0476108c5cb4033805a003400a80510d0e1a3c06886591a66002c696823b172100b63438d35001a02c4006801500a21a1c6c48009002e1a1c34780d1000a459434882571106108c6aa4017801a005426780090d0e009400291650d2631a401986870d1e03442a586ad0d221a4c63b84230cf200b43e090cd1891005600680090d0e0094349801518d2323462c8ca101621a1c3498017192a1a4432c8035061217942d28585193e079c35682c5005a00f60e18026806b037428640178d221a1c3498c770d1e03441558ca0802b1a1c34780d1004a1a4400a83351a8a33d46ba801702ce35b200bc687002a1a446a283350846002412b800d0d1e0344012800522ca194405880171ae6183481d88bd0195005e12b8882802b00d400486870d1e0344012800522ca19e400b80150032108c01e86b305ae0c5c01f8cd6807b108c12b803d00b636046708543061e1ac40cf405b855e009c21182ab19ae1ac4454805983862caa01eccfb07de32c200ac6870d1e03440128d2d19ce46a469a803d002a34ca01ec61700d1005e00686870d1e0344002865d007a34d400b8d330a96185c05880ed044a0b3c08940178b4a0c2434786930d0e1a44012803d19ce) (q (ReplayFast.packedGroup 6 0x19bc16b88231ef2201440687930fa61d0c81b8757007a00bc03880590bf20e3400780171e3a1664052822501a23afc00a400f90461f243c9806d00e6013a000c03d000210a40088509004219bc002801901b61ac4228809908de0272000c05501fe008433780050032036c00f813b002214ac3588805206e000403f8037068e001c0f384c50886116c1c38081061202b2000c0190d62001406d80210cde00044029037003e04ec007801d006e0d1a00ec66f00321ac44068757002214ac00281e701ea08f400b876702ba011428381ad01d9003e002801901b6008433786b100220004402903706221fec00f813b012a02642078037068e079c0f580170c5e003c084801480030084002801901b6007c09d80110002007404e40019ef21e4402a80ff033a04ec15d80010132007601b86b10cde473435a400180aa03fc09d80370bf200041c680f702f20072010c0110a560014083802900320aec03b8005008e0044055812f003e006435880ff00aa0084249845b06120cac894882900ad008602a80ff000a00442958107015604bc00c80db0d624c1c010819d1b3a36840ab84608023004406c807c802300340028039004e006415d8007004a038c0118015002200cc041807b045604240e1809b012a018412287410e7a40dc3ab87e5068e1d9c2f8800302ba010a030c095002a08ac15d80e303ce09fc11b80a304863a2c000873d052e0a643f28e851cc217c42f7821b02ca03342a085850086131a020c015071e006411582bb000a038c10c82f91fe2034432486150d1e0bbc35f4025802e008c00a8019000e010406880d9004a01ec0748082808300140308023002a005c00c868f008200440198083045602f40e187f101361d1403540518b32005a025c009000a1554306815f0095006600c805080db01cc064926480a3001401c802700a2072405c4051800a00e4013805100ea038c03c806f015201b430a808d03860172046c0910cde208c3c9926503320dc41c78225020600ea036c0a9000a024433780e300f201bc40586db02090146002805100720462028c0a9000a038c018806f00ea02e403c8091019e1e4c02e9265071a19bc41483090f9203ec81b8007007201b4013808d002e01cc0288069009f03fc02a810f009d02a6356802300290236184830f00d2131407e403781c200dc088404d83d60c3c14191bf0e9e1e9402640538d5e1ab407c80530029022e20b801680cf005c2d286670612079c0f64063816203bc04e400b8a82002a01ac62101a100b60f580a88053036408984ad000e10bc014808d075e004c2ef83d3005a107a014c113095a12bc002802906560c3422c85e5070e1ae407f806300ce079c96f803501a604740aa4035895e022c08980e1000e19bc906828302aa095c06585b2805312b4217800501ca116c07f86af0d2212bc0149129002e034408980e10026001c4058805022e1b6c81b8035004a039c05780d703c2185413386be806b00a400b8035025e474402f402981c600a404540e582260c2425780e10026001c056c017000a034405680f5006a00943cd87cf0ff603940f586710105039600281070c6502b606880170a8615cc3ea8793015a02ac083812f0022015c0729375024200a402340ad81a2005c2a185730f9e1fec3eb87510246020c04280ad01e619c2091c2dd050600640364113895e12b421785951c361c946ea8017061203fc35780050116044c068854306fa1e2c01a4113895a375407f8e1b061212bc2ca8017085e1c9400983570bbe048c1e9840d0225048e25780050b2a0182090c0170cd6024407186b1023e2564055411f80ae0aec06c80a880e7202c007879103ce49942ba807280ef01dc28487b50f8614ca08dc05d01de01a2083c107002100a60e38028820f041c09741198386009a08bc07d010600440f580e681ab109406a80f101110456212903f24e103660e48114815f02b404f80f501560b74003828f04ae02ba064c38f0029024e00281c70192024c0e480d8822b024c00f40c98392032400f41138cd600144be80150a8a1abc045837d101603d43c8928e8223015407f845c821f03fc02a85071f3e124c1df845b12f20076276801c821b148c00e410b8a42007207fc4f3003903ee337931681cf19ac1c540a98216039c097809105b21ac4008810f104604343d287c9003a0bb407d80b301fe023c8598309015240ac2f982cb081a197c36a888e821f004c8b2410d81a2039c08685c50c9a0b2a086c0e7021a224400b410d8026024416c86b1100a1f4441187c9101a1ecc073860f0b820c2408680d3132104360478425002202cc07f873900ed042e0c280e681f709cc07d80d106120cc43c5801681cf04bc00a80e70213185430b863101a1039e073801501220b642ae80170026459415f918101a1041e20780aa8207221c00a410180da0a0a07ecf43003901b612c825700d903e628f801c81eb02ac0f580ac80870ed41c6838f003a226c021400380064d0a015c0030055005e001801680ef000c03b403b800600ea079c0030de103c600181088043000c01040ed80060c6a013c003004d01c6001807081d7000c14840d180060342073c003254d0396001823e81c7000c10640878006021a045c0030115037e001916881bb000c2dd40db80061c0206cc0030c39035e001910481ab) (ReplayFast.packedGroup 4 0x840029165007a036c40287a1001e119415d80ab011e443c023842308d24c24075801700e600aa00dc00500024594008852b00321ac4010803d01b61fb43e1800f0036103c01385070a65009e000802580121b0a00dc4650162006c03183ce8047030c004829e8043003c000803f0846004429584650dfe001409780190d6200f44548098801f001400c82bb01c6003c0108057000a034c09780ab0002023c00c86b122ca202c3f38023000a00048b280190d62208c3dd821901a209342838a3501f1008600c8021004a3de43f38027002a00a410c822b01a21cac07c824c805300840c1801900020224043832101f2429a013c019057600140718021004e01fc4c8402780321ac4000800522ca201481b825901e203bc1a381eb00cd009601081830032096415d800501c6000404f80df010a00fc04a8025002a012c0268016804b0084000803f0186006412c800522ca0024003805f004a0e4c06840258d621a0c2a586c30a0e03e40b0811480430094010803d0139009601e8098804300f404b80c70042008e4c8801480430064002800122ca3de43f380090bd2010400ec0f90d85003e00c82bb000a038c00091650d62030405980a7018a0164411871b1bb200bc13780b7055e0462000c01100321ac415d80050052000405980a7017e))) (q (ReplayFast.packedGroup 3 0x19bc35886b50ea20a0c0f3800100120aec13b8031010600b404540098012000433782d70d62008c41187a510161d0c3e9800b003a009400c86c1002e006c0108011044a03441368014804b00f413b808901d63dcc02c402185ae1ac4337880b0fa6203401185990a860224050805880330004005806526ca0094085810d0175002e012850700120004358866f007a0b5c011880d0eae1ecc40587d301aa135c26a8451071a025c00c82c30d82185400d801711220054005855e803718542ae8599006a005200cc2590cde43e47498225002a3afc024805101a100460f5877a801f014c000c01b00321ac4008852b0002) (q (ReplayFast.packedGroup 2 0xe00180050002047c02d80908007016c001807500b60034001803d00ba01a400480070c8e003c05a80dd05c9001e001803d00ba046c16e866f07ca40dc0038100801309dc001803b03ce105c00040038012002c01e80930005002e00f800b039219bc16b803d0d62208c38d800920aa026a005c25905ae) (ReplayFast.packedGroup 0 0x416400180130001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36927 : (runProg 6 (evenMask 217) (s36927,get4 s36927 0) p36927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h84 h94 h95 h96 h100 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have good : Claims4 f s36927 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u86 86),Z4744,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u71 Z2016 71),Z5383,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2764,Z6759,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4086,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1305,Z4868,Z1305,Z1305⟩,⟨Z2226,(R Z5485 u120 120),Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z6953,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z479,Z4316,Z479,Z479⟩,⟨(R u65 Z1695 65),Z4975,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z5748,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R Z7206 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z651,Z4590,Z651,Z651⟩,⟨(R u100 Z1865 100),(R (R Z5265 u86 86) u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2607,(R Z5860 u120 120),Z2607,Z2607⟩,⟨Z3651,(R Z7603 u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4782 u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2083,Z5401,Z2083,Z2083⟩,⟨(R u127 Z2862 127),Z6824,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4210 u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1387,Z4889,Z1387,Z1387⟩,⟨Z2254,(R Z5506 u120 120),Z2254,Z2254⟩,⟨(R Z3092 u64 64),Z7022,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z509,Z4354,Z509,Z509⟩,⟨Z1743,Z5036,Z1743,Z1743⟩,⟨(R u127 Z2441 127),Z5770,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3489,Z7236,Z3489,Z3489⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1905,(R Z5294 u86 86),Z1905,Z1905⟩,⟨Z2635,Z6085,Z2635,Z2635⟩,⟨Z3710,Z7661,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4804,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2136,Z5425,Z2136,Z2136⟩,⟨(R u57 Z2941 57),Z6884,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4248 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1459,(R Z4931 u86 86),Z1459,Z1459⟩,⟨Z2281,Z5557,Z2281,Z2281⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7062,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z555,Z4408,Z555,Z555⟩,⟨Z1782,(R Z5201 u86 86),Z1782,Z1782⟩,⟨Z2507,Z5798,Z2507,Z2507⟩,⟨Z3530,Z7292,Z3530,Z3530⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4666,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5321,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2664,Z6401,Z2664,Z2664⟩,⟨Z3758,(R Z7782 u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4031,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1254 57),Z4824,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,Z5467,Z2187,Z2187⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4290,Z440,Z440⟩,⟨(R u62 Z1520 62),Z4950,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2330,(R Z5584 u120 120),Z2330,Z2330⟩,⟨Z3352,Z7154,Z3352,Z3352⟩⟩,⟨⟨Z609,Z4556,Z609,Z609⟩,⟨(R u100 Z1847 100),(R Z5220 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2550 121),Z5830,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,Z7386,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z849 65),(R Z4700 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,Z5364,Z1976,Z1976⟩,⟨(R u100 Z2706 100),Z6718,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),Z4749,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5387 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2770 u125 125),Z6773,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z4872,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2237,Z5490,Z2237,Z2237⟩,⟨(R u121 Z3046 121),Z6965,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z483,Z4332,Z483,Z483⟩,⟨Z1712,Z5010,Z1712,Z1712⟩,⟨Z2402,Z5755,Z2402,Z2402⟩,⟨Z3430,Z7219,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4598,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u100 Z1869 100),(R Z5270 u86 86),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2612,(R Z5869 u120 120),Z2612,Z2612⟩,⟨Z3670,Z7613,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z4789,Z1030,Z1030⟩,⟨(R u57 Z2095 57),Z5406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,Z6857,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z306 7),(R Z4218 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1391 u92 92),(R Z4895 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2267 u36 36),Z5535,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3121 u92 92),Z7027,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z523,Z4362,Z523,Z523⟩,⟨(R u100 Z1750 100),(R Z5044 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2449,Z5775,Z2449,Z2449⟩,⟨Z3500,(R Z7260 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4640 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1914,(R (R Z5300 u86 86) u120 120),Z1914,Z1914⟩,⟨Z2646,Z6119,Z2646,Z2646⟩,⟨Z3716,Z7673,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z4808,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z5429,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4270,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,(R Z4935 u86 86),Z1470,Z1470⟩,⟨(R u100 Z2286 100),Z5564,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z566 28),Z4516,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1790 u36 36),(R (R Z5205 u86 86) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2516 57),Z5803,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,Z7330,Z3564,Z3564⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4676,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1953,Z5325,Z1953,Z1953⟩,⟨Z2668,Z6470,Z2668,Z2668⟩,⟨Z3762,(R Z7792 u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4040 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),Z4854,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z5471,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6911,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z453,Z4296,Z453,Z453⟩,⟨(R (R Z1578 u32 32) u63 63),Z4957,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2344 u125 125),Z5718,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,Z7174,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4566,Z625,Z625⟩,⟨(R u100 Z1851 100),(R Z5228 u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2563,Z5838,Z2563,Z2563⟩,⟨Z3611,Z7495,Z3611,Z3611⟩⟩,⟨⟨Z871,(R Z4711 u120 120),Z871,Z871⟩,⟨(R u7 Z1986 7),Z5368,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2719,Z6727,Z2719,Z2719⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R Z4773 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2046,Z5392,Z2046,Z2046⟩,⟨(R u126 Z2815 126),Z6799,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z261,Z4108,Z261,Z261⟩,⟨(R u28 Z1342 28),Z4877,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2241,Z5495,Z2241,Z2241⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6977,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z487,Z4340,Z487,Z487⟩,⟨Z1730,(R Z5018 u120 120),Z1730,Z1730⟩,⟨(R Z2427 u63 63),Z5759,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3445,Z7223,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z679 80),Z4604,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1888,(R Z5275 u86 86),Z1888,Z1888⟩,⟨Z2620,Z5963,Z2620,Z2620⟩,⟨Z3675,Z7620,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z4793,Z1067,Z1067⟩,⟨(R u121 Z2115 121),(R Z5412 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2903 u24 24) u64 64),Z6869,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4228 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1398 28),(R Z4901 u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2272,Z5540,Z2272,Z2272⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7041,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z540,Z4384,Z540,Z540⟩,⟨Z1755,Z5052,Z1755,Z1755⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5781,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3506,Z7266,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4652,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1922,(R Z5308 u86 86),Z1922,Z1922⟩,⟨Z2656,Z6207,Z2656,Z2656⟩,⟨Z3732,Z7678,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z4815,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z5458,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2949 121),Z6895,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4275,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z4942,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2310,Z5572,Z2310,Z2310⟩,⟨Z3323,Z7114,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z577 80),Z4532,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u100 Z1794 100),(R Z5212 u86 86),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2525 57),Z5809,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3570,(R Z7364 u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z823 1),(R Z4683 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,Z5332,Z1962,Z1962⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6577 u95 95),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3778,Z7834,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4058,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u121 Z1279 121),Z4859,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5476,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6919,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,(R Z4302 u120 120),Z461,Z461⟩,⟨(R u1 Z1666 1),Z4961,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),Z5730,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7181,Z3384,Z3384⟩⟩,⟨⟨Z632,Z4572,Z632,Z632⟩,⟨(R u100 Z1856 100),(R (R Z5232 u86 86) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2582 u54 54),Z5845,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3632,Z7541,Z3632,Z3632⟩⟩,⟨⟨(R Z888 u20 20),(R Z4722 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1993 7),Z5373,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2743 u54 54),Z6742,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4778 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u100 Z2057 100),Z5397,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2829,Z6811,Z2829,Z2829⟩⟩,⟨⟨Z269,(R Z4192 u86 86),Z269,Z269⟩,⟨(R u28 Z1347 28),Z4884,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,(R Z5500 u120 120),Z2246,Z2246⟩,⟨(R u121 Z3060 121),(R Z7005 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z491,Z4348,Z491,Z491⟩,⟨(R Z1736 u36 36),Z5029,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2435 127),(R Z5765 u120 120),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3454,Z7231,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z691 80),Z4614,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1898,(R Z5285 u86 86),Z1898,Z1898⟩,⟨Z2625,Z6035,Z2625,Z2625⟩,⟨Z3691,Z7628,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),Z4797,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u121 Z2123 121),Z5421,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2936 57),Z6878,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4236 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z4926 u86 86),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2277 100),(R Z5548 u120 120),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3207 126),Z7049,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z545,Z4400,Z545,Z545⟩,⟨Z1763,(R Z5197 u86 86),Z1763,Z1763⟩,⟨(R u80 Z2487 80),Z5791,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3522,Z7278,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),Z4658,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1928,Z5317,Z1928,Z1928⟩,⟨Z2660,Z6270,Z2660,Z2660⟩,⟨Z3738,Z7682,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),Z4819,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z5462,Z2180,Z2180⟩,⟨(R u121 Z2955 121),Z6899,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4282,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),Z4946,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2319 u46 46),(R Z5578 u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3328,Z7145,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z590 80),(R Z4544 u120 120),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1805,(R Z5216 u86 86),Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z5819,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7379,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1972,Z5336,Z1972,Z1972⟩,⟨(R u84 Z2696 84),Z6653,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3784⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4068,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u28 Z1291 28),Z4863,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,Z5481,Z2213,Z2213⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩,⟨⟨Z472,Z4306,Z472,Z472⟩,⟨Z1680,Z4969,Z1680,Z1680⟩,⟨(R u126 Z2386 126),(R Z5740 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7185,Z3390,Z3390⟩⟩,⟨⟨Z646,Z4581,Z646,Z646⟩,⟨(R u100 Z1861 100),(R Z5261 u86 86),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2596,(R Z5854 u120 120),Z2596,Z2596⟩,⟨Z3644,Z7573,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z904 84),Z4736,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2007 71),Z5377,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2755,Z6751,Z2755,Z2755⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z4745,Z917,Z917⟩,⟨(R u71 Z2018 71),Z5384,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2766 u125 125),Z6760,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4088,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1313,Z4869,Z1313,Z1313⟩,⟨Z2228,Z5486,Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z6957,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z480,Z4326,Z480,Z480⟩,⟨(R u65 Z1698 65),(R Z4976 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),(R Z5750 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7208,Z3425,Z3425⟩⟩,⟨⟨Z652,Z4592,Z652,Z652⟩,⟨(R u100 Z1866 100),(R Z5266 u86 86),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2608,(R Z5863 u120 120),Z2608,Z2608⟩,⟨Z3663,Z7606,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4784,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u57 Z2086 57),Z5403,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2865 127),Z6827,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4212 u86 86),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4890,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2255,Z5532,Z2255,Z2255⟩,⟨(R Z3118 u128 128),Z7023,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z514,Z4356,Z514,Z514⟩,⟨Z1744,Z5037,Z1744,Z1744⟩,⟨(R u127 Z2443 127),(R Z5771 u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3491,(R Z7257 u95 95),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),Z4631,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1908,(R (R Z5295 u86 86) u120 120),Z1908,Z1908⟩,⟨Z2637,Z6087,Z2637,Z2637⟩,⟨Z3712,Z7662,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4805,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2138,Z5426,Z2138,Z2138⟩,⟨(R u57 Z2942 57),Z6885,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4254,Z387,Z387⟩,⟨Z1461,(R Z4932 u86 86),Z1461,Z1461⟩,⟨(R u100 Z2282 100),Z5560,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7064,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4412 u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1787 u36 36),(R Z5202 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2509 57),(R Z5799 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7314,Z3531,Z3531⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4668,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5322,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2665,(R Z6415 u95 95),Z2665,Z2665⟩,⟨Z3759,(R Z7783 u95 95),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),Z4850,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z5468,Z2188,Z2188⟩,⟨(R u121 Z2963 121),(R Z6908 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z443,Z4292,Z443,Z443⟩,⟨Z1564,Z4952,Z1564,Z1564⟩,⟨Z2334,Z5708,Z2334,Z2334⟩,⟨Z3353,Z7156,Z3353,Z3353⟩⟩,⟨⟨Z611,Z4560,Z611,Z611⟩,⟨(R u100 Z1848 100),(R Z5224 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2551 121),(R Z5832 u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3608,Z7393,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z5365,Z1977,Z1977⟩,⟨(R u84 Z2707 84),Z6723,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R Z4768 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),Z5388,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2771 u125 125),Z6775,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4100,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1339 u94 94),(R Z4873 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2238,(R Z5491 u120 120),Z2238,Z2238⟩,⟨(R u121 Z3047 121),(R Z6973 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z484,Z4334,Z484,Z484⟩,⟨Z1717,Z5012,Z1717,Z1717⟩,⟨Z2423,Z5756,Z2423,Z2423⟩,⟨Z3439,Z7220,Z3439,Z3439⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4600,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u100 Z1870 100),(R Z5271 u86 86),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2613,Z5899,Z2613,Z2613⟩,⟨Z3671,Z7616,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z4790,Z1032,Z1032⟩,⟨(R u57 Z2100 57),Z5408,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6858,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4220 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1392 u92 92) u95 95),Z4896,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2269,Z5536,Z2269,Z2269⟩,⟨(R (R Z3123 u92 92) u128 128),Z7031,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z525,Z4364,Z525,Z525⟩,⟨(R u100 Z1752 100),Z5045,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2454,(R Z5776 u120 120),Z2454,Z2454⟩,⟨Z3501,(R Z7261 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),Z4642,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1919,(R Z5301 u86 86),Z1919,Z1919⟩,⟨Z2651,Z6155,Z2651,Z2651⟩,⟨Z3718,Z7674,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3996,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z4809,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z5454,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2946 57),(R Z6892 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4272,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1472,Z4937,Z1472,Z1472⟩,⟨(R u100 Z2288 100),Z5566,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3318,Z7106,Z3318,Z3318⟩⟩,⟨⟨(R Z568 u16 16),Z4520,(R Z568 u16 16),(R Z568 u16 16)⟩,⟨Z1791,(R Z5206 u86 86),Z1791,Z1791⟩,⟨(R u57 Z2518 57),(R Z5804 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7336,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R Z806 u72 72) 80),Z4680,(R u80 (R Z806 u72 72) 80),(R u80 (R Z806 u72 72) 80)⟩,⟨Z1955,Z5329,Z1955,Z1955⟩,⟨Z2671,Z6471,Z2671,Z2671⟩,⟨Z3763,Z7805,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),Z4855,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z5473,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6912,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z456,Z4298,Z456,Z456⟩,⟨(R Z1579 u63 63),Z4958,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2345 u125 125),Z5720,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7175,Z3373,Z3373⟩⟩,⟨⟨Z628,Z4568,Z628,Z628⟩,⟨(R u100 Z1852 100),(R Z5229 u86 86),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2564,(R Z5840 u120 120),Z2564,Z2564⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩,⟨⟨Z882,(R Z4712 u120 120),Z882,Z882⟩,⟨(R u7 Z1987 7),Z5369,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,Z6729,Z2735,Z2735⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z4774 u86 86),Z958,Z958⟩,⟨(R Z2052 u36 36),Z5393,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2821 u86 86) u120 120),Z6806,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨Z264,(R Z4112 u120 120),Z264,Z264⟩,⟨(R u28 Z1343 28),(R Z4880 u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2242,(R Z5496 u120 120),Z2242,Z2242⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6978,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z488,Z4342,Z488,Z488⟩,⟨Z1732,Z5019,Z1732,Z1732⟩,⟨Z2428,Z5761,Z2428,Z2428⟩,⟨Z3446,Z7224,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z682 80),Z4608,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1893,(R Z5278 u86 86),Z1893,Z1893⟩,⟨Z2621,Z6029,Z2621,Z2621⟩,⟨Z3677,Z7621,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3911,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4794,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u121 Z2117 121),Z5413,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6870,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4232 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1404 28),(R Z4921 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2273 100),Z5542,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 Z3183 62),(R Z7044 u95 95),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z541,Z4392,Z541,Z541⟩,⟨Z1756,(R Z5054 u120 120),Z1756,Z1756⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5784,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3517,Z7267,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4654,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1923,(R (R Z5310 u86 86) u120 120),Z1923,Z1923⟩,⟨Z2657,Z6227,Z2657,Z2657⟩,⟨Z3733,Z7679,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z4816,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z5459,Z2171,Z2171⟩,⟨(R u121 Z2951 121),Z6896,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4276,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z4943,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2313,Z5573,Z2313,Z2313⟩,⟨Z3325,(R Z7139 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z579 80),Z4535,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u100 Z1796 100),(R Z5213 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2535 121),Z5812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3585,(R Z7366 u95 95),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z825 1),(R Z4684 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1965,Z5333,Z1965,Z1965⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6578 u95 95),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3780,Z7848,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4060,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u121 Z1280 121),Z4860,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5477,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6920,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,(R Z4303 u120 120),Z462,Z462⟩,⟨(R u1 Z1668 1),Z4962,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2380 126),Z5733,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,Z7182,Z3385,Z3385⟩⟩,⟨⟨Z635,Z4576,Z635,Z635⟩,⟨(R u100 Z1857 100),(R Z5233 u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2585 u54 54),Z5848,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3633,Z7552,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z892 84),(R Z4724 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1995 7),Z5374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2744 u54 54),Z6743,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4779 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u100 Z2061 100),Z5398,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2846 u63 63),Z6812,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z270,(R Z4194 u86 86),Z270,Z270⟩,⟨(R u28 Z1349 28),Z4885,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2248,Z5501,Z2248,Z2248⟩,⟨Z3071,Z7010,Z3071,Z3071⟩⟩,⟨⟨Z492,Z4350,Z492,Z492⟩,⟨(R u100 Z1739 100),Z5031,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u127 Z2437 127),Z5766,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3456,Z7232,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z693 80),Z4616,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1899,(R (R Z5289 u86 86) u120 120),Z1899,Z1899⟩,⟨Z2629,Z6047,Z2629,Z2629⟩,⟨Z3696,Z7630,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1081,Z4799,Z1081,Z1081⟩,⟨(R u121 Z2125 121),Z5422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2938 57),Z6879,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z4240 u86 86),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1447,(R Z4927 u86 86),Z1447,Z1447⟩,⟨Z2278,Z5549,Z2278,Z2278⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7051,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z546,Z4403,Z546,Z546⟩,⟨Z1765,(R Z5198 u86 86),Z1765,Z1765⟩,⟨(R u80 Z2489 80),(R Z5793 u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3524,Z7288,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z785 80),Z4660,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1931,Z5318,Z1931,Z1931⟩,⟨Z2661,Z6271,Z2661,Z2661⟩,⟨Z3739,Z7683,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,⟨(R u57 Z1248 57),Z4820,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z5464,Z2183,Z2183⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4284,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1510 62),Z4947,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u46 46),Z5579,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,Z7146,Z3335,Z3335⟩⟩,⟨⟨(R Z596 u92 92),Z4546,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1817,(R Z5217 u86 86),Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z5821,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z7383,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1973,(R Z5337 u120 120),Z1973,Z1973⟩,⟨(R u100 Z2700 100),Z6675,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3786⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4080,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1294,Z4864,Z1294,Z1294⟩,⟨Z2222,Z5482,Z2222,Z2222⟩,⟨(R u57 Z3020 57),Z6927,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,Z4307,Z473,Z473⟩,⟨(R u65 Z1689 65),Z4972,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z5741,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z7186,Z3413,Z3413⟩⟩,⟨⟨Z647,Z4582,Z647,Z647⟩,⟨(R u100 Z1862 100),(R Z5262 u86 86),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2599,Z5855,Z2599,Z2599⟩,⟨Z3645,(R Z7598 u95 95),Z3645,Z3645⟩⟩,⟨⟨(R u84 Z905 84),Z4737,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2010 71),Z5378,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2757,(R Z6755 u95 95),Z2757,Z2757⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z4746,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),Z5385,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2767 u125 125),Z6762,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1322,Z4870,Z1322,Z1322⟩,⟨Z2233,Z5488,Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z6959,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z481,Z4328,Z481,Z481⟩,⟨(R u65 Z1704 65),Z4977,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2396,Z5753,Z2396,Z2396⟩,⟨Z3427,Z7209,Z3427,Z3427⟩⟩,⟨⟨Z657,Z4594,Z657,Z657⟩,⟨(R u100 Z1867 100),(R Z5268 u86 86),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2610,Z5864,Z2610,Z2610⟩,⟨Z3665,Z7607,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z4785,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5404,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2868 127),(R Z6850 u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4214 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4891 u120 120),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2258,Z5533,Z2258,Z2258⟩,⟨(R (R Z3119 u92 92) u128 128),Z7024,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z515,(R Z4358 u120 120),Z515,Z515⟩,⟨Z1746,Z5040,Z1746,Z1746⟩,⟨(R u127 Z2444 127),Z5772,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3495,(R Z7258 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),Z4632,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1909,(R Z5296 u86 86),Z1909,Z1909⟩,⟨Z2642,Z6091,Z2642,Z2642⟩,⟨Z3713,Z7667,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u54 54),Z4806,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2145,Z5427,Z2145,Z2145⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4256,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R Z4933 u86 86),Z1464,Z1464⟩,⟨(R u100 Z2283 100),Z5562,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7083,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u28 Z560 28),Z4414,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1788 u36 36),(R Z5203 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2512 57),Z5800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z7326,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z797 80),Z4674,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5323,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2666,Z6435,Z2666,Z2666⟩,⟨Z3760,(R Z7784 u95 95),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1268 121),Z4851,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z5469,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u125 125),Z6909,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z447,Z4294,Z447,Z447⟩,⟨Z1565,Z4955,Z1565,Z1565⟩,⟨Z2336,Z5710,Z2336,Z2336⟩,⟨Z3355,Z7158,Z3355,Z3355⟩⟩,⟨⟨Z620,Z4562,Z620,Z620⟩,⟨(R u100 Z1849 100),(R Z5225 u86 86),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2556,Z5833,Z2556,Z2556⟩,⟨Z3609,Z7394,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z856 65),Z4703,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z5366,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6725,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z4769 u86 86),Z943,Z943⟩,⟨Z2030,Z5390,Z2030,Z2030⟩,⟨(R u126 Z2803 126),Z6777,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z4874,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2239,Z5492,Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z6974,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z485,Z4336,Z485,Z485⟩,⟨Z1720,Z5014,Z1720,Z1720⟩,⟨(R Z2425 u63 63),Z5757,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3441,Z7221,Z3441,Z3441⟩⟩,⟨⟨(R Z677 u46 46),Z4602,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1871,(R Z5273 u86 86),Z1871,Z1871⟩,⟨Z2616,Z5907,Z2616,Z2616⟩,⟨Z3672,Z7618,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z4791,Z1046,Z1046⟩,⟨(R u57 Z2102 57),(R Z5409 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6865,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1393 u95 95),(R Z4898 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u100 Z2270 100),Z5538,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7032,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z529,Z4380,Z529,Z529⟩,⟨(R u100 Z1753 100),(R Z5048 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2459,Z5777,Z2459,Z2459⟩,⟨Z3503,(R Z7262 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),Z4644,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1920,(R (R Z5304 u86 86) u120 120),Z1920,Z1920⟩,⟨Z2652,Z6163,Z2652,Z2652⟩,⟨Z3719,Z7675,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z4810 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z5455,Z2160,Z2160⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4273,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z4938,Z1490,Z1490⟩,⟨Z2291,(R Z5569 u120 120),Z2291,Z2291⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z573 80),Z4524,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u100 Z1792 100),(R Z5208 u86 86),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2521 57),Z5805,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7337,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z4681 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z5330,Z1957,Z1957⟩,⟨Z2677,Z6473,Z2677,Z2677⟩,⟨Z3775,Z7825,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,⟨(R u121 Z1276 121),(R Z4856 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z5474,Z2200,Z2200⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6913,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z458,Z4300,Z458,Z458⟩,⟨Z1659,Z4959,Z1659,Z1659⟩,⟨(R Z2346 u125 125),Z5723,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7176,Z3378,Z3378⟩⟩,⟨⟨Z629,Z4570,Z629,Z629⟩,⟨(R u100 Z1853 100),(R Z5230 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2576,Z5841,Z2576,Z2576⟩,⟨Z3620,Z7507,Z3620,Z3620⟩⟩,⟨⟨(R Z885 u20 20),Z4714,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5370 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2740 u54 54),Z6731,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R Z4775 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2053 u36 36),(R Z5394 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,(R Z6809 u95 95),Z2825,Z2825⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨(R u28 Z1344 28),Z4881,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2243,Z5497,Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z6980,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z489,Z4344,Z489,Z489⟩,⟨(R Z1734 u36 36),Z5022,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u127 Z2430 127),Z5762,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3451,Z7225,Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z4610 u120 120),Z683,Z683⟩,⟨Z1894,(R (R Z5282 u86 86) u120 120),Z1894,Z1894⟩,⟨Z2622,Z6030,Z2622,Z2622⟩,⟨Z3679,Z7625,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3914,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1072 u86 86) u87 87),Z4795,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u121 Z2119 121),(R Z5415 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2933 57),Z6871,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4234 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1410 28),(R Z4922 u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2274,Z5545,Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7046,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z543,Z4394,Z543,Z543⟩,⟨Z1757,(R Z5193 u86 86),Z1757,Z1757⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5786 u120 120),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3519,Z7270,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),Z4655,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,Z5313,Z1924,Z1924⟩,⟨Z2658,Z6245,Z2658,Z2658⟩,⟨Z3735,Z7680,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z4817,Z1235,Z1235⟩,⟨Z2175,Z5460,Z2175,Z2175⟩,⟨(R u121 Z2952 121),Z6897,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4278,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4944,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),(R Z5574 u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,(R Z7141 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z583 80),Z4536,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u100 Z1797 100),(R Z5214 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2538 121),(R Z5814 u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3586,Z7371,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z827 1),Z4686,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1966,Z5334,Z1966,Z1966⟩,⟨Z2694,(R Z6579 u95 95),Z2694,Z2694⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4062,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1282,Z4861,Z1282,Z1282⟩,⟨Z2211,(R Z5478 u120 120),Z2211,Z2211⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6923 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z469,(R Z4304 u120 120),Z469,Z469⟩,⟨(R u1 Z1669 1),(R Z4963 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2382 126),Z5736,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z7183,Z3386,Z3386⟩⟩,⟨⟨Z641,(R Z4578 u120 120),Z641,Z641⟩,⟨(R u100 Z1858 100),(R Z5259 u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2586 u54 54),(R Z5850 u120 120),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3635,Z7562,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z894 84),(R Z4734 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1996 7),Z5375,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2748,Z6744,Z2748,Z2748⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4780 u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u100 Z2067 100),Z5399,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2850 u63 63),Z6813,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4196 u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1352,(R Z4886 u120 120),Z1352,Z1352⟩,⟨Z2249,(R Z5503 u120 120),Z2249,Z2249⟩,⟨(R u28 Z3081 28),Z7011,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z493,Z4351,Z493,Z493⟩,⟨(R u100 Z1740 100),Z5032,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2438,Z5768,Z2438,Z2438⟩,⟨Z3458,Z7233,Z3458,Z3458⟩⟩,⟨⟨Z696,Z4622,Z696,Z696⟩,⟨Z1900,(R Z5290 u86 86),Z1900,Z1900⟩,⟨Z2632,Z6081,Z2632,Z2632⟩,⟨Z3707,(R Z7654 u95 95),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3982 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z4802,Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5423,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z6881,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4244 u86 86) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1450,(R Z4929 u86 86),Z1450,Z1450⟩,⟨(R u100 Z2279 100),Z5553,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u127 Z3254 127),Z7054,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u28 Z549 28),Z4404,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1777,(R Z5199 u86 86),Z1777,Z1777⟩,⟨(R u80 Z2493 80),Z5794,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3527,Z7289,Z3527,Z3527⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4662 u120 120),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1937,Z5319,Z1937,Z1937⟩,⟨Z2662,Z6281,Z2662,Z2662⟩,⟨Z3754,(R Z7770 u95 95),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1250 57),Z4822,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2185,Z5465,Z2185,Z2185⟩,⟨(R u121 Z2957 121),Z6901,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4286,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1518 62),Z4948,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2323,(R Z5581 u120 120),Z2323,Z2323⟩,⟨Z3337,Z7147,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨(R u100 Z1845 100),(R Z5218 u86 86),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2547 121),Z5824,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7384,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z4698 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,Z5338,Z1974,Z1974⟩,⟨(R u84 Z2701 84),Z6695,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3787⟩⟩,⟨⟨⟨Z194,Z4082,Z194,Z194⟩,⟨(R u28 Z1300 28),(R Z4865 u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2224,Z5483,Z2224,Z2224⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z476,Z4308,Z476,Z476⟩,⟨(R u65 Z1692 65),Z4973,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),(R Z5744 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7187,Z3415,Z3415⟩⟩,⟨⟨Z649,Z4583,Z649,Z649⟩,⟨(R u100 Z1863 100),(R Z5263 u86 86),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2602,(R Z5857 u120 120),Z2602,Z2602⟩,⟨Z3647,(R Z7599 u95 95),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z906 84),Z4741,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2012 71),(R Z5379 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2758,Z6756,Z2758,Z2758⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R Z4748 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2021 71),Z5386,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2769 u125 125),Z6767,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4094,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z4871,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2236,Z5489,Z2236,Z2236⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6963,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z482,Z4330,Z482,Z482⟩,⟨Z1706,Z5008,Z1706,Z1706⟩,⟨Z2401,Z5754,Z2401,Z2401⟩,⟨Z3428,Z7215,Z3428,Z3428⟩⟩,⟨⟨Z660,Z4596,Z660,Z660⟩,⟨(R u100 Z1868 100),(R Z5269 u86 86),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2611,(R Z5866 u120 120),Z2611,Z2611⟩,⟨Z3666,Z7612,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z4788,Z1025,Z1025⟩,⟨(R u57 Z2091 57),(R Z5405 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6854 u95 95),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4216 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1390 u92 92) u95 95),Z4892,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2261,Z5534,Z2261,Z2261⟩,⟨(R (R Z3120 u92 92) u128 128),Z7025,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z519,(R Z4360 u120 120),Z519,Z519⟩,⟨(R u100 Z1749 100),Z5042,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u127 Z2446 127),Z5774,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3498,(R Z7259 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z4636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1911,(R Z5298 u86 86),Z1911,Z1911⟩,⟨Z2645,Z6095,Z2645,Z2645⟩,⟨Z3715,Z7668,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4807,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2151,(R Z5428 u120 120),Z2151,Z2151⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4260,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1469,(R (R Z4934 u86 86) u120 120),Z1469,Z1469⟩,⟨(R u100 Z2285 100),(R Z5563 u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7086 u95 95),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u28 Z562 28),Z4416,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1789 u36 36),(R Z5204 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2515 57),Z5802,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7328,Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4675,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1951,(R Z5324 u120 120),Z1951,Z1951⟩,⟨Z2667,Z6469,Z2667,Z2667⟩,⟨Z3761,(R Z7785 u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4038 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),Z4853,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z5470 u120 120),Z2194,Z2194⟩,⟨Z2965,Z6910,Z2965,Z2965⟩⟩,⟨⟨Z452,Z4295,Z452,Z452⟩,⟨(R Z1574 u32 32),Z4956,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2342 u125 125),Z5715,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7168,Z3357,Z3357⟩⟩,⟨⟨Z621,Z4564,Z621,Z621⟩,⟨(R u100 Z1850 100),(R Z5227 u86 86),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2560,(R Z5835 u120 120),Z2560,Z2560⟩,⟨Z3610,(R Z7492 u95 95),Z3610,Z3610⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨(R u7 Z1984 7),Z5367,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6726,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z947 84),(R Z4770 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2044,Z5391,Z2044,Z2044⟩,⟨(R u126 Z2806 126),Z6793,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨Z1341,Z4876,Z1341,Z1341⟩,⟨Z2240,Z5494,Z2240,Z2240⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6976,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z486,Z4338,Z486,Z486⟩,⟨Z1729,Z5016,Z1729,Z1729⟩,⟨(R Z2426 u63 63),(R Z5758 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3443,Z7222,Z3443,Z3443⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4603,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1879,(R (R Z5274 u86 86) u120 120),Z1879,Z1879⟩,⟨Z2619,Z5931,Z2619,Z2619⟩,⟨Z3674,Z7619,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,Z4792,Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z5410,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6867,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4226 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1397 28),Z4899,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2271,(R Z5539 u120 120),Z2271,Z2271⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7040,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z535,Z4382,Z535,Z535⟩,⟨(R u100 Z1754 100),Z5049,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5780 u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3505,(R Z7263 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4650,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1921,(R Z5305 u86 86),Z1921,Z1921⟩,⟨Z2655,Z6183,Z2655,Z2655⟩,⟨Z3722,Z7676,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z4811,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z5457,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2948 57),Z6894,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4274,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z4941,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2295,Z5570,Z2295,Z2295⟩,⟨Z3322,Z7113,Z3322,Z3322⟩⟩,⟨⟨Z574,Z4528,Z574,Z574⟩,⟨(R u100 Z1793 100),(R Z5211 u86 86),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2522 57),(R Z5808 u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,Z7339,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z817 1),(R Z4682 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,Z5331,Z1961,Z1961⟩,⟨(R (R Z2689 u20 20) u36 36),Z6475,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3776,Z7826,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4056 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1277 121),Z4857,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,Z5475,Z2202,Z2202⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6915,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z459,(R Z4301 u120 120),Z459,Z459⟩,⟨(R u1 Z1663 1),Z4960,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),Z5728,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7180,Z3382,Z3382⟩⟩,⟨⟨Z631,Z4571,Z631,Z631⟩,⟨(R u100 Z1855 100),(R Z5231 u86 86),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2581 u54 54),(R Z5844 u120 120),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3627,(R Z7533 u95 95),Z3627,Z3627⟩⟩,⟨⟨(R Z887 u20 20),Z4716,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1992 7),Z5371,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u54 54),Z6741,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4777 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2055 u36 36),Z5395,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,Z6810,Z2826,Z2826⟩⟩,⟨⟨Z268,Z4116,Z268,Z268⟩,⟨(R u28 Z1346 28),Z4883,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z5499,Z2245,Z2245⟩,⟨(R u121 Z3059 121),(R Z7003 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z490,Z4346,Z490,Z490⟩,⟨(R Z1735 u36 36),Z5027,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2433 127),Z5764,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3452,Z7230,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z689 80),(R Z4612 u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1897,(R Z5283 u86 86),Z1897,Z1897⟩,⟨Z2623,Z6031,Z2623,Z2623⟩,⟨Z3689,Z7626,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u86 86) u87 87),(R Z4796 u120 120),(R (R Z1073 u86 86) u87 87),(R (R Z1073 u86 86) u87 87)⟩,⟨(R u121 Z2121 121),Z5420,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2935 57),Z6872,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4235 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z4923 u86 86),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2276 100),Z5547,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3205 126),Z7048,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z544,Z4396,Z544,Z544⟩,⟨Z1758,(R Z5194 u86 86),Z1758,Z1758⟩,⟨(R u80 Z2484 80),Z5789,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3521,Z7273,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),Z4656,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,Z5316,Z1925,Z1925⟩,⟨Z2659,Z6269,Z2659,Z2659⟩,⟨Z3737,Z7681,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z4818,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,(R Z5461 u120 120),Z2177,Z2177⟩,⟨(R u121 Z2953 121),Z6898,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4280,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1507 62),Z4945,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2318 u46 46),Z5575,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3327,(R Z7143 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z585 80),Z4540,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u100 Z1799 100),(R Z5215 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2541 121),Z5818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7377,Z3589,Z3589⟩⟩,⟨⟨Z833,Z4688,Z833,Z833⟩,⟨Z1971,Z5335,Z1971,Z1971⟩,⟨(R u100 Z2695 100),Z6639,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4064,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1288,Z4862,Z1288,Z1288⟩,⟨Z2212,Z5479,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6924,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z470,Z4305,Z470,Z470⟩,⟨(R u1 Z1672 1),Z4964,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2384 126),Z5738,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7184,Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z4580 u120 120),Z644,Z644⟩,⟨(R u100 Z1859 100),(R Z5260 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2590,Z5853,Z2590,Z2590⟩,⟨Z3642,Z7572,Z3642,Z3642⟩⟩,⟨⟨Z899,Z4735,Z899,Z899⟩,⟨(R u7 Z1997 7),Z5376,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2749,Z6746,Z2749,Z2749⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4781 u86 86) u120 120),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5400 u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R Z2851 u63 63),Z6823,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4200 u86 86),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,Z4887,Z1358,Z1358⟩,⟨Z2252,Z5504,Z2252,Z2252⟩,⟨(R u28 Z3091 28),Z7014,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z503,Z4352,Z503,Z503⟩,⟨(R u100 Z1741 100),Z5034,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u127 Z2439 127),Z5769,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3486,Z7234,Z3486,Z3486⟩⟩,⟨⟨(R Z703 u94 94),Z4624,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1903,(R Z5293 u86 86),Z1903,Z1903⟩,⟨Z2634,Z6083,Z2634,Z2634⟩,⟨Z3708,(R Z7655 u95 95),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1084,Z4803,Z1084,Z1084⟩,⟨(R u121 Z2128 121),Z5424,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),Z6883,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4246 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1455,(R Z4930 u86 86),Z1455,Z1455⟩,⟨Z2280,(R Z5556 u120 120),Z2280,Z2280⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7056,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u28 Z554 28),Z4406,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1779,(R Z5200 u86 86),Z1779,Z1779⟩,⟨(R Z2501 u128 128),Z5796,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3528,Z7290,Z3528,Z3528⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4664 u120 120),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5320,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2663,Z6395,Z2663,Z2663⟩,⟨Z3756,(R Z7776 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1253 57),(R Z4823 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2186,Z5466,Z2186,Z2186⟩,⟨(R u121 Z2961 121),Z6904,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4288,Z436,Z436⟩,⟨(R u62 Z1519 62),(R Z4949 u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2325,Z5582,Z2325,Z2325⟩,⟨Z3351,Z7153,Z3351,Z3351⟩⟩,⟨⟨Z602,Z4554,Z602,Z602⟩,⟨(R u100 Z1846 100),(R (R Z5219 u86 86) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2548 121),Z5826,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7385,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z4699 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,Z5363,Z1975,Z1975⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6713,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4084,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1302 28),Z4866,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2225,Z5484,Z2225,Z2225⟩,⟨(R u57 Z3022 57),Z6930,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z478,Z4314,Z478,Z478⟩,⟨(R u65 Z1694 65),Z4974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z5745,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,Z7202,Z3417,Z3417⟩⟩,⟨⟨Z650,Z4584,Z650,Z650⟩,⟨(R u100 Z1864 100),(R Z5264 u86 86),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2605,Z5858,Z2605,Z2605⟩,⟨Z3649,(R Z7602 u95 95),Z3649,Z3649⟩⟩,⟨⟨Z910,Z4742,Z910,Z910⟩,⟨(R u71 Z2013 71),Z5380,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2761,Z6758,Z2761,Z2761⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36927 ok36927)
