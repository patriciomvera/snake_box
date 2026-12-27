import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s45991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577716415) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 1117018059967332363) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 7896107289032050409536) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332377) (lf 7010429357724455305228) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 352267) (lf 3227941) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 8634040080386325397528) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276696379524) (lf 9150566957436944203852) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15369789603) (lf 999880487445659668) (lf 15369789603) (lf 15369789603))) (node (node (lf 12013723795) (lf 3440973) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 8412535047308448284716) (lf 3288719399) (lf 3288719399)) (node (lf 129206509461699) (lf 1103458883646619656) (lf 129206509461699) (lf 129206509461699)) (node (lf 13282196222757368004680) (lf 999890383050047526) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 48932092846101) (lf 3506547) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 1035926877187604532) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 1103509463866605616) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856716849) (lf 1044949469739286608) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 774702706307989528) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 9150548936441364922432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558297154224275482) (lf 7674539165976971395084) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 918828892453707908) (lf 3506477) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127554490237064) (lf 1116976278525575192) (lf 127554490237064) (lf 127554490237064)) (node (lf 127008023060679) (lf 9150566961834990714964) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 792716003695263766) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 14832738507) (lf 1103475376589717516) (lf 14832738507) (lf 14832738507)) (node (lf 58830516477995) (lf 891806189405798442) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 85232590957989897410068490) (lf 1116976279532273688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 7896071254737473241142) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569875) (lf 134704133767248) (lf 14698569875) (lf 14698569875)) (lf 2023651))) (node (node (node (lf 10000343173) (lf 3293453) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 819738702581776408) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115624304816) (lf 1116998268758130752) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832853149) (lf 891789696731381772) (lf 14832853149) (lf 14832853149))) (node (node (lf 1695879) (lf 3424567) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 8043645193033766928412) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729259986953) (lf 1026938369496318038) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 738675005042491418) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 8412535051706494795828) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 1103478676064174106) (lf 6375989323) (lf 6375989323)) (node (lf 1062978719843958954) (lf 936845485422542896) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 15944730714125) (lf 1116992771199516683) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279119897) (lf 954863184077553718) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232641470535) (lf 666607517547266056) (lf 52232641470535) (lf 52232641470535)) (lf 7986798647))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 7896125281440327368728) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867587) (lf 8486529204579442917448) (lf 14295867587) (lf 14295867587)) (node (lf 122610245099679) (lf 693635710233821204) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 103915460059301) (lf 9150548916650155622428) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044949476249747592) (lf 9150639022727563657306) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8781695141208057757862) (lf 8560081973902582349860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118209782145171) (lf 3359083) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 900818889037381684) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412365) (lf 1103496269055787046) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666798638) (lf 1071971067906097208) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14832345229) (lf 963886877550231636) (lf 14832345229) (lf 14832345229)) (node (lf 105015911211163) (lf 1116992771199991862) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553951382) (lf 1071931485487300616) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8120901689)))) (node (node (node (node (lf 548869) (lf 16510599358) (lf 548869) (lf 548869)) (node (lf 12953313437) (lf 1117021358502264843) (lf 12953313437) (lf 12953313437)) (node (lf 34638576148527) (lf 900825486107148352) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769417) (lf 666609716570521612) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 80999653353768227677749252) (lf 3227943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 9150566928849641881624) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 1026932872743518284) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442819) (lf 6272631657866327261206) (lf 15772442819) (lf 15772442819))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 837764096207568940) (lf 4228243499) (lf 4228243499)) (node (lf 1053955576194228418) (lf 1103475376321282056) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 128108608659657) (lf 8560145025396877279270) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 1026919678603984948) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 134704133701688) (lf 1728595) (lf 1728595)) (lf 7583965233))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 7379508360984463310872) (lf 3422904355) (lf 3422904355)) (node (lf 12819325111) (lf 9150566950839874437184) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 738667310608580620) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 253963) (lf 3244337) (lf 253963) (lf 253963)) (node (lf 58826892337187) (lf 774704905331245084) (lf 58826892337187) (lf 58826892337187)) (node (lf 127008023109831) (lf 116555749523540) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 82469278122006) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 3277145) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 94565516967980) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 134699570364428) (lf 15906513101) (lf 15906513101)) (node (lf 1630361895557480490) (lf 1071950177184972842) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 120407060603027) (lf 900814488306286603) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161174) (lf 864791191529979958) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1531272257522515988) (lf 134705744511064) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1859763))) (node (node (node (lf 11074117765) (lf 3244303) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 7896071238244798824472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 8634031099575349706824) (lf 1630403) (lf 1630403)) (node (lf 995415378645057692) (lf 1044912086343680012) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 927837191354318982) (lf 3309881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 900805693824106524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57730333745161) (lf 1117010363385905238) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805324288199) (lf 936833390257569818) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 9150422829054728552500) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 1103478676735262756) (lf 7449862223) (lf 7449862223)) (node (lf 15906726061) (lf 909831583300042808) (lf 15906726061) (lf 15906726061))) (node (node (lf 1279038238836817932) (lf 900825487650652224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11511308769138242404376) (lf 9150548930943806783542) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 65426780905495) (lf 675614716802023432) (lf 65426780905495) (lf 65426780905495)) (lf 16712130775))) (node (node (node (lf 79791760533807327459983364) (lf 3490073) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 918817894384107544) (lf 1368103) (lf 1368103)) (node (lf 15369609417) (lf 8634112164368642523208) (lf 15369609417) (lf 15369609417)) (node (lf 14967038111) (lf 765693306419363860) (lf 14967038111) (lf 14967038111))) (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (node (lf 97318390243469) (lf 1116978477548699676) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 126451354222688) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 1071946878650089508) (lf 1908841) (lf 1908841))) (node (node (lf 7896026202252887867526) (lf 3539307) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638579237) (lf 954862083492184116) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 1103478677137915946) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411994831) (lf 1044957166320730168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 4228112411) (lf 1117010363385823243) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 918836586081779770) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287348821) (lf 8560181037701221892104) (lf 53332287348821) (lf 53332287348821)) (lf 16712122612)))) (node (node (node (node (lf 548875) (lf 991329) (lf 548875) (lf 548875)) (node (lf 12953297041) (lf 6715317487938654404632) (lf 12953297041) (lf 12953297041)) (node (lf 11732417495893935505438) (lf 7896161332227578953792) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 103971162662587912732344344) (lf 6051207673089068548108) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 95117487743109) (lf 3162411) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637733513) (lf 1116976278525444120) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821732469624815622) (lf 1117004865827897420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 195720049893474) (lf 747680005273993238) (lf 195720049893474) (lf 195720049893474))) (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 1103492968507588616) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8560226090190170095654) (lf 15638257865) (lf 15638257865))) (node (node (lf 84122707067016) (lf 3187075) (lf 84122707067016) (lf 84122707067016)) (node (lf 93696104730989123407855654) (lf 1053941276368257076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 134706147213368) (lf 14430150867) (lf 14430150867)) (lf 811091))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8486313005409049673752) (lf 15235063971) (lf 15235063971)) (node (lf 12819292319) (lf 1116998268757999680) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 7010528436916257636364) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 647199) (lf 3375413) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 8486313007608072929308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466157489772093574) (lf 9150611997831264501844) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 855766398478565398) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136316053) (lf 3473755) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678124) (lf 9150638997438796218412) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15906480269) (lf 1103490770289606676) (lf 15906480269) (lf 15906480269)) (node (lf 130307900137643) (lf 8560226092389193351210) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 120409073901723) (lf 819754097288069172) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 8486403093894271664182) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803989) (lf 6051162634893771505672) (lf 14832803989) (lf 14832803989)) (lf 2007269))) (node (node (node (lf 1351813) (lf 3522835) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 9150449835259330035736) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 8634040106774604464200) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938719) (lf 909804096448970764) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5435957261) (lf 3473723) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 954848889352650780) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 1035945569556414550) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 8560226083593100328986) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84023517546408279848181766) (lf 3359079) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 864790090944610356) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 1103496268921569316) (lf 16040730831) (lf 16040730831)) (node (lf 1067481769849749676) (lf 936857579513495608) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14832345243) (lf 918844280247222283) (lf 14832345243) (lf 14832345243)) (node (lf 34638576050203) (lf 100063075106870) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 747672308692598792) (lf 122609976631447) (lf 122609976631447)) (lf 2023607))) (node (node (node (lf 10268778629) (lf 3277083) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912193109417990) (lf 8412670144302153367576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369576581) (lf 9150639012831959007304) (lf 15369576581) (lf 15369576581)) (node (lf 1859683) (lf 891794094777892884) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3408201) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 1035913683719208988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385855918090) (lf 136347495825504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642343) (lf 1044925280483475492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 134701583630378) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 909835982286176326) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375858207) (lf 126450683084811) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 963872582355566650) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348809) (lf 1071931485487562760) (lf 53332287348809) (lf 53332287348809)) (lf 2007261)))) (node (node (node (node (lf 77978150488493595035746308) (lf 794689) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105563720745112) (lf 9150287705672744402968) (lf 105563720745112) (lf 105563720745112)) (node (lf 106115691405487) (lf 954868681635692608) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 675616913677795340) (lf 1794139) (lf 1794139))) (node (node (lf 774704907479523460) (lf 3309867) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15637815433) (lf 1035911484695953432) (lf 15637815433) (lf 15637815433)) (node (lf 118210990497987) (lf 8634040113371674230868) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638241507) (lf 6494019608349008805910) (lf 15638241507) (lf 15638241507))) (node (node (lf 83418980840614172431630340) (lf 3490133) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040468655) (lf 954857685445673004) (lf 16040468655) (lf 16040468655)) (node (lf 182524098199564) (lf 1103512759717183496) (lf 182524098199564) (lf 182524098199564)) (node (lf 16712016073) (lf 792726996664057898) (lf 16712016073) (lf 16712016073))) (node (node (lf 50031738724379) (lf 819738704125280280) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 837769593765707830) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698602707) (lf 1103509465343000646) (lf 14698602707) (lf 14698602707)) (lf 2023669))) (node (node (node (lf 1409392645) (lf 3178765) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 7822239225953552613400) (lf 12013887651) (lf 12013887651)) (node (lf 4362543153) (lf 1035933474928508992) (lf 4362543153) (lf 4362543153)) (node (lf 990912328639266970) (lf 7674638245168773726220) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1302673) (lf 3506485) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 8486322014807327686684) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 1117009263874408532) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798918) (lf 936831191771381782) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136283269) (lf 3211615) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 7822239241346715402292) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 1103472078725873686) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 96762929283120) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 981886983952629915) (lf 1116991671687872523) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023607) (lf 9150503894947532996662) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232775721031) (lf 5534689829625983565832) (lf 52232775721031) (lf 52232775721031)) (lf 8121147495))) (node (node (node (lf 581639) (lf 3326229) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 900803494800850968) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 1035937872303882312) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 7010438369321756573716) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 9731940489) (lf 3211583) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 9150539909450900865052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15638077641) (lf 119854284406874) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 765702102512386084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615985504407) (lf 3178857) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 7822320306140008218676) (lf 12148170899) (lf 12148170899)) (node (lf 14966972615) (lf 1103512761596231716) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 111056580591672) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537312397) (lf 1053952271081603083) (lf 10537312397) (lf 10537312397)) (node (lf 1414162721943142426) (lf 9150611981338590085174) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068439) (lf 891787497708126216) (lf 135804653068439) (lf 135804653068439)) (lf 2039929))) (node (node (node (lf 13490135177) (lf 3440925) (lf 13490135177) (lf 13490135177)) (node (lf 15503515811) (lf 9150539907251877609496) (lf 15503515811) (lf 15503515811)) (node (lf 15369674885) (lf 954875278705459276) (lf 15369674885) (lf 15369674885)) (node (lf 6913024035) (lf 855765298966937620) (lf 6913024035) (lf 6913024035))) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 8412526040109193527340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 9150639028225121796196) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227529) (lf 891803990382542886) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 48929945346057) (lf 3359091) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098981675319574676) (lf 963869283820683316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912858317001) (lf 1103490772168654896) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 999907975236354118) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1826975) (lf 136347495694343) (lf 1826975) (lf 1826975)) (node (lf 12953559213) (lf 1116994970223116346) (lf 12953559213) (lf 12953559213)) (node (lf 48934106505241) (lf 6124985642184786214924) (lf 48934106505241) (lf 48934106505241)) (lf 1810621))))) (node (node (node (node (node (lf 90117) (lf 16040845503) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 126451354222603) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 8043681241621995257920) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 7305577262904345001996) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 614411) (lf 3309861) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 963853890657894424) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964814980) (lf 112157703012428) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15772475619) (lf 1044916484390453268) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161207443) (lf 3457357) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 819749697698054188) (lf 4228259887) (lf 4228259887)) (node (lf 129207314800843) (lf 1103463281693196296) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044872) (lf 1044926379994841126) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 48932092846089) (lf 3539315) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772796967) (lf 98963563479092) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912791199888) (lf 1103512762401538096) (lf 114912791199888) (lf 114912791199888)) (node (lf 7584161873) (lf 1071971067906162768) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 9150359763266782461976) (lf 2617548835) (lf 2617548835)) (node (lf 12953575607) (lf 981890278326222912) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224209946) (lf 693631314334793740) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 253969) (lf 3522861) (lf 253969) (lf 253969)) (node (lf 127555161342088) (lf 6641602571436743295004) (lf 127555161342088) (lf 127555161342088)) (node (lf 118211393151171) (lf 1026937269984690260) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241445) (lf 891795194289520662) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 981879284283686956) (lf 16040452263) (lf 16040452263)) (node (lf 15906480331) (lf 1103478675124649996) (lf 15906480331) (lf 15906480331)) (node (lf 1630363545429098570) (lf 936842186350592042) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 102815008792731) (lf 1116976278524854283) (lf 102815008792731) (lf 102815008792731)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 8043744303020015894674) (lf 1103509466014089296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023635))) (node (node (node (lf 11074084997) (lf 3326221) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 9150404799263056248856) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 909804095509299212) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433759) (lf 3178809) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 864776896805077020) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57730333810761) (lf 1035945568885276758) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726957799) (lf 747682204297248794) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 8486322028001467220020) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 134700509626394) (lf 7449731147) (lf 7449731147)) (node (lf 1071985919098699946) (lf 8560226095687728234544) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1279038238836817932) (lf 1026922978682372154) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023577) (lf 9150539923744552026166) (lf 66524816023577) (lf 66524816023577)) (node (lf 47834326425623) (lf 675614714654539784) (lf 47834326425623) (lf 47834326425623)) (lf 7986667575))) (node (node (node (lf 1122313) (lf 3293463) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 918817893310365720) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609411) (lf 8634103157169387765832) (lf 15369609411) (lf 15369609411)) (node (lf 14967070927) (lf 738671706507608084) (lf 14967070927) (lf 14967070927))) (node (node (lf 11879456905) (lf 3547567) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 981870487116922908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1117012562409291866) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 891802890870915108) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 118209782210711) (lf 3441003) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 9150485879449511854132) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 134701315194918) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143398363182) (lf 122052099637304) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8117414155484147122316) (lf 1117009263874179083) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102816351084699) (lf 864793390553235514) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108003719927611542) (lf 855758701897170952) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66527500640313)))) (node (node (node (node (lf 155655) (lf 15973728446) (lf 155655) (lf 155655)) (node (lf 12953313433) (lf 136348502524016) (lf 12953313433) (lf 12953313433)) (node (lf 34638576148511) (lf 9150485886046581620800) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287234073) (lf 8191020978444014092300) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637733541) (lf 1026904284635856920) (lf 15637733541) (lf 15637733541)) (node (lf 56630687883331) (lf 9150611993433217990732) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 6493992586751244533782) (lf 15772442787) (lf 15772442787))) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 9150422824656682041388) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173398221003) (lf 1103478674856214536) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15638257893) (lf 7674737338654227218470) (lf 15638257893) (lf 15638257893))) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680295) (lf 9150611980239078457396) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839167571) (lf 16442392632) (lf 5839167571) (lf 5839167571)) (lf 974947))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 7896017195049270280216) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1026926274868412480) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 8560027917512914272268) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 385035) (lf 3260721) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 9150359765465805717532) (lf 58827831877675) (lf 58827831877675)) (node (lf 7896134315035445444742) (lf 1117009263874277460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273482311) (lf 1044917583901818902) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117108525703317) (lf 3342681) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 1116987273641721900) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432077) (lf 1103509461450686476) (lf 14027432077) (lf 14027432077)) (node (lf 131407546245347) (lf 909820589123387434) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 120409073885339) (lf 94564442800139) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986125593821334) (lf 9150449851752004452406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 186922681647124) (lf 134706147213400) (lf 186922681647124) (lf 186922681647124)) (lf 1728691))) (node (node (node (lf 1155205) (lf 3260687) (lf 1155205) (lf 1155205)) (node (lf 11611185315) (lf 864774697781821464) (lf 11611185315) (lf 11611185315)) (node (lf 1663171) (lf 954873079682203720) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1071933684510556172) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 12101532535098593321030) (lf 8486529212276024311894) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 135805324288167) (lf 84668301377562) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 84022336846697872777953286) (lf 3457381) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 7527136372163099492404) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 134701180715044) (lf 14027448523) (lf 14027448523)) (node (lf 15906676941) (lf 936853181466918968) (lf 15906676941) (lf 15906676941))) (node (node (lf 156132597465100) (lf 105562176749632) (lf 156132597465100) (lf 156132597465100)) (node (lf 11511308769138242387992) (lf 981884781841825846) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 103367511432038939215151174) (lf 6272631650169745866760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130743))) (node (node (node (lf 9740205138888510980100) (lf 3162395) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 9150503878454858579992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758963845) (lf 1035937872975020104) (lf 13758963845) (lf 13758963845)) (node (lf 1004422578034032798) (lf 792714902036152340) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 14027202705) (lf 3260743) (lf 14027202705) (lf 14027202705)) (node (lf 130304007577741) (lf 8486529180390187106332) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979639883) (lf 1117019159478976608) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 891802892078989348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026205551489900678) (lf 3162479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638464533) (lf 8412670159695316156468) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 134701583368234) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 1071984262045827128) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6375596059) (lf 1117012563415990362) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 9150503897146556252218) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 48934106603593) (lf 936823495189987336) (lf 48934106603593) (lf 48934106603593)) (lf 136905708437736)))) (node (node (node (node (lf 286739) (lf 991297) (lf 286739) (lf 286739)) (node (lf 12953264273) (lf 8412417942723020161048) (lf 12953264273) (lf 12953264273)) (node (lf 11732417495893667069982) (lf 8043735284817523802176) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 103972048106303450790821912) (lf 6124994649384040972300) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 8486529178191163850776) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848774) (lf 963886874932985940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727339044) (lf 7453232285785140805654) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 7896107278036934131756) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 1103496267042521096) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899593) (lf 8781587019075087368230) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 9150639001836842729524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698586323) (lf 134702925807678) (lf 14698586323) (lf 14698586323)) (lf 811059))) (node (node (node (lf 872488965) (lf 3260681) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 810731503327019032) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 8486529200181396406336) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867210) (lf 765688908372852748) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 647215) (lf 3391797) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 810733702350274588) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 1035944470044786772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 56631493189671) (lf 8560145016600784257046) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516339626117) (lf 3490139) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 1116987273641852972) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132620) (lf 134700107235348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411962059) (lf 1044928579018358826) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 120409073868947) (lf 963869285364187188) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 900819988549009462) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 6272523563778688778248) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007253))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 7527172385566955733016) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 9150548940839411433544) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756520526) (lf 936825694213242892) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 3288473609) (lf 3506491) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 9150621006130030886998) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 1044919782925336602) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84023517546408279781031942) (lf 3408231) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 8486367063997741006900) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 134701180977188) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 108857557303352) (lf 1957999) (lf 1957999))) (node (node (lf 86322065875085) (lf 963880280480464968) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 1116992771199860790) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 6494019600652427411464) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975))) (node (node (node (lf 13490004101) (lf 3293467) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 8486457120597125791768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674957) (lf 1117002666804641864) (lf 15369674957) (lf 15369674957)) (node (lf 6913040483) (lf 909808493555810324) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 3490121) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 9150620974244193681436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291233317385788735498) (lf 1035953266137808996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243913) (lf 765703199876530214) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 31337759301653) (lf 3309935) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387139475112755220) (lf 963869282746941492) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901350691461298487312) (lf 1103509463463952426) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911023) (lf 936857580050448454) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 128649974775819) (lf 1302683) (lf 1302683)) (node (lf 12685107373) (lf 9150548933142830039098) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769431) (lf 5534689831825006821388) (lf 66526963769431) (lf 66526963769431)) (lf 2007229)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 105563720745104) (lf 6641602569237720039448) (lf 105563720745104) (lf 105563720745104)) (node (lf 106115691405471) (lf 9150539929242110165056) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 675616915825278988) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 918820095555379332) (lf 3375405) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768164659336) (lf 9150620972045170425880) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007083520195) (lf 963886876006727764) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676963) (lf 765694403783507990) (lf 15906676963) (lf 15906676963))) (node (node (lf 86321931657363) (lf 3539285) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 954857686519414828) (lf 11745452199) (lf 11745452199)) (node (lf 182524299550732) (lf 1103463281961631756) (lf 182524299550732) (lf 182524299550732)) (node (lf 1117020816129425608) (lf 792726998811541546) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 50031738740763) (lf 900803497418096664) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 9150422830154240180278) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134467) (lf 1103512763877933126) (lf 14430134467) (lf 14430134467)) (lf 2007267))) (node (node (node (lf 2483134469) (lf 3195149) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 7896026202248525037592) (lf 15235113123) (lf 15235113123)) (node (lf 12953575613) (lf 9150620994035402981440) (lf 12953575613) (lf 12953575613)) (node (lf 999919527894007962) (lf 792710506137124876) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1433745) (lf 3522869) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 819740901605031964) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 981902372954128470) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798886) (lf 8560226081394077073430) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6641530511650192507012) (lf 3244383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 7896026217641687826484) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 1103478675795738646) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690250) (lf 1044931877552980016) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 981886983818403986) (lf 864791193073483830) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136281) (lf 7896161326730020814902) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232775720983) (lf 666607515399782408) (lf 52232775720983) (lf 52232775720983)) (lf 8121147479))) (node (node (node (lf 1122439) (lf 3162391) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 8633977029991542095896) (lf 12148056197) (lf 12148056197)) (node (lf 13758963907) (lf 1053952271081799752) (lf 13758963907) (lf 13758963907)) (node (lf 12913148743045081579550) (lf 7305586274501646270484) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1187981) (lf 3244351) (lf 1187981) (lf 1187981)) (node (lf 97318390292645) (lf 963856088607408156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399305) (lf 1117012562409160794) (lf 14027399305) (lf 14027399305)) (node (lf 135805189808295) (lf 8560054952304818077732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118208171548823) (lf 3228009) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 7896107282434980642868) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 1103478676869480486) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143666995278) (lf 1044946171204288568) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12684861589) (lf 109958679560203) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559979) (lf 1035927977370370102) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804116066455) (lf 936823494652919816) (lf 135804116066455) (lf 135804116066455)) (lf 8121147497))) (node (node (node (lf 7379382255801213173892) (lf 3490077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 963853889584152600) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964864194) (lf 9150539935839179931724) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 15504023779) (lf 891794095985967124) (lf 15504023779) (lf 15504023779))) (node (node (lf 12013707411) (lf 3342667) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 9150395803058917769260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 1117018059967430756) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 909818389160460326) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 48932092846103) (lf 3391859) (lf 48932092846103) (lf 48932092846103)) (node (lf 1098977826827436180) (lf 9150548929844295155764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 1103492971191943216) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913457) (lf 1044943972181147718) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579287) (lf 136348502524000) (lf 10671579287) (lf 10671579287)) (node (lf 12953559197) (lf 9150611983537613340730) (lf 12953559197) (lf 12953559197)) (node (lf 66526426882073) (lf 6272559594774731063308) (lf 66526426882073) (lf 66526426882073)) (lf 134156258083004))))) (node (node (node (node (node (lf 155653) (lf 16510730462) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 1117019160485757030) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 900825485033406528) (lf 35738356244535) (lf 35738356244535)) (node (lf 48933972287513) (lf 7453151215494289850380) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1155085) (lf 3162407) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 9150548914451132366872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964864132) (lf 1117004865827766348) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15504007363) (lf 693636809745448982) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013756563) (lf 3490125) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 9150404810258172526636) (lf 7449485359) (lf 7449485359)) (node (lf 129207314768067) (lf 1103472077786349576) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282196226605860028488) (lf 1071947978161717286) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10330573028832560988180) (lf 3252619) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930791) (lf 1116991671688233012) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791167120) (lf 134702925594680) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584161841) (lf 8781695128555888640080) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 6715425574329711493144) (lf 2885984291) (lf 2885984291)) (node (lf 12953575599) (lf 8412697187890150195264) (lf 12953575599) (lf 12953575599)) (node (lf 1558295504352788506) (lf 738667308461096972) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 127555161325704) (lf 7822194192156302082076) (lf 127555161325704) (lf 127555161325704)) (node (lf 127007486173379) (lf 1035944469373648980) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676901) (lf 909809593067438102) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283283) (lf 3178841) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 13758980237) (lf 134699570102284) (lf 13758980237) (lf 13758980237)) (node (lf 1630363545429098538) (lf 93464394399786) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 120407194837147) (lf 963856091224653852) (lf 120407194837147) (lf 120407194837147)) (node (lf 855784546461073558) (lf 864791190456238134) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1744981) (lf 1103512764549021776) (lf 1744981) (lf 1744981)) (lf 2023603))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 9150422813661565763608) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 7896161336625625464904) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 936825693676175372) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695903) (lf 3227961) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 864776897878818844) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48933703852041) (lf 1053959967663194198) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777095) (lf 765696602806763546) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822230220957885309060) (lf 3375461) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460881) (lf 819754095744565300) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 1103473179177041956) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 1044931877553242160) (lf 15906726117) (lf 15906726117))) (node (node (lf 156132597514260) (lf 1116994971229945914) (lf 156132597514260) (lf 156132597514260)) (node (lf 11511056563710617616408) (lf 963870382258569270) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 65427317907527) (lf 7010438362724686807048) (lf 65427317907527) (lf 65427317907527)) (lf 2040055))) (node (node (node (lf 40133852209157) (lf 3326231) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229436549) (lf 8412634115505134338072) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369674947) (lf 1026930673720262728) (lf 15369674947) (lf 15369674947)) (node (lf 14967070879) (lf 747678905762365460) (lf 14967070879) (lf 14967070879))) (node (node (lf 14026940553) (lf 3162439) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125925) (lf 9150566931048665137180) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829174317131) (lf 125351842578528) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870068535266164902) (lf 90165859516452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6715326495144419672198) (lf 3457387) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 9150503893848021368884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192783) (lf 1103509463195516966) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503516619794991923246) (lf 127550328864824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302559) (lf 117656804655190) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 9150449853951027707962) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108007568553853078) (lf 7674737322161552801800) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 13872496543862660726840)))) (node (node (node (node (lf 155659) (lf 135255903944894) (lf 155659) (lf 155659)) (node (lf 10537345169) (lf 136347495825419) (lf 10537345169) (lf 10537345169)) (node (lf 96111964126363120197550110) (lf 918839884616663104) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769369) (lf 8559955859918876213260) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 1035911484024815640) (lf 11879637129) (lf 11879637129)) (node (lf 98530627489893313900199942) (lf 1035940071998275660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8634112179769926238370) (lf 738672806019235862) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 29139004497941) (lf 3293521) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 864785692898099244) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173263995074) (lf 134699301666824) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136904835915977) (lf 909818390100131878) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893321) (lf 3473785) (lf 10268893321) (lf 10268893321)) (node (lf 34638307581975) (lf 1035926877858742324) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 134705073340472) (lf 6107603027) (lf 6107603027)) (lf 974931))) (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 810731502253277208) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 1035933474257371200) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 747674507715854348) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 385031) (lf 3309873) (lf 385031) (lf 385031)) (node (lf 90067113590792198824411146) (lf 6715425576528734748700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 8486529211176512684116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 1071939182068695062) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516071190661) (lf 3359067) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672337) (lf 9150611975841031946284) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306155323533) (lf 1103478675661520916) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245291) (lf 8560199070791429079082) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 102815008776339) (lf 94565516541963) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974220062870) (lf 7822320307239519846454) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 186922882998292) (lf 1103512766159634536) (lf 186922882998292) (lf 186922882998292)) (lf 1108019663920054450))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 8486367048604578218008) (lf 12148056227) (lf 12148056227)) (node (lf 1728707) (lf 9150539933640156676168) (lf 1728707) (lf 1728707)) (node (lf 53332690034775) (lf 7674737324360576057356) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1140957193) (lf 3391803) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 9150503880653881835548) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 1026938370301657174) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 1044919782925074458) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 84023517438318590189256710) (lf 3506533) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 7822284277342989189172) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 1103490771363348516) (lf 14027448519) (lf 14027448519)) (node (lf 15906676909) (lf 1044939574134423608) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537361557) (lf 1116998269764829248) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 6493992579054663139336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023655))) (node (node (node (lf 9740205143286557491204) (lf 3195163) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 7896161310237346398232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369674953) (lf 9150620998433449492552) (lf 15369674953) (lf 15369674953)) (node (lf 53332690018385) (lf 792714904183635988) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 1026906484464451612) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 128650377511008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 936838888352776228) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7896026205551422750854) (lf 3244399) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112869924) (lf 8486457135990288580660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192777) (lf 1103490771766001706) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 8560226103384309628990) (lf 16040943823) (lf 16040943823))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 954865383100809274) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882133) (lf 8560226073697495678984) (lf 66526426882133) (lf 66526426882133)) (lf 16712106216)))) (node (node (node (node (lf 548883) (lf 925793) (lf 548883) (lf 548883)) (node (lf 864778000343957648) (lf 8486204919017992585240) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 11732412989545260630046) (lf 954868680561950784) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 103972048137830297584074776) (lf 6272568601973985820684) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 112711552868493) (lf 3244331) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815461) (lf 1026904285441196056) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821735768159698950) (lf 8412679184486756958292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542244) (lf 747680007421476886) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 83417800140907063963435012) (lf 3424597) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 900814489917128748) (lf 11879702695) (lf 11879702695)) (node (lf 182524299550794) (lf 134699301928968) (lf 182524299550794) (lf 182524299550794)) (node (lf 16712016101) (lf 1044926379995103270) (lf 16712016101) (lf 16712016101))) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104703966975552176150) (lf 1116991671688364084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916739) (lf 1103496271203270726) (lf 14295916739) (lf 14295916739)) (lf 679987))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 9150395792063801491480) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 1026926275673751616) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 8560054939110678544396) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 81605370723245044590002182) (lf 3424565) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 9150395794262824747036) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 891795195497594902) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108525670533) (lf 3539291) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333678096) (lf 7084369478396991160372) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695823) (lf 1103509461987557396) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 891809487940681776) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 837756402579759250) (lf 98963563118603) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 9150485880549023481910) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 6493884492663606050824) (lf 1761367) (lf 1761367)) (lf 2007221))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 7822320290746845429784) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 981894676372734024) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 1044912086343942156) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435957257) (lf 3522875) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 8486457122796149047324) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455614601) (lf 9150639020528540401750) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941383) (lf 747687701855387684) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 100615582834835) (lf 3424615) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 864790092018352180) (lf 12550840499) (lf 12550840499)) (node (lf 14966972619) (lf 1103503965503078436) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929895) (lf 1044943972181000248) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 121506572230805) (lf 109960223260744) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414164371814629418) (lf 8486529194683838267446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068487) (lf 792708307113869320) (lf 135804653068487) (lf 135804653068487)) (lf 16577781943))) (node (node (node (lf 10268844169) (lf 3375389) (lf 10268844169) (lf 10268844169)) (node (lf 11745419427) (lf 8634031073187070640152) (lf 11745419427) (lf 11745419427)) (node (lf 14295867525) (lf 7896161338824648720460) (lf 14295867525) (lf 14295867525)) (node (lf 7181475939) (lf 936830091722686484) (lf 7181475939) (lf 7181475939))) (node (node (lf 82814444134824463330082835) (lf 3162443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707655931444491223180) (lf 1116978477548830748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 9150621013826612281444) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755017) (lf 792724797640802342) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 48929945346069) (lf 3342703) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517816152213) (lf 8412679166894570913844) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298454544) (lf 1103512761998884906) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1076488969238724782) (lf 8560226107782356140102) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302679) (lf 9060614240) (lf 1302679) (lf 1302679)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 53332287348761) (lf 5682263784414951669772) (lf 53332287348761) (lf 53332287348761)) (lf 1941725)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 105563720712336) (lf 7822194189957278826520) (lf 105563720712336) (lf 105563720712336)) (node (lf 12953575611) (lf 963875879816708160) (lf 12953575611) (lf 12953575611)) (node (lf 50033349713947) (lf 693631312187310092) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 918828891648401540) (lf 3440941) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127555161342116) (lf 1053925883205468184) (lf 127555161342116) (lf 127555161342116)) (node (lf 118211393167559) (lf 9150548947436481200212) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789605) (lf 765694405930991638) (lf 15369789605) (lf 15369789605))) (node (node (lf 99516071190675) (lf 3359063) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 14027432139) (lf 1103472078054785036) (lf 14027432139) (lf 14027432139)) (node (lf 1925227) (lf 8560081977201117233194) (lf 1925227) (lf 1925227))) (node (node (lf 85231410240267290920763402) (lf 963853892201398296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 1103496271471706186) (lf 14430134419) (lf 14430134419)) (lf 2007251))) (node (node (node (lf 2483200005) (lf 3244301) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 819738701508034584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575601) (lf 1053947873438023744) (lf 12953575601) (lf 12953575601)) (node (lf 14832853205) (lf 8560081960708442816524) (lf 14832853205) (lf 14832853205))) (node (node (lf 1695889) (lf 3359031) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 9150404801462079504412) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745223) (lf 8486484176279750525014) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777123) (lf 1044917583902081046) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 8043600170231632674868) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 134700241190934) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458690218) (lf 1071953475719856176) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 981886983952621714) (lf 954863185621057590) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953542169) (lf 954863183003811894) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 7010429355525432049672) (lf 65426915254343) (lf 65426915254343)) (lf 8121147447))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 900803495874592792) (lf 15369412773) (lf 15369412773)) (node (lf 14295834819) (lf 109958679756872) (lf 14295834819) (lf 14295834819)) (node (lf 122610245099727) (lf 7674521155976508391444) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11879456909) (lf 3277119) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511147) (lf 8412679153700431380508) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012041) (lf 9150612001129799385178) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266394310) (lf 792723698129174564) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118209782161559) (lf 3309929) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 900818887963639860) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 134701314932774) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666995246) (lf 114355115524152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14832345237) (lf 112157702848523) (lf 14832345237) (lf 14832345237)) (node (lf 105015911276715) (lf 9150620988537844842550) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108007568553951430) (lf 74772696727560) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121032793))) (node (node (node (lf 106507) (lf 3522845) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8412679151501408124952) (lf 15503581351) (lf 15503581351)) (node (lf 954875284611940484) (lf 963882476886474828) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15772459235) (lf 936830092259754004) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161191059) (lf 3375437) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 1117019159479058534) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642313) (lf 936839987327336486) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 31337759285257) (lf 3424627) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 8634058110177997701172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912791199944) (lf 1103496269726875696) (lf 114912791199944) (lf 114912791199944)) (node (lf 7584211025) (lf 936859779073704010) (lf 7584211025) (lf 7584211025))) (node (node (lf 12819095707) (lf 136347495694347) (lf 12819095707) (lf 12819095707)) (node (lf 12685058221) (lf 1116994970223247418) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (lf 16577847519))))) (node (node (node (node (node (lf 286725) (lf 16510730430) (lf 286725) (lf 286725)) (node (lf 10671595673) (lf 128650377510923) (lf 10671595673) (lf 10671595673)) (node (lf 35738356244511) (lf 8486403099391829803072) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426865689) (lf 7674512144379207122956) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 42334217805837) (lf 3211559) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 981868288093667352) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 8486529206778466173004) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 6125057705276382412822) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 837764095133827116) (lf 3154468903) (lf 3154468903)) (node (lf 981897982156300482) (lf 1103473177297993736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835916005) (lf 7453340380972290916390) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84628054252196339615170568) (lf 3375481) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930775) (lf 8486529193584326639668) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912656949392) (lf 134703462531128) (lf 114912656949392) (lf 114912656949392)) (lf 62129454063665))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 7084360455804573614104) (lf 2886000675) (lf 2886000675)) (node (lf 12953575583) (lf 8486484164185122619456) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350219) (lf 7674584201973245181964) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 774704904257503260) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 1053958868151566420) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 936831191234314262) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 86321931657349) (lf 3227993) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959783715651750) (lf 1035922479141093420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832771277) (lf 1103496267310956556) (lf 14832771277) (lf 14832771277)) (node (lf 1630363545428901930) (lf 1044928579018096682) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 102814874558611) (lf 1116978477548142603) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161190) (lf 8486367065097252634678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 186922882998354) (lf 134705073340504) (lf 186922882998354) (lf 186922882998354)) (lf 1859795))) (node (node (node (lf 10000375941) (lf 3211535) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 7822284261949826400280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570617411) (lf 954873078608461896) (lf 5570617411) (lf 5570617411)) (node (lf 14832738461) (lf 76971719983116) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695919) (lf 3277113) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 9150449837458353291292) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 117655261151318) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 909811792090693658) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (node (lf 864788446912544912) (lf 9150404814656219037748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 1103475378200330276) (lf 7449731143) (lf 7449731143)) (node (lf 15906726093) (lf 891817184522125368) (lf 15906726093) (lf 15906726093))) (node (node (lf 156132597514252) (lf 1116994970222805003) (lf 156132597514252) (lf 156132597514252)) (node (lf 11511308765289750364184) (lf 8486466144289054965814) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52232641372183) (lf 7674521149379438624776) (lf 52232641372183) (lf 52232641372183)) (lf 16712130791))) (node (node (node (lf 9739988966106397196292) (lf 3408153) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 8486421091800106762264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867593) (lf 9150611991234194735176) (lf 14295867593) (lf 14295867593)) (node (lf 14967038159) (lf 765693304271880212) (lf 14967038159) (lf 14967038159))) (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (node (lf 130303739125901) (lf 85769423945756) (lf 130303739125901) (lf 130303739125901)) (node (lf 58829040083011) (lf 1117018059967332448) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870067985174806694) (lf 1044925280483213348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7895918115861830975622) (lf 3506539) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 7896161325630509187124) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1103512761730449446) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943847) (lf 130849266401336) (lf 16040943847) (lf 16040943847))) (node (node (lf 2080595991) (lf 1117010364392734806) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 9150485882748046737466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798001593970114710) (lf 891787498916200456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905708437736)))) (node (node (node (node (lf 286731) (lf 991345) (lf 286731) (lf 286731)) (node (lf 12953297049) (lf 6346382606463792283672) (lf 12953297049) (lf 12953297049)) (node (lf 11732417495893935570990) (lf 9150503900445091135552) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66526426767385) (lf 8781316788803793485836) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 81000834017453136196747268) (lf 3326247) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15637815463) (lf 83570400690200) (lf 15637815463) (lf 15637815463)) (node (lf 98531217785703672605851654) (lf 9150621000632472748108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7305649325995941199894) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 864785693971841068) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173398212802) (lf 1103490769484300296) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712016103) (lf 936839987864404006) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268876937) (lf 3539321) (lf 10268876937) (lf 10268876937)) (node (lf 65425170161703) (lf 9150620987438333214772) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107619411) (lf 134705744511032) (lf 6107619411) (lf 6107619411)) (lf 974899))) (node (node (node (lf 873787397950718084) (lf 3211529) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 8412526029114077249560) (lf 12013838499) (lf 12013838499)) (node (lf 12819292335) (lf 105560633245760) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 765688906225369100) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 385055) (lf 3326257) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 8412526031313100505116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 1026937270790029396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029942616103) (lf 7453340372176197894166) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108257235077) (lf 3440987) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 9150620983040286703660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832738445) (lf 134700106973204) (lf 14832738445) (lf 14832738445)) (node (lf 130307900334283) (lf 936842186887659562) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 120407194820755) (lf 1116987273641295883) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 900819987475267638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916693) (lf 5460866824533992112136) (lf 14295916693) (lf 14295916693)) (lf 2040053))) (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 15369281699) (lf 864774698855563288) (lf 15369281699) (lf 15369281699)) (node (lf 1859779) (lf 963880277863219272) (lf 1859779) (lf 1859779)) (node (lf 52232909938767) (lf 891789697939456012) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288473613) (lf 3440955) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 7896161312436369653788) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012103) (lf 9150611998930776129622) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526599) (lf 909811793030365210) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84023517546404981246148614) (lf 3539301) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 8043645206227906461748) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 1103492970386636836) (lf 14966989007) (lf 14966989007)) (node (lf 15906480301) (lf 1071961172301299768) (lf 15906480301) (lf 15906480301))) (node (node (lf 10537361549) (lf 1116998268757737483) (lf 10537361549) (lf 10537361549)) (node (lf 34638576115755) (lf 1035927976699232310) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631495) (lf 738665111585325064) (lf 122609976631495) (lf 122609976631495)) (lf 2023639))) (node (node (node (lf 9740205143287027277830) (lf 3244315) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912192639614982) (lf 954846690329395224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295834757) (lf 1053952271484534856) (lf 14295834757) (lf 14295834757)) (node (lf 6510338129) (lf 855765297222058004) (lf 6510338129) (lf 6510338129))) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 9150611967044938924060) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 1117021358502264928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 8560226089090658467876) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1253401) (lf 3260783) (lf 1253401) (lf 1253401)) (node (lf 1387139475112869908) (lf 954862084565925940) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553310987325458780586000) (lf 1103496269324222506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040943791) (lf 1044939574134636606) (lf 16040943791) (lf 16040943791))) (node (node (lf 6375596055) (lf 125351037239307) (lf 6375596055) (lf 6375596055)) (node (lf 12953559227) (lf 9150539925943575281722) (lf 12953559227) (lf 12953559227)) (node (lf 48934106603545) (lf 1044909887320686600) (lf 48934106603545) (lf 48934106603545)) (lf 2007277)))) (node (node (node (node (lf 548899) (lf 925761) (lf 548899) (lf 548899)) (node (lf 86871888822416) (lf 702645112269930520) (lf 86871888822416) (lf 86871888822416)) (node (lf 106115691405495) (lf 8412670166292385923136) (lf 106115691405495) (lf 106115691405495)) (node (lf 103972048137830297449857048) (lf 6493929530858903093260) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 112711552966797) (lf 3260715) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637717129) (lf 9150611964845915668504) (lf 15637717129) (lf 15637717129)) (node (lf 113812943986883) (lf 8486466160781729382484) (lf 113812943986883) (lf 113812943986883)) (node (lf 195720049893412) (lf 8560036930209727168534) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 83418980732527781374738436) (lf 3473749) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 900814490990870572) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104460) (lf 1103509461182251016) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15638241481) (lf 8560289140584953397286) (lf 15638241481) (lf 15638241481))) (node (node (lf 32437539397651) (lf 3383707) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642841255) (lf 837769592691966006) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916691) (lf 134703462678598) (lf 14295916691) (lf 14295916691)) (lf 1666396739890462770))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 7084369463003828371480) (lf 15235080355) (lf 15235080355)) (node (lf 35738356228145) (lf 9150611986836148224064) (lf 35738356228145) (lf 35738356228145)) (node (lf 999920078253801626) (lf 792710503989641228) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1187975) (lf 3473717) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 7896026204447548293148) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852103) (lf 9150639019429028773972) (lf 48933703852103) (lf 48933703852103)) (node (lf 65427854647335) (lf 909809594007109654) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117110136348821) (lf 3162463) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333661712) (lf 7527091336166825705524) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5436465227) (lf 1103512760522489876) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 936845484885475376) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 981871590655615122) (lf 1116991672695062580) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558553) (lf 918834387058524214) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106587207) (lf 630578720528236552) (lf 48934106587207) (lf 48934106587207)) (lf 2023543))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 7896107267041817853976) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 1026930672914923592) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 675621311724306452) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 5436219409) (lf 3162431) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 954848890426392604) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595147913) (lf 1117010363386036310) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726941351) (lf 765702100364902436) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 9150449850652492824628) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 1103509463061299236) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929871) (lf 1071965570347876408) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 121506572230797) (lf 109957605818379) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629402) (lf 1026920778115612726) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976533143) (lf 855758700152291336) (lf 122609976533143) (lf 122609976533143)) (lf 16577650871))) (node (node (node (lf 13490069641) (lf 3391773) (lf 13490069641) (lf 13490069641)) (node (lf 12282290339) (lf 954846691403137048) (lf 12282290339) (lf 12282290339)) (node (lf 15369609349) (lf 954875277631717452) (lf 15369609349) (lf 15369609349)) (node (lf 7181492323) (lf 81369766494228) (lf 7181492323) (lf 7181492323))) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486540) (lf 7822230229749414133804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 1053967664647323748) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642341) (lf 855775192826708006) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 31337759301641) (lf 3482023) (lf 31337759301641) (lf 31337759301641)) (node (lf 1098981675319574692) (lf 8486466143189543338036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 101553901350691461164236816) (lf 134701986021424) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211049) (lf 8781587036667273412678) (lf 7584211049) (lf 7584211049))) (node (node (lf 1564831) (lf 7516979211) (lf 1564831) (lf 1564831)) (node (lf 12953559221) (lf 102262098362426) (lf 12953559221) (lf 12953559221)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (lf 1941693)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 105563586494608) (lf 774702705234247704) (lf 105563586494608) (lf 105563586494608)) (node (lf 106115691372719) (lf 963875880890449984) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224275530) (lf 7305604284502109274124) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 918828892453732493) (lf 3457325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1044931881714614408) (lf 9150638986443679940632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127007486189767) (lf 981901273442500692) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906709733) (lf 792716001547780118) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 3408215) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 963864884700430380) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 1103473177566429196) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 8781442906086034505770) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 85232590831888008332066826) (lf 83571944194072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569923) (lf 1103509465611436106) (lf 14698569923) (lf 14698569923)) (lf 2007219))) (node (node (node (lf 9463472261) (lf 3260685) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 8412535036313332006936) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 9150639008433912496192) (lf 12953559217) (lf 12953559217)) (node (lf 14832853197) (lf 855760899175546892) (lf 14832853197) (lf 14832853197))) (node (node (lf 1433735) (lf 3408183) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 9150422815860589019164) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166964745) (lf 9150566962934502342742) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608643271) (lf 1071939182068957206) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 819754094670823476) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 134700241453078) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458493610) (lf 891809489148756016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1286173) (lf 1035927978913873974) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 8486457137089800208438) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106488855) (lf 7674512142180183867400) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 9150485864056349065240) (lf 15369281669) (lf 15369281669)) (node (lf 15369576643) (lf 1117002666804510792) (lf 15369576643) (lf 15369576643)) (node (lf 14967070935) (lf 675621313871790100) (lf 14967070935) (lf 14967070935))) (node (node (lf 14026940557) (lf 3309887) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 8486466129995403804700) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 9150621008329054142554) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266394278) (lf 792723700276658212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 118208171532435) (lf 3342697) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 8486403092794760036404) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1103490771497566246) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 1044949469739221048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12684861581) (lf 1117004865827602443) (lf 12684861581) (lf 12684861581)) (node (lf 105015911276699) (lf 9150639002936354357302) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917328870719638) (lf 1044909887320424456) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121032761))) (node (node (node (lf 221195) (lf 3195173) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 8486466127796380549144) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878649868420) (lf 9150548943038434689100) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15369789635) (lf 8560226080294565445652) (lf 15369789635) (lf 15369789635))) (node (node (lf 10403111059) (lf 3391821) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 819749696624312364) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 1117021358502314090) (lf 120410416439491) (lf 120410416439491)) (node (lf 13282160193960349040712) (lf 91265371144230) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 48929945329673) (lf 3473779) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098981675319459988) (lf 9150566944242804670516) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 941365585509941392) (lf 134701986283568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584210993) (lf 8781587038866296668234) (lf 7584210993) (lf 7584210993))) (node (node (lf 14966579355) (lf 125351842578443) (lf 14966579355) (lf 14966579355)) (node (lf 12685058205) (lf 7822320312737077985344) (lf 12685058205) (lf 12685058205)) (node (lf 66526963769429) (lf 666609714423037964) (lf 66526963769429) (lf 66526963769429)) (lf 16577847487))))))
set_option maxRecDepth 524288 in
private def p45991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26444c2882d11d243e424650fd80be0c5406450fb80a643e6004806aa1ef0e3483b50f5871a42ca879c033011943c64188894a1c7034c29f90e2a1db14dc029844521d943be02990ed8976123a875c9070ae1213e42780b4a1d302d44228991105a01aa873c71f09e54396418890aa1c71304411c0531045438642280b4a0d741ac13650dba1b602d24bdc99512f61e5a84dc0532135437e1e8840ca1bb20c4454406f80a601ba84dc03700cd41de029909b127e22341358013000e41da84dc053106a218c84d508da11a09c286dc84b11bb25c446e50d9a12221ba83dc019016a41ec40f4899927e2262477c8e111dd435e49f8872a1ab414c85f4839907202d2423c847016941f61e880b520fa06727ddc0b50aea3eec42250d380a60334044806921a320c441e50cf81e6052a156c3d1055943362c7864d0c41432e04082ac919b265446650c992e2225a863c90f11c2210a420c899127e2102862d0911129213642680b49227265448950c3869a0dba7ffc34d07ad22464488fff065d43064c2888920cd42fe1a6836ca0bb036c82e50bd8aa20322442c0d9110942ee0cc90b1869a42c285cc0b520f6224a85bc991112142d64c288889063261441850ad80ae42b2859c055016a423c0a950b186da411c1eb48cb932e232a857c893212a0cca7f7c0411fdd42b601a80669077264c41d5061a0c20cca855c69320e31e5c8388944a13f020402b8227213e0abc44390a99326224a846d08d1111429e02b909e907321144c88838a113033c1698332910b00fc04c4829807e01040f1482791de02d4414884e903b2214446881d104e20b44769088a14b212405a4823816a2114424881d104620b44749089a11201aa851c98511d14286446893f11d9427e113826ca13b11142e3849490bf01540698177016a2114424881d104620b442f909b80ce00140a5509981120cbc84bc83b212b264c45350938a960322845d08b016942464c2885ea11f217c846c9851091422e4258fe9029522b641388aca1130024247505d83b2417242dc99110b5417e03380b520be20b2843c97110e141ce8398884a10b079c0a5508386420eaa840c991110921b64c9886c91cb2644472507f816a41f6436907b9326211a837c0b520de213283cc0f702c921864308971111541de0a5806720eb216c839c991105921564c98854a0e3265c4bc506f84d641b6413888ca0d7223405a8827109941a618e82c4a0cf089c135506581fe06f2831c32f20c302d4452905f9322211282ec0470131416e12e8c8ea0b31f5c0ae835d0751411e82388ca8fd31ecc3f44235846a08dc3d6505782ba0eaa82ac1990389414e4c488b3932a22ca827c7b5209d41463df84890b95413e1a98378a09b1f2c81f504b9fba00ba45ec997117941263d985910c8a04ac2d95047932e22c2822c7b306aa04c41bc50438b1a16a2820c149072540fe3d787e892fb25f43cb503d90f224564c58914925b24b44cb887490d31f14403482b905621a281dc62107ae40e6499894311a540de4889035932e24b2819c62120631e5c497898b12f940be2e5902d922224764cb891ca0570f9c1f48361058540a61b7902790f222d64c588b4a04b00a4015868ca04708ec18f82c2a0431f0c2fa81490b993e963cd8fa4a03f0fec3fd501d863a0b022c3c31b058515f62be80bd0b0d406e2f590198b16169a80bc01d005611f280ac22f045a0faa809c3e707d64046116900f863a0b0a170c22d05c20b02806c41d07cd402e2eb85cf021140263fc8219200f085c0fb84409f7b14e43c38fbc8bcb11442f250058aa611442874c8f8f6a0fdc1bb4c8d8312322e07b813a990f321c644cc890dd61bdc6474c8999221bb46464c87991632243788c869bcb37946f584b91bcd37966f48ded097a3792000c00700020c041369003866640064428fff932222927fec3f307d53fee2ac82030bae19aa7fcc99111ad3fde1fc87fa9feb02f406282169bd3130c25b8de89fe73f447f085e29fe3018425687d309553fbe02d80e1031e01ea7f6c009000a000429c84b70b7e12340a68feb91d63fa64b888609fcf12b47f2c6bf0d921eb27f1c3f106aa0dda7f0c7cf1fa13f7e060802e9fbb08bc11887ac9fb701842a984aa9fb315542874fd78aba03227eac7a10f4e17827e9c54f1fa307e43354fbd8012000425c848d1f7a15c27e7c7c70fd53f363e78cc88ae714dc2b94fcb81c207d40c68216926f264449b4fc98312087e07b813c8433087c05c821897cb2c441f98be48fdb1ebc3f64fc78f5e1f143f44fc58a9e16127e1c0c304353f0607383469f7f15bc7dec8e51f7726444834fb98f8a1f3438d45e58aa6141a2efc5e50f46177a7dbc1f9042d3ec62258fb09f6b153403084cd089212b27d6c54d1f593ece02d80e509b601ea7d8c51d0a96141a7d7c54d09aa12aa7d6c4d50b093eae2cd859d0f561e741bb8fa984ca094c0174fa78c8e10043fd4fa587f63e8e32387fa8e5b1cb47d0c31f05893e7e11982c09f3b13a43934947932a251a7cdc4e90c493e6636c8f909f2f041c0db4f959f2a32a42f68cc69f2b17cc2ff8c9a9f2716542cb802e9f2308cc18d82849f1f19342c7861e9f0f17c42b38f86980330042f985f718093006600860918393e362f985f7175d3e2e6108c310be2302a7c4c5690ada32127c3c4890995) (q (ReplayFast.packedGroup 6 0x3340198066a3430c2c852519f87a207a40ce441b883603228cec317040a44528cdc2051fad466609e814501f60dda898c20100ba44c28cbc167005612aa8cad0f30901464e1c49084a3230e04138518f87420e643d6518d86021abc3bd875e9faf0c947eb518b8112045442b883ca3131e043b051878ab212aa8a6d14d220546161a683d4a3070e0421951818c8616ca8bfc54d095500660a68fe9003145f62a6857ea2f71a943fd5179889211f28bbc02d08fd45d6264806ea2e7131403751718f5e1fea801c3010d5e1dec801826ca2df171c0a950eb928643aa8b6c02904cd45ae090824d005d45a622484b2a2cf089c84090b722cb09ac1588381079a10ca878c2cf006643c28b1c5b50d5212ca8b0c3cd0339457e32187faa2bb3f74133515ba0e6440a8acc83100d5455e2ad9155889212b2870c0d3098a43828a9c82511611c164ad87048a5b14b404e51518f9e20128a7c0f702c9453644588c70789452e1df8a32a2930c9417ac55b01910bc617a87f705e142be17f90af055d451e22484cf09010bb602480db05da077c04c51458712440c4309084a2870c940644923924625e28a0c3cd086a10ca89fc449090143c615790f100cd44f63a482f6a27702041668225112144e61998817065d44de83a8066a26743c4035511983be07843fd50f3889e11343d642ef80920bbc298809ca1df0bbc89950e783d6250a871c06720ea4212870c7810a7a15c2869c8bd1161427e01e822506d60abc1238881112942761808fbd819e00ec1698fbca1330eb40b3508d8b1a169a835c67f005d0eb63eb83a6874b0e943d283aca01342842474fe78fc60f22327c1f10c9d224617f88909f7b01f484c4f8b80ae41aa6f4c057211937960308fe69803020c87148278a7e209a40ec0591039222602b8888855b0204156484b80ba212a4cbc08321cd26562a4865a9327150484e499180fa434a4c5c0d71f7926163748de49307191c80449818c8a40224bfcc011f1525f6030911892ef14e4877497580fa43ca4b9c307213d25c62628de880d7014c035406780a6019a036c05300d901a60298068833b01fc0ce426b80ae09aa046c07d0119023e03e808e855f0204157419f80fe067a0d0c07f0341124602c8490891f0164247408980fa0222277c08309dd123602c848c892b016424a449380b2124a137c05704dd09ce02b827284e3015c138415380aa054a0a6c0550299053e02a814e82a301540a8414b80aa052a276c08309d913c604184f0811701f404542b181020ac2279c08309e51f9e3d787e692d7262c4be495593162552490c98b124123064c588c09293262c4a448ff932a23fa43bc99510ed20864c2882092b726144ad4927930a249a462c985118922064c2888090af261442b49439322438240dc991103523d64c8896a91c7264447a40f591c603d246ac8e311a922ee47188ba9147238c451487d91c621f2499c9431265248e4a189229233250c48c490592862412479c94311e521ee4a1887a92cb25dc4b2495792ee255a481c9771205252e4bb894a904b265c4124961932e25824a8c99712a12386470897492bf23844af494191c22502495c8e11255243e470890e927f24fc4b9495d927e2572464c93f1191220e49f8882927b25c449e492992e224a2463c971118d207e4c9881e90ff264c43f479793061e5a4bcc9810f2d21464bf8796904b25e43cb40f590a203d200cc825003120864108018903f207c00c481b9036006289ac3d103d20c24206510380ae440a842c0f300aa42123f4c7c90fd141161f890449f9f1ebc7e74faf80c23eba7d6c0e51f593f160748fc48d4f1ec4353437b8f6a0dea1bec7b506f93e6602f8f98850b017c14245b38f6616ca256c0610959059602e816482d701740b5416d80ba05b203dc05b00f505a602e816882cf01740b343798f6a0de21bfc7b506fd0dde3da83768fd71ebc3f544af80c212ba258c061096112ae03084aa9fc71ed47f14fdb88a23f6a7c8c05f1f2144ce17687faa2630c9485e489191220aba83cc1f500ba062483c512f8d1200ba46bc99111ae104a44fc977113d42b606990aca25b19f43a0512b8e961fea86fc05d03ea06340b2509587fa1d3c17947e78f921f9a449d0951125436e165905c91b301fc0f483d1061a089c1c682b11126264c46c8414a19f07a402b838d219d21c603f88708c9f193c0a990c990c6237c20a464f8c9e436c20a44b380c212ca438c1a10562432443848df927e237a86bc0d302ee41da860c30d00ae07a486090de911b435c44650678ff21102752c38920ed222618681e907a2419c20a8889130a236a749cea51d260e1c77d4ea5871a0e1475248fb91c223ea435c99110d544a60158482a24f07fc88a512581f200ba891c1f5019144860168482a23f12842f150b9a1720ac27d9c0451f6544762ac86e6a2374284136c05704d9212e0c6871100f502d642580b4a23303ac88bc54d0191445607591138a9e0322888c33d0191430686088daa21f1e042b8510d810242ca885c8e51059209e0298083104e43b2884c86d11cd441e35c895392f6254a882c66f0ae9439e22290e6a11b423405a5103860e419a880c8e711ef264c47b50ff86260322422c053016a21144c8882d00d6001c83550f981ce085a847c66f0cad23a605a908f0299212605a88451092) (ReplayFast.packedGroup 6 0xfbc9394a13955e2dac509811115a52dae086811314e12abe5178aaf021e2daa9afc05d01914d761a8819920654d6e310892d925a071a9acc08726754d5e1f787faa6ab1f3440253538b224d463eb87aca69f19d4348534d8f1a1e3c982534b8fa2108c40453498b3218cc93185e6a68f07dc94d52658cfa44b4932873aa68b24144a6525d8d4e014492e53438fae1772242c675090a1c8a9a0c359024a0df299fc7550cee1c8a99ec45f08e200ba99dc1cb207a16aa894c01d22514ce602580a0a66f3bcc77d871f1e094cd633a869324b7496c4a7533384aa0bc28e6d1cd00d54cc67938e49059e3cea997c6830ece1d0a760c403100d387670e82d11d814cb61558ec4a65725e4994c9190b4d4c9e1558f24a64b191c29953238ea6201a990c693263f252c45b531d869604341b7531b86960dba88fc7d3223d4c662a193178ec624fc4265315916642fa989c6750d254c4633a82ab0e494c3e274861ea61b180482150418f864102985c58b0bde16a2984d02d0b514c1e2c6860102224c162d4930386de4c0645d891aa5ff192c40446bd8d7a1eb297ec2ab07b21c9497dc96511a138860438e20a5f3252c34852038a7e480a97bc8c91069492e3da924aa1a700cc03490d112e90e4e3de8351076a0dbc8698392a5eb1f2481f52f38cbe18ea978ce771d96070472352ef80960272976c78b0f22172a975c15d0b2217842f18559236d4ba611c823b0f594b9e3d6823b07d54b9604082ff10994b8e29f8445092a440427952e181d6160a96fc0570446206a8dbc449236d4b762a184450d6a125296dc6b509254b6607988e8a5af142428792d58c7e499a969c30d03e24292968c223048d4b3e0bc8150a59b19b432c52cb83fa0f840da52c981ce4a2a963c0e7258b07e406452c38ab612c2960c31305b64afe11682c0a57b07dc18b843d08654aee021807aa5731bec37b8c6a98cb1bc437a86ed18c948de2cc9236a56f19d434a52b59c1205e46f952b38e861d1c28352b18ab62012957c0e901b6381a8ffc539097647fc24952ad859a432a955c71f215d4aa601992a78a26022a951c2cf25454a960268140a547022442090caa5431b64142529fa1ca15c294ed0d101114a6e18e80c8a53340142f292978e8e1cf294ac10507be4a4e32f81bca52303bc0798df4a51f078410d528d903e20ba945c1f7019123a602a88e8a1b3079c0ce90d902994a26028802ea50f1a143ea87ac812b0d0c1fc874f012a0bda449c2ff065e224c865528585fe089416682aea507151c356848ea5031e0419a527f83f603fc0b652638aa6498a93ec35307fe0de293dc1fd07c20c74219527987c2407293bc2eb24eb037404e5273882e0d6c1f252718ce61a4a937c58b0bd216a2936c951128942ae33990aaa4d704a41bc526982620de2933c5990c69051607c81b4827f051400e813ea4cb0c7c170526388a212b2930c7150fd51216348894912c511ee23d80210909497e025852524bb112c23e525b91760db292cc63d0b2616ca92bc913128e1a443c885a6a4ab1f5c2f352538fae0ea2928c3f704ba0dfa927c7a70d4e0144226847ca49b16442d9524b87ee1fea924c3f706f1491e82390c2a48b1f5c0ae83a8a4870ae47fe5241922a233a91fc67d0e7548f631f84fd0c6548ee3209236a4731f5c0ae85e0a46f06ac31a52358d0200ba919c07f0106485c2c6892f122a16a2835c68120d548c62c98632a45f0fcc3fd522d826e0df2501c12b0b6527c650189f0a457044c0e4522991460b5a913c8cb10e9489615c873ca44719f4353522185720f9290fc34d07b1280e40a8a02a43b08b41614f07810601f4783521b8106020490c4f49867e1102783c56b0a2d3abe40083e69d273abc7498f491e0d486633a8728a42f163431252158f9e2032909c05711da428c83690a5001e09b2908c0830a86250a907c0db0191483631f863892a7254c35d520b8096026a904c3d10829481e074821aa40b20ec4734e3981aa03340698e38a40711142609201891e47fe885806aa3fb15640f985cf0c5e19aa8fdc1f901d2444a8fcc0550b8e264c7f58152a3ef1a0c39d51f5807e026a757ce931d5d437e07f90de9e930e341c48f488cbb19748f9c5990c6547c60fd80ff036947be3178f96a3db1f3c40351eb870e052a8f4c10506aa06d28f3c1ed071a052a878c0d3060e089c87851e581f207cc0e681b4a30f11242eb9186a3c7130c3f18702a25b1d1489651e1836a06e40838632a15f0b3411290aea3bf20b4035506f80fe015c18681e920dd47760fa843d0439476e2dd8152a3b300dc035512f8d1644ba36ac6cf0daa1eb2346c68d0f59475e21f80e720ba076402382eb05d2026c8cc86430f6647228ead0812205474e32287fa88ab0c5c1a3445388aa114c3d651d191de123283ec081061241f28e7c3ff06ed42e6040830907a242e28e6d07304d9433e1c690cf10c209aa8e5d0f308f9472621f87faa38f1534256452d85d614b28e2c96b125e187a862d0c50561470e18b91c181ce10f41a351bf8b1a187a8dec061019146ee1a98376a373156425951b7899e12b28dac05d040203228d9d0d1011546c641b890f0ae946be1018164a35b1d1c3a051ab8eda20128b2c307044e020402b90a5109a42d444c9164a3530e1488151a7867e2212891c05d224546963398694a347))) (q (ReplayFast.packedGroup 6 0x1432914c44b0a113f3e35a881c940f18d43d583ea93ef01fc040921e8a2f1dfc50389b50efe145a4f9c55d13bb0c7c06449058f4a201a28bc9a9120a14443a88083010226ac506851711fa2584394867713e2276e3e389dc8a2f26ac506808300fa145c4fb85670e26276a4d5c81113ed2416041807d0e9a27fc90d890512cd1dfe4da877f102a26aa4f7c7a507c9275e12282d6935726a4041807d010227cc3a48745135627bc450c24505ae2284482c9050a3127460d5940e8eff26a43bf808313ae486c99f89f113a21f343a6943b13bb1c1c3f549d79352259c482880f1e0e27f4041807d12ce241428b85691e0e50d44eb47138e261fb23bfc08300fa02043bf872712d2259c451890528660b523bfc07d010227743bf82d493bb020c03e88a1120a1df428b49a993521d2c4ee880f13be276638a87ec935326a44ff89d1902a27ba4d4c07d010226a44e889dd0e8e281c4d6921b048a48a44b449d18e9e27724d4d43713b226a43a789d1286a203c4ef49d9a86e01f4040824505ae226c4b0921b1f9e19cc4f8880f287a1f1c3f5870d13a21d1c4ec4fcf810201f412282d71136258490d889d12921a4c37486eb0dee27c47e7943d94121d1c4ef49a9a86e26a4a1a943b901e26baa1cc35b074d4c2e088930aa86f50dc40794390e9e3f1c4ef54399f8e26baa1bc6f900fa020412282d7113a252434b49b5936a203c7e389b8a86b1c643f654338f12145aa18d34320f150be3878fcea85b107440352a388464a8aa15c3f107c950a63d486e2a84f19f43a286a6a5674acc39e542581a62072a11c35507e20f9aa10c0df013d507e2ab831f0e6e1dd240ed20110394d8e1139362a83b1f3c2cc865f0bb9506e32f9266a77301340a14db99eb63dac38f8f26830306046dc4cf58df21bcc37e8cf4930b3e044c24ded87d60b6c80949719f0237b44b88dee9f033e049dc54198dd61be437b8c6c98c3319c6328c60a53b00cc94e4873820e21ca7ebc05b01b23f5aa0bc0b3016209aca0ac86102a1504e25e86b104de222c4478fe911de05440588492a823088c186826aa3eb03648fa540f8b2618d2a06c1ff0289502e3d690f328131a1c0175407889245faa02c6c526f9500e07284df00f5161e1198586a8030c341c28de8a53b033494e8066a7ff05f403353fd8e8e1a2427d873aa7f701741d1839b046a1eb422c802ea7f308ac14253f785720bca7ddc30301ae1e1c7dd53f5809602629f9cdc102ee397a9f8c5ef0bea17ec65553ef808a137403d53ed9fee08529c0c6b52701220641e888104914fae0e7809aa7d3186433553e78c6206da9f2c3db05c14f8e865889925c94f861c0927a8cb3171c32c93df83de4f762e3814ca7b714747d893d9a4b211f29ddc1ed0dc9272e9dd89caa7af191492653d580c2017c3e986e2a7a720b403353d185a602329e7c22304d54f0648d88bb06e5196643289410cb14e3e9c793c0a78f034c180894311d220b40028066a71f12d49c753c58a2225d29e0c06127824f1c9e28f529f0312fc25d84c11f014f361138f8aa79709141b993c9a63e1a5a9e3c4bf09763d729e2c4c51ea1429e18390a6a5d71f5c97553c38ece47da9e0c06100b637646ee84b71bb54efe43f88a6a77b005424a40278ece201a00dc02700361ecc3d88480a72f1f449cb52eda5da1ae29ddc81313f527d67e389f513f54ee69dc84c5098e3dea9dccf7309923dd24fac80f13e94ede33d86a6a76b1e9c3d085e29f471ed47d146e5861a43da370c6e50f421b829d9c64324994ec63a78ff69e6b004424a4f219e420b3c79a53af89fa1cea9d6c223271113b622284eca5b3079c96c53ab848a1a5a900c017000e48029d4c6730d2140b62c59051205a49ba9d3c63f2495496e1558e9aa40b481404551538e9a1fea4f2c7c9274927568a9836c93a7496c938499fa1ba0cca4cec99d133e279430589d2933f17d42fc89d4933b267c4cd85f113394e96030805d0b22178a9d1c27310c2054a9d0c21d07f6085a9cfc7cb0fd5149e29387fa9f470ffc7d1539d8c821fea9cdc111218622e448c930aa7334c04861539780be0174214835b075d4e56030805f272719ec37153918f7e248c828538f818202dc2c2538d822249ba9c5c83311d612ec246800900d14e261808f8a9d4b05dc752481d903a09b29c3c2c905860d6c9c2c3f307cd4e0e1119381861e09b28acc56f22b2242a9bfc03f01b201ea9bec55b09594dee29293798896141a9bbc0f10382067a951c7d1100d4a4e18280cf214921ce31781bc907f1074949419d87a20b3c41f819d000a004c951483f90e6421c44c883f055a001c0445375886e0cd29b9c3f51f454dc630d81a0a6df07c41888414a5470bfc951536d83ce03cc0a9536b80aa07bc426536988b21eb29b3c18902cd4d9631885e4a6c70c1c1395361809e138423f52738206174c0b64b6b83da054a569c0830e3e089c7c5826d12e6223c19688e10ebd24ce2ab873308b21422498c96512611e364b088b0812b1ee43dd87bd0f6e1e343c58811101e204c04a8967126627d46748bd1198e30bc9a584230c96197c3348667100e33643b986210192064c1088ae703322fdc1ad83ef07cd02564fa8ce917a2331c617934b0846197c3348667100e33643a987730ece032467687230e4a13a41538c83012a2ca41558bf7155f) (q (ReplayFast.packedGroup 6 0xfaaa9ac3f52a8a069ca9a5581ab0217ec3078c4eab0329642fb8a7aaa6b0fd4aa295350346059aabfc0bd0cd555f659290cd164155ee1b08363005d55e6a62955eaaef0efc1d883bd148555ceab98baaaaeb100c40455738766294251bc3b507820efc51b557197a60ec4618556d86260b0a991ccdb19de33c45e98c8509d20d2c1b788b71162259481a933f0c3e33ac3c887cd26461c8aaa5c1ff2a95511e20e955f288e27bc40587b70f9a3f3466d8cef17a6321415387532ada33aaab7c9d9294155b61a58f9d0b1e55ae33b945aa057107481583e92ad30c7c40355678f761ef45e2553586b610a43e89535075d559633595638aba201aab0c0c70cd522861f288a10f59557e20e8808aabb1eac3d184290751556e2399228947b0ed41e08a3caab31ec41b086810f59555e3ea827f2aab19ec38586deaaa7105ca1c4ba5876a0efc5d255518502553e37186df2a9b156c255554b8186081481555498f621d2c9b954f7a9ee0f92aa3c417155e1f5ca7b554586b610a41f3554386b610a41f255418f9a502aa82c02f06c2502a67bc92f124240822e5c5cb18df24844974c6398de1bdc37e8c6298df33dc37d8c6ea8970fbca259504aa7f07340db553d82ca179aa9dd31f24e154e666d8819185154de3ea86870f5954d62c383e487d70fac80783e6947f0ed41e08a3eaa671ea41f2553192921a52814c34b021a0ecc81481c8aa5f4964225952d809e11faa95c81915d154a6340824f0d4d549e1d88b04aa4b1f4c3d6552386920dbaa90c10b24b1547e3ea940a92ab0e144b189550d7554761ad83eca6534d3c994894caa37162c65f55198dd21fb2a8bc811102630aaa8aca8b10222a5aa89c0510901535e13f94d6aa2301e4270550f810e072aa86c0290585542e06d8098aa131e643cd86dcaa0f171c7055505883a27ba981d3030b59540e4ae88eca99b53344a6550186961f0441254ff8f722d0a91ac6a708ee48d2a7ec34b06d953ee3ea83aaa9a31f54a6854f981860852a7bc5872871259e43d8966a9eb4c0c98554f38fbe1a4aa78c7d329df12842ee54ed86960ec41b654eb8a324d1434a54e9a63e4d3aa73c049014153961a583b506d9538e2c585a8a6d3115c9b44cc18bda17fc66054e1810e1462a6fc245010e0b5aa6ec34b06e1536e2ab80c8a9b30fbc1ad841707cd535e3ea9438a9ab012404d54d3a63e0dc23cac94d129e22ec48c879506e1534613f86e2a99f096417947958f2a16aaa66c9190b59532e60788191909532620188bd0721531e15291f505f553163d28f9ea987152c28454c188521f4440454bf99ce17a466754bd8fa61b72a5dc4510aa614224f7c9ef101152e62f68adaa96f17b466254b5a07a49baa18d4310bbd52ce3e787aca9631f4c373549587f25252a57c44b005d44962d9844b224952b637b86f918e14e3e1da8bd6a2e30fe48b849cd81f204ea4e4c6090bee33124ddc9cd13764e3c4e454aba0720f62a54d4a7102a203c65554a79952204465c54a1a942529640b88132947206467854a1a94220444078c2ea943310440a8c30a93f527c408881316a1527e5c2881916ad527601580210281526e4b29218a93300a40de54978af60322a4ac33f05f5524e2cd802ea923081c064548f88521f444065047a08e4612a46c9191299522e3e883a6a9131f343735487847608b435354858bfe180c62e54838cf61c2c36e5481875251fe0fd80ff036d51f64c488b312260dbc3ca85a8a8f703a42c2544b883a512aa3cc33f04b20beaa3bc7c128b551d615182db054151063009440a8e717cc3048c44a8e300bc1b189858b3a1eb24b8c98512e140de2c69217206e169aa37c59d02c24952a36c7990ff551ae82390bea8d3122435c472992d6258c3945467a8c6519640b88191705518e5a8881516a951862fe85e918a1517e57a81131971517645a836ea8b725ac4b1545983e60322a2bc80f19d951562fe85ff1595514e2fe85ff18e151468138372a7834f042d6544f8be23262a26c23306360b22a25c80b10121f34a0f5449923249baa23c7c51011511607c8142a88717f42ff85e918a551062fe85e914ad50fe2f98a6ca87b07cc10d543b84ae0bea9c7c3b5271d50ae2ff85e916f54ffe2fe85ff16c54fde2ff860114694f9e37589d2a2b303548ac419d860606728b5c25b22d541f60f4907ca17307a485c4891810222429c5c0d527154dd61819374a7cb166491c483f83fe20fa949c07d25254a0606b9280a5a7015c96952cd8a764b328ffc0d523fd47e60f791f8a4130c2490450cf861a433a86bc30121ad209e06a8826a7a300d49ff53718e924fda8eec0e723b94d9e01d93d0a4cb1fdc932535383d64dc296dc7b326a5476e0f791daa5a300dc96852c98a8e4b6a95cc6ed25714a3e0fc928ea5430c5c96450d981e643628f5c1ed23d5212e070884a855b0c2415649978a7e265a4cac1f11329264e02c8992932300cc4c849d18c7a2742935c1ff27cd49a61ff926aa47f07d49b3523787ee49a2903c6eb24e147be19192a0a047190491b500d83f2481a296c0df0a5925d606689749f3f0fbc80649ff86aa50aa4dac745247d21ce0ff8872935b0c749f24129825249f24d4c1ff23dd228639a90228eff0c6c7cf4517936a020c03e808113521dfc28b87490e8a26b445089fea86f012413354338896) (ReplayFast.packedGroup 6 0x40ca586c8131619581e1fa841d2056068c8119608977b2754811945d0f9e3f1c1fa8cef1656336c9ff96072bfa40acaaf91ed177a064c3258667170a551c310824517a624bc1a588b506da0eccb08560d883a5282b03c41d2bf9517640895fd178a2754b06945d0b1a3f1cb0387cf07ea40acaaf91ed0326192c3338621125e245440a8b95261a5846220820f06322684963545d9f8e408ca2e560d9f8e205440c841d1881581e81183f506aa57f4815841d0346581aaffc78b0d254f8e40c8b10a60f199c4024cbb85fe4f8a5e2cfc729512ef61aa87b520561074aaf8193100e27fc325875311420a9c2c495e7126218824eac3f52bfa40ac0d59605260e2ef4aff95672c1a58446628b1f16e62f1465d8675048a0d2c1da858d13a9584698395ff101e33b4afe9307177a57fc407960d1706162c2f696052ace19d45e8960b86964caaaffcbbd07ea57f481581ab260e58147e38cef19924ffc5e986750f86582c5c2834b12f224649858c9f841e2a425dec3f52bfa40ac0d593072c0a3f1c6538cab1632324c64f8bbd0cea559c2c7960d16d20914addc34b076a2752983d5fd2c0a0fd481581ab03263f1c40888152bfe5834add8cd707ea40ac0d581932c222cc46708bdf048a4334983892f153e22d4ad656118b1619d467190cd125e583eaf48be0abff20445e1820f2bfd56ee5bd8b7f28561934add560dabfa582e1fa902b034606ac20e960986aa581e4ff95d3045a323ab02c41d07ea53de3e894f6ac0757a449756018c0e17b453d55ff993a328453c93f10b9957f67e394a0abf74c042d555f9ab8222c2afbc7c3069625e2afac211019157ce1a583b329e957c698f92b6abdf0fd40d5902aa9ef0d6ca7b55ed904a251498955eb86960ecc088836eabd30d2c3e1896a91e723cc4a6470d8e1a1f9aaf3c6750e494b9e97383eaabcb228c4a755e3848a4cd2637c8b310cd13d633184f50c6d17360a487c30b1e19348668c6f0b995786333849d0bbd525e2bc9496abbf24c439142f580c20bd2aeec49d0ee94c1e1a583b3260d56eeadd959eabb70914a7e55d9a1e611faab7c7190fcd33de2c7864d19ee4332a46c45309652766a46869690d32764434835520b655ba982c34b0b1a4c12adfc58b265556f6ade8c450bea2952627d5bf189e17bc52c55d78f861732aeac60b1899574e20e89ff2b9e0b0aae8c59b1f51573e063831f2b9557360d1855d0cd5572e8f6866b101557260628582ab8f166ca5955c598de3e3aae1c59b0f59570681a8620ab7f17ac3028a7aab7b17c43058a6cab7724bc48a908cab731fd4adbd59d0096078a810c58f0c9a4082a7ac11129e921a61fa8869035640aca5055b58aaa1422ad8c6f5187126364c689570d7521a643495b12b1356245c255b190d2568e40894a4ab331d4c402486990d2511c66d945d902a338aa23c811101e3362434c8692a92568ca2e8815294233fca548c910b1a13a4a23892f122a083c550930d82224c32a2ed59910d232ac64293ff19de2f4c274834b2942083ca238a91125e0ecc088945cab47204440795a32b6a181cad894a0ab6b20444078ced2a92568c2c694a1190613a4a23892f122a16a4ad9c1112b63083c547502ba98a40aaad7c4a109c156b6a76820f187d56ae116956cab531284a5e55a78faa128437155a58f9e557aa23c61f288e1892ad1c869295156863fa959cab3f1634310559d83c6036c04e5599ab325282acdc01f005a11f2acccaaf0b0e1f44aa955978ba21eb2ac8c045053d408e32f9022973f0efc5cf5577aaee510aac7c5ff0c06181c52c558396a20ee459f4bbf8f7a1ee45df55778c02181462f557197a617f45da439186961ef41c84bff97fe30529ffccdb0b1a32aa5accb5916c62e142fe8b7096b355c49ff860916b155c65ae860316d12ffe3048bfea8e72ef43018baea8872a4452f85fd14f12e9651b8a25144e0ee451a4b4d96e22d341dc8b3893cb2e94ab849bb93ca510ca3989baaae755ec1f249e5aaee55cc4f25577992632ac2fb8c46aae717b43018c4eaa9712ac3704a37946e55dcab949e598be17ac66449bb993a17c4626486987ea21a41aa899d826e0de2434d58f08ca11e4434859113ca1f24aac958290d30fd4ac788690c8a26ea434c99d28ce1f1420e955f10d21574aa5866aab1f0fd4ac78355026e09741be558f933a54d6a9a88112b1320545ca5535970a52964078b82a88f064ca9a53978cee1d543924b5f8dfa2d7a991cb5d0dfa2e0a4cec645133a26ee2c989d10356198caad8638933b0fd432287b12b12529423c846d08ca19141fa899d0b221f3caac95830f9e1ec40609397137610748f687fb0d3e511a4ced3232b161194239850d07ea11b423c94a1083a563cac8899d039a564aacac81518e5564eabd83e6ab2315f4408881519c633fc6488c7309d2159c7be55358c9655e2991d58b08ca11cc286847908da0fd432287b1294210743fd869f0d364c8c2c887cf296647b4aaf855d2af6511e05f93950ee94c8e1fa95352b1e042c0918169264656044079590a64710745488bd3288e0ecc3259322ab2333b46418cd9198e2f4454784e902923adaac7c41d0c8a16cc3d1955f2b1b201c2ae8fd0ab17083ca5054a58c8a0fd43d894a52b131fec34f87ecab0f18342f9860914ad56162c894b2ab070fd4abd802f034e)))) (q (q (ReplayFast.packedGroup 6 0x5cc6e4565583f603fc0b255ad83fa06f265fccbf2b5a3352b29c35524d15946077814cac9f156c2f3564d863a0b22b25c4570a0d51ce1d583a70402059a5d6d4730c122eb2ae8c7b12c8a1ec4b1b95d0ac830ffcb2056498ab212b2b23c5df137504a60948353213159161a99350a13342641d24baf8c822ebaa8dc59d02112ebe2d081a9175e3286ada8638975f1904b1086350a1206a47ef49fb93f6546c65041a5834a18d25d6cbad175e17fc5da4de39bc639e2b20cfa92c665902b21c7d52baa1eb2b20c12106f158fe01a8068ab0f1124b195581ab0e5602b1ec3ab2c77040c3d656398972131c6ec56378fae2612b1ac121005d58ce1ab8359005d57561ae95d4ac631664b1055d586be00ba2bfc54f0afd55deabb8a550c1a311aabbc6070bfe2962569c30f15a54f1e02b93c6a88755dca2195d51955292609b837e948f291c524562f8fae16741af87acac5b19147c9802f024616ca04bc097264956f60ae83a4aae31eac1d34eb1aae22f0a5ffcbff1816306c2fe8c3097ff2ffc30185ff1809378e75881711bc55106a2095bcac57200c10183a4a4ab058c92a562981f603f43d656278e921feab12c0bd018a0872b11c35f074d52461069490ac4319043194b97869a0d2c5cb561f8202178a85cc227217155262d08634940f100433e874905721cf4aa481ab0c82281c40183e8aa93552433e874905721cf43a0961d8aae4de2b09c7d92941106e20c841aac1f203c7ca4a49ac26306a523ca470bda291c3038a48ac0f15642704a818bf629da523cc110bf6291a53aca8114e91816b0796070c0a17bc629561999722a842f78cd6ac2730842f78a50973f2e7c3ec83b5169929b6301860f14d92a06b098a810bd6296ab0bc7d30dbd584e30285ef18a129d664c8a750bf23122b07cc9d14f217e4626560794be17ac5425605a7920db2b01c5e3235e17725d2c6ed0dee2e325c8c80f17212cd63ec8ba507860eec59a55f185a64a72af7cc41077a2a82af6c7a5207d578e22484ae876f28dc1db55d38cea1c8aae6c2a325760a721dbcba516ae0edc5a355bb8dde33f2ad6c4e918fd55f64c487e4aad3052475454698cea55f2a33c34b2bc5515eb088376961f204c4078b0ea5cf203c811c81318313e6e3aa9468992b2ccc1228b949683579416c4b0d8cea09141a595ec95131be49944a3fa0e2481a517c3f5085a068c1f349fb8b1a163c64e49cb885655a41f2499d8c8a16ca434c99d10d2272c7e3960719cd24c64988f9a93ab28fc5a083bb145d272e40889ca93a317cc64a49cb933a3f1c4348bbc933b3f1c4e58a8913f627544e5899d06b61e941a489d1161a203cafe92e7209228f464f824516512c364fd89cb133a0d54a5249d193f627544e583f5035640ac81189d11619408e4ce835507ea06ac815946693f727544ce83f51f8e272c1aa8b85165609141ad8bd313f61e941a490232bfa1074815955f25ce47b40d1866720922a441088cf1076603249f3877319d5408e7e389cb133a0d545c28b2b13aa0fd40d5902b13a1272e40889cb1f8e205467f4e87848a534c95b49cb902219d44ce87a51f8e0fd44ea945713963a1c40a841d2056557c8f681930c961d4c67190230e4624c4311502389d232441b1836108ea282c230802e9d0f408ca2b49cb93aa515c824899d06b60d247e389cb146e3a1c64f5457933a57f4af787a525cf0fd420e902b2abe573440349d1933a1eac3228349048a0d6c7e383f513a206ac31c866325ce04ac51b8c9ea5cf19140f185252451272e4ce835528cd26764ce89cb1f8e2a26a2b8cee93972754afe87b307ea2a244e54c9fabe20db24e5cc9f101e2674afe96051652327c4ce956713960914407867513aa57f43228f9f25ce07342d952e78b1256ec5e84c9f93aa57f43d983f51512272c4ce8fc7165609144ea95fd25ce336c33a8cc90b1e56b45e987c3193d56b6b0295fc993f0d2c3cb88bb06da0ecc64f55998fa6502aa04c685281155f63de960aa7c71a1c13c86e29d1f54dc0174bdf97a20eec54749cb93aa2f7c407899d170619144ce8fc707ea04dc1be9013034606ac1be95d31396584a5efc99d1f8e2e144ce8fc707ea275409b837d0c8a27ecb09499d902227544ce95fd07ea1ecc54449eb8c9656624ced5fd2c0a57f44f586191f8e26747cf81931d1e20545ef8b31160a2c84abe86750b1e580a5efc193048a335c866892f116a4f8c5ef95ad19ee2a7a9f1c58f0cea583a747cb4716f633dc1078a349d0f09149f149eb93aa1ecc1fa961713d62a262c8841d0f9e22848f649ebac2e26747e389d525ce338433a8cbf13d62c941fa9619048a3e7c20e9605034649fc1f28bcd054e161cae795310586258c116820f04221c9454480c90ea6052440588071d0e15643e68e8f0d6a337aa7bc42929ed586e61483b1179958664ea8fc725ce2dfab0bc9d51f8e54e4973c1ab07ea0f9c3d9859313a22004973499d933a2752b0ad0350c4526761fa899caba7574c20e822d07c9584e12d824d1f2616cab08c24d04b600bab04c7d504fe1a1424d86e2aa8f12a4373545d8fae415a4eac86913aa5174aa39607901e3392aa3c81128bb27547e388692067339c5dec81519f527561fa89d50f9e408ca2e8bbd178a57f4815955f0326192cb03954728ae19d44078cd9012a2e0c5e8858d0696) (q (ReplayFast.packedGroup 6 0x5a062ae9680af231f3c3348808af1f15742aa91f69db307fc76c578d8f9a1d9c36f578babaa547abc4c5992c953e6e3798f9aa77f1ec488c85310e9a4bba123c0d305fe089401b82cd065e4efc123578781a61e1cb96574bae96426a575c6f715d55e162c897838fae05742f157818f6618f43fd577f8fea1fe417b5669807e59a2bbec591247140be80c858b205d4c3e2c7930eaef71d2415c83e907ca1ea4082926b0e815de640c8574a2730b4c06790b5115244e2bbbc0f901fa18d2bbac3852ee15dce18f96888bdf334c54d85ef19695dc61868270aae31e8cab8576f8d625c82850d0a1214d5db63e993e32dee00ba7e7c5471f9d5dae066806aaed31dd42ae8808aecf0c7c16457658a9a12c2bb1c27f05395d86b3f8808910300ec169888126cd5d7e01b8068aebb1a2c3a1575b805204eabacc03301115d5e079814caeab4ba416057538aaa4de2ba8c619036d5d3e16782ff065d5d363519702ae9743741975749899a501aba3c4450a7e123aba2c03300d15d0e05c80c50b015d06081816cae7f152c9144e5b8976396ab99c01d2e655cf61a883d6ae7707fc0da5739840605aab9bc69d2e05224e11282cd11255cd66fe8df7227637eab99c02b08fd5cc67008df31bea37e446c8dfaae5f00b4015836521e55cb617f8334ae571aa4111826c9c27384c1c28e18ae5303840fa821c8e0f19ec38386a6acb703fcb2d4c8b8082322ab93c04102815c96070821cae47154c22884b2ae43484c247971f80225c7600b8f8aae3718e431a9719889656d2b5ec7452d795bb633d96ecae2f15243b2571587f23d22b89d37f05355c4627e920c973b03dc0b44b4b840205aa4ffc3ef083627fc87f8440966f2d2c5ce83bf166d2d2e1dc83b516955c3e089931aae1b18f4a0d570b82620dfab84c3a707560a8c20f83452369267e069899f00d55c1e1a583b529e95c16028912104cd5c0e0288266ae0358cc017811d06f15bfe268829eadfb01e4ad756fb84ba19ecb7cc3770fee1a9ab7bc685094e1b8a934c7d106a649a41fb91bb209e108c91b804d1f920ea2b7ac7a70c6a18e422c95b4ade7155428356f18f561e942f04f198f6a3c6249cc655033e21b449c56ef87ee46eab76c70b0d4d5bae1fb825d23755ba62ce85e2adcf50bc38a939f1f220a72831c0d70a76418ab72c051295d5b8e32f9630a07340e43104f7f8a8214ec2a48f7eadc3186c76156df8d6a1abc7aa542586025092b6ecbe107622e52b6dcbdd18760ec45c756d9a3f615342ee56d783e606d2887c0d7221d43a602990e8adab1b348db56d381ae0ccc2b8890f115d5b461c49102ad9f07bc2dd9650ad9b039402d820522255b2e228900525321a0c25956c986360322b63c53f088a1232b62c4cd230d08ee16282c104761ceab61c0ff24d55b0621d87faa2df07bc8b752238e8a1c5c91156bf8e921c5c33e82590d4d5af633e873ca81f18f4a0748f1922623c2b5dd0c3260249bab5cc40325fd5ade069806aad6b1c649cf56b385960222b58c83300d15abe38886e0ad5b064c7ff4eaf8f4a1e8c0d5923b07ea3abab55c3f507cd40262a3822320115a964fa88112d495aa639b8508a03f191480f56a7887a0a8ab52c7c5141727d440a8a0aa5bf0d344124dd99ba21ad46ec51df806e4b7c8ef56a381360bea910c3f32441489691282b92a6548963a49224acaf0c7c9749386a8f30fe4a3c538b8a724e2a940c305250148260f49208a1af0e2486b44f58c7e13d2501c6451405582638896089faf08147eb537187e64dc29b3c0cf26cd4a3e06d928e835319040d442518e9a09421f8c3f12cad48fe07b923e8c9f015432754138b7e504a98cc0832631422e02a908aad430c641a35167860e459ab4fc38528214dd6181884d115a4dd2804c6b520124e02b4ec88b1066019c003826ca5b301fc96c569b86860cec0645699808201eab4bc3fd04aa0ddab4ac7cd0ee6201ab49d52926795a4608990c2ad1f0ff43fd568d809e11f2b45c35906f15a2607490bcad0f415481390c2ad0b201c18f89cb07d204140db503d8b1a043c2d4903d20a95a0eb3f880710121104b40c319258d59fe2138425019159f62a88804acf701e4b3cc15d03214e561af835d0faa4e5499e5677a7e639dc6ee81711d51427639e877f0dcd3b9679c8ee51c8e427477f567582c259ce2f196490bc159c60b083aa9747150430d84ec969f5754b1b4b3d967a2e8c5a7566f82aa0eaa5d1c3b517452cf61df83b9167959b63d187a5021159ae3ea827f2a9d59a606c809caccf52bc31c545b869a516a0cec0cf0339560e4f29582966b2d645ff83b10d0128de353867f08f90ede1db8a3716692e7e5cf8b4caccb1ea43d083a88daf1b5c3d64eb18b1a16aa5d6c30710391a065d68eb084a31a0412886a6acc7521c164564183e606f2ae1c04f0281526601781a72b254a1e3eb95c284cb0994b204f1986a64a1a76bcee71c920b44793478d8f1a1c924c7c8bb131e1f924c2c7d3130938be78c8ed705a638ba78dd49905813b7e7928f39059e391a76cc20507cd38ee76c8f1b1c760b4476f4ed99db20b341698e329db338a41678ed8aa9357549a841a983525522b0bc31305894d462cc9350aa97585caa5566186260c6439e565f86260b02b2ec2ab07a9596e0fd8166acb308b4163565786aa0de29f9d3f302fa) (ReplayFast.packedGroup 6 0x2de25d0c7af0f662e8464e8ab782222adcc064ba188aa056c3d883c117425f046d44ba1877e0dac0ad87b314762e8421e880f183d2e863cc879f074e0a1c6a94ab78f5e2a1410797ec94770ed41df8bbb1742044c1078ab6937b0ed451d445582b60a6414a828f08a926c63d987b5137a266408889b088ab039c6d08d631a2a354c0be80d521360dac416882f210221fcb4f92d11b260b2c21e8454ac9f593c4025819837e4812c0bc49d0bc56036c068cc8b02b18c47e8581381aa034c6be581181de053ac07c22304dd603640c8c20b00f146c9a2869693c31e4c1b6415b82b65ffc4f08111300e17fcbcc58078f5e601c40a8aa0b01701b4c04d10b2d8d601e3d78a90a7ef035c19749e18f5e1ed49fb8b850c0e2782bffc7b30f5e52a288dc67320e341c434849e18f6a1ebc51a8681901e28ca0add7f1041e269410987f302b6031c19e967f0881056e0ad80790d02042cbf8820f0322084c4d281f501921e643ce89e10cce17725acc079042606440fa87f313ce43f4064832108811a060ad97f1041e269434089e193c2203cbf64681821601e410981910f32175c24e976082b7056c3408b5900e25f825acc10b0f5e1ecc3da819116b226ec2eb911b1b1e0dac6ab94b180a25f8288dc7af0f621e64bff871a8d03056c3d887990f5e1ecc3ce86811b1e361c38d86a9300e446c68691ff137636247e285dc8d03601c34097f10f621e6c3cc87f30f5e1ecc3da879d041e446c4d2821316b226ec1b585dd1f8a25c438d86a9301211048cd94b1051634146a691ff1aa16026b40828f29611a06bf8810b0f5e1ecc3da9807041e2b2c5ac89bb076a59e434058078f321ebc3d9879d031a178c4dd5805861e0c046c1580384466006180826cafff1b14402511b82b61ec43d787b30062001c01a8039007a345c6808d050e3611ec8a3925f05160a54354852b1a1e34446838d0b1a2614fc18084b72236124abfed10b00d93efe7df96c6aff7149424140d989c20364bfcc52b24155fde0898b64a40b0344b63851324095fd63d887af0f6a2e2c0898aeeafe707b4b2856dd8f5e1ed4b6e57f18f5e5282bf6c7af0f6a5fb256ec7b10f6a2b745ba4b9f8a2645624d2d7cb13492d365cf8b4d17860ec460d4acb8f5e1ecc3da8c4d16c6044c56557ef84f60e9abf6cb7b0f5e1ecc64e811315c15ef657481131955056e0ad97bcafd7011489f57e18f621ecc89f57bd8f5e1f74bde8c73102a317abdec7dd15e61ec43d785fd19ce1ebc37c8cf095e71ec43d787b3196232e437c8c4c840f1ec43d78a9715421be452f415b840e1ba43d887af0f6a056c57997c52fd25f84bde57e98f621ebc3d997d6afcf1e643ce81f903ea1782be2c7b1297a181cbe28a932fcb1bc454a57e3994a183453957e1afa62e2c3758b94afbf19a42f057dd8f5e1ecc3da8b7114f2043456c57db8bfe181c5464ab595b2044455a57c5a97a1bdc37697c4afb317fc3038a8eafaf32c465c86eb19695f4e3d887af2f7a044455086eb152d5f3e50c8ad90c022ba2be2c60715315f0e0b2802905092bcebe587b10f361e643d9879d09421b7437185e30bba09fc19182030aba059400e802b019201dc27094970905056e10386e90f361e640ad8af3094209f43714af38f5e5f143ee97c315e6083c61d881719f95f1608582072cf61ebc3ee97cf0dd65f14be98be0afab20645d557d3af9e1bac3d78af52f9e1bac3d787b5172a01e4107815b2f9e1bacbe8c7992fa65f441918321100d5f463d797d11ab95f4e37487af04d21abc15183191b225f461d88c40af9f1ec43d787b30f6a32c45c581132f922bbabe6c817186d5f263d7958aaf8f051c0c8415b8dd2081c03c89e70fba056aa5ec7b10f6652f437886f7195952f63d887b3195f32bc3768cb293cf1e643ce849d0bba153c270415b840e5f2c3d887af0f661ed40ad8cb11716044ca488aee82b7081cbe5815b13ce1284be449e780f25f2c374879b0f321ebc3ce85dd09c2153ca4894bd2f8d056e10397cb13ce056abe5c7990f3a017403085e282b7056c2ad97c98f5e5244be3d3d52f8b1ebc3d987b52f861bac65c811317295f0e3d787b30f6a32d40898b8e82b701e437487990f3a178c270815b2d114f5657986eb15e9279e03c82070dd21e6c3cc879d27aa1284ad791fb0bb9081e37487b10f361e643d787b30f6a1f745bd8c9d199e279c0888113150a2b84be18079040e335c3758cd32f8a524424f84e12d121b72be2c79b0f3209f43b986deaf871ebc3d88ccf18a61be466b4add82262b72be0ca7d0dee2a0abdfc11115415ef63d787b5153604445c74b778aba177206cc0df01b2138256fc7b30f6a2b7c5bb8113192d27863d787b31f2a335a4d9c7b30f6a2b6c5b98113192526963d987b513c2269408989b2af771f541d749c998b6272467757b9869a5ede15583d8af6b1d24341873caf674d2cb4092a2af633c0c755838d1e995ebe0fc81f32af122861f189a911415eb6102866aa3a71ecc20091d288af115c316850eaf5758a401757a98f660e9c1d582012c7a4b6c0b34f4987f2108c7a457a7883a1102bd2d20d281a18ca760c7531d815e8e15a8ffcaf431d9c36e5177803e45dabcfc71105415e6e547880f2f355e763b392a2af3750bc5485799901e2a3abcbc2592f2b1d34353579381c2085a5a7cb4f005d))) (q (ReplayFast.packedGroup 6 0x50a2632c7d5177709fc37187a9074d2e961f783e89743232c7ff4b79932644249a94b779b66372c1698dd296c71f3434197a096b3166431d4b4d8e9648d259cc7a10f4a5be2579d263238e14ca56ec02d00560d92565c58f09d257a44b18722956f047c0ab8190955b0fdc9a04a518056167c906973b0c6528ee1f98a3b056a55ca51dc02f0366564a51cc2b907e64dc4515c2f901ba026a4f3c65f22a1212e3888fda8f0b20444078bd088ab345c6328da285b3199cb3f420785b2579434a401b82b61ebc3da845500361e141038a27109628d40be8da10fe65f9c68a80e12e4a279c220484b8036081c22a815b10961e12514c81515212846548856b14d5279e3cc879d1421212e4f38a270f321fcc3ce884b088207dc1088da1142335fcbe58a2b0f022ddc06449e78f5e5f7408881131431212e51388170f5e1ecc52881111835081e3c28207003611540ad810b0f5e1ecc51c884b1972044c57a820f18825b74b3d8a109097056c22a801b040e1e1451c836b0f3e1fcc3d78da11afe5f9cbe58d530f0236ac42589e7145211049228d9317560e141458d6293cf1ebc3d9820d0426306c0898ac690971e14be597e702b6115400d8a3902161ebc21a83b113ce212c5148113041a0384b3c8abc9457031c0618da11afe1e045154a398f5e1ed4ac44a29864a466c064855b1675279e6bf84371b25212e0b7836b0f0a081c00d84550f321e7c3d787b30f6a306c5a683b120ae0574145829113cd1e1600d87af0f661ed43c2420780361ebc3d987b5040e1e1664e8ab716f5081e22a801b02b6042c3d787b5040e212c51487852b5e36846bf97cb03221e1c0ae82a505462e5467e8be127f22d64be847859452006c22a87b10f5e1ecc3da8a270f0a35f4685803502fa28d454b8a790dd65f4c8ff84a11af128a60ad8da100f2006c22a815b144e1e1c6bf4a278f5e1ecc3da8b952f7e32e2425c15b1b51081e22a801b02b636a4425820706d61e643ce8a27031a178c6a980432fc1289e1b58a271472131c5148d509473081c3d887af18e6319c5659419041e0a8c13f8c0b07624752514c4c7098252c46ca4a278f5e344c6858d050f0e31cc25c94b11a1d081e1b58a27040e04445794a278f5e368c6ab8a251a2e05f44d88a5e944b038495d49b1897635c2425c7b10f5e1ed45c58b63172a1be46d4401b9096006c40987b5136128463d887af0e3636846bf80d715b9279e68298131a0a53bc69c484b9096006c08583b5077e203c4f38c1f2cf62ea24f3c80f077e006c3d889e7186a1bec60449e7901e0efc00d8a1113ce307a508c3bf076a2ea24f3c9e7109526ce25d8d4c9097006c3da884b07820f0c4d8c80f16a9269613486ba90971ed44258813144d212e1df880f149d006e22a815b134a212c00d8b790fe611040fb8425144a26c4508821114761d4c4d94a2587760ed43da8a29146628b42b68da094231ecc3da8a1107822ab459c4a118f661ed45128a39022628425bcc7f308aa26da5bbcdab0ab62dda5adc4f70e75279e3cc879f20ae056c5ad8da88037212c4d2845502b61e643ce89e7031a178400d85e293cf11544f3815b086a36846bf8d1501ae4f445bad0dd25012d6e3d887af04fe1c6a00dc2130fe611040fb8559003628aa59dc7990f3a177200dc75304261fcc22081f71676006c51d4b3b8fe610942204adfa3e2178251dc799260e03224f3c84b0fe61154220815b13cd28aebe591431b55279e1098425136526f6373871a93671e643ce8dab100617842ee855b2245212e4d287f308aa11040fb815b1b4235fc4f380d702b61ec43cc879f0f5e1c6c35489b3137a0e0413f8d6307560c04138816721020074416884b27a234524dec15b0f6a05ac69f8173137a28aa4d9c0d702b61ecc3da820f13662b7451d8b790ada2d6a56ec6a90f321e7c1c0827f1ac60eac1808271031a420468a882d27a1279e22a815b1b521ec43cc879f0f66279c1e097c1041e28ec56e827f075606341514add95be52f43768adc93cf1ec43da8bbb16e926964f3820f04261fcc22a844103ee10d40ad8da11afe269459d80d70f321e7403c8d1527a220d445692811b560c948cd80c9093a177259dc9e7041e20444d949e788aa2cec5d083b513ce60325d0cba11677056c22a87f3088210d43da817302fa0f041dd8d3f1a2a03845d2842316752e9625a87990f3a60742ee84d709422e946d4581d80ba35fc6d087b52336175c6d58d970f024a045a288a9073a428c9648d6297431ed434049e78fe626de211844088ab056c22a8ba113ce26dac0dc6ed153160364078a40afdb155c31954efa7a203bca3ad075029d47563d887af176a2f6437c8be09ae352c46cc4c65897636624f3c36b1b5236846a989e7052634540be80d5098e4f44416908123aa0ed46d4829301ce1ec41438d63220635c41899475068e319421e97751b25475608587af1596297c107967918160ec45da49e786d6354c6d082932fce5f2c07389e7254243f46c98d63070a5f2c68a89e701aa4f4487f882d23aa35c24dbc45502b653bc4db4ba58f621ed45c3cba5170e1bc45c454ef8fbe36a24dbc15b08aa2e843d787b5172a1ebc3d887b5171626dc3cc879d1b5236843bc86f90dd636ac5b18b8f2d0253ba556c10f15592e865d084550f6a1ebc5bd87b116ea056c6d48bbb8dee) (q (ReplayFast.packedGroup 6 0x3814b9c983d0aae6114358848b1bf20c8c89180c91be607940fc81f71c1638043368fbb1bfa610c6ff88650fc605ec4958614b08b0384be0805b0a72124c2da85bf0b7237cc70581f5031a596c9af9681233637d41918dfd1c0207a46fc80d727115ce6c2084451c0a1ba4be08539090e383cbee86ad1bfa37fc3f19845092616d42df85b91be6382c0fa818d2e72059c7d3939f051a040c2d986e10bdd61166ff87790d5a23b44ae91e2b0835f04c208e0f0d5a4a0c3bc88ed12ba478c6ff584181c25f0429c983d091e123435885bf0b7237e46f98e0b064607d42ae935eb07b0384be0805b0a7223ac47690a31fd241b44859841308637f4c1e983eb087038402d83192d024a846ff80c92246382c70081f31be64a441c3916eb083428c48588ed20da23ac49e97c10a72157470585b90cda60fc6fe82931bee0a346fc86b1044609b405792ccb07f035c3c38574b07b19b470581f901920bf418f83231bf637e411386b104d960ee1668332ae5b10dcb9658398d5a1c7c97198358b7238229e6c0812799609614b8e0d304a0a5c706877b0d6a151c7048dff0fc61c0c4ac88e5210260d2c1bc6b50a8e428c85a9835891e60ce00b9380b0635f74706982d305f0a5c6d7582d81ae0c3cc15c4bb1f9d5cfe28e973eb04b12f47044973859a25cac0ec539232f5b347035003a32e607480151978ab2081402d877b0d5e0c04c128df503ce37cc07085d7031a4a6c8cb8dfb096a608ac12d8251bf6429c44788e10ebe1c7438f8e05305318c4802582381461abc853888f11c21d7438f98231c09609e3bd86af060208840078017000e089c6fd831d05860b2416583e1066637d445490a310624a0c0358e031b5e6094705854903d60faac12c0610ab20814070929a8ebb1dec35783010eb9400e3bd86af06020fac040807f001e37ec6fa900304da0f8418e82cb111e0b14470871d0ebd0fae18080571f1621349d690610442089c49f8df7059637ec3af89ad24f2407438e83dd07d5439635790d721c9608e0f280b1121a157c95791cd8aa601843bd86af06024a6c6fd90a7111e23843af871d0a3a52ea486c77b0d5e02c40f283011c0e5f7470180610aa6114448698211c02473494d8dfb214e223c48788e1221e1d7c288871d0a1160860f881e91c1618c46fa490d88a2154c3bd85e50a1e144438e8571231a24fc48651cd865209a48e657fb91c21d8a8e6c0e10dd20a8a86bc003001e4732367c6a903f2156403086d90d8a37e470683010ee647ec0648e0701c236bc2638be91c0a1b3c86b4be9810614dc42246cf8d8a383470380e11b5e131c36c8df903f2346c4018e0117d2126c25086cf0d520184bfd83812ee24204416806f00d605bc01881670206590a86bc55903f201843b980c901c236bc36c8df91fb6175c6f990d71bfd607606b80d31c0e36bc26a8fc4a6cb028c0f68df30bae596c0b7818d21ef01bc6d74be988921b646f98be92b6a4d9438e873710065cc25f4c6d91bf201843628e0d2d0237f418086a90a22147470380d70f0e200c70081ed00c21b646fc844b03f2155468d8e0117d237d431893650a1e60743b590f70192607e0708dae97d3380436c8df9089607e42aa8d1b0326607c2eb981d2ff656d439b8dfb2a3a0f445f4581f9be643dc079838d1b5e5dc402280e109a2222c255807b1fd216d40b7814cb03b461c3678061089611ac23384a12ff6590c081862d0b455fee0b6927302021b5287bcdf3256a43dabf3c5752fc319b470457ddafba4a043c083050d5a14e4bf0896d0ec55f863c086ad0972256c4098702afbb1ab418287810a722294be9c8f50ec55f2e6fe83050f0214e406b84bb2f963834be990fb91da20d487d9282afa71ab4be8c93f0ec55f2e18280d709763f3c6fc87810a720a2c6fb803700d620d441b88ad121e5de419a57c1896e3822bdfc2012f7e059400e8e09096e12fc25e8e071b5e500c70657bfadf206346d757a19b5e5be625f8e08adbb200c70755e5a702380a4b7c3110a7a12ac25685b50bae1aa47058e0903e21d8c966893d12dd577e2a68584ab1f1de43bd8e071bfa0c5c4be557780f6135c14e5247a48e3ffa1edc3db08024072361c53d01aa1e048d8806e8d7b1b0c35e5525899e5012a21d4431d1755dcac7860f0c1229ba70bc5910bc13846303860d1945305e61b8c2b0bfe305a57bd3f905492ac61f98ab0954b2a9416882cd1c2d2a9670882cf1d1528762ed87ac943757549294a0f941e286c55281111545286e086810f15ed283e50e8a0f0226286a0d2c641034953be00f809aa8f30764a3c54b180a2120a869c0cd21a551e60238142a46b012c3d887b3246950a60278142a46b112cbfd51218f621ecc00f9120a1cb0c3c42250c781aa13142ba90e500d13ff686385709a07050c6814ad580965f820d8c1b128452ac67fe81fd07c9285650a8ad502222ac28eac1ff0c5206e2884c105036941ee0cc903aa0af492c1fd813e9f4f148431397529e431644a924e6b84fe0a8a731c27f0541374e0438113039537362c585ed0b51372e2c6810f0b5136d63a694789b6739d47318e6b1cce035c449461f89d2577c30f4db18e9e3e9a6d5c7a50f521b726c9c0870a3535c633b81978b1e54020cac195032e41ea6b1cf211c812dde5bb8d631b620b346da4d63859e0b446e64d398f4a) (ReplayFast.packedGroup 6 0xa4ca0b8dfca3b7476c7045149852e37dc6ff969f216a22a444588dd1fd20a646fe8437070a0c34c248e0f229237ec18f9897018a07cc0fa983d30fa37d2c4bc31f01c2016cbb98e07308203228a4c2971bee0b3419780a30825450e070805b03ee452470198492286383a8a4c05b01c24d1c6fd82971bee0a646fe8307044609a40fb989704d6221c85492850e3a4524707871f1c0a498c22890050e16011492c8480b087500c2a9854d0ab214d402d80e103ee45247079843061e0a5c70280831c16381c19480d71bee088c13480e127de0634c4b8df304d641b49b558998d621abc70191491c1d625e0708df91bfe0e246f9818d27de0a72be8c0d71c0e0294065805b214e09c41368dfb044637dc6ff8385071238046f993472262153470798251c055ed618d8dfb01020c546fe83231c1e015417e80d70a7a1e0498b53a387a206824b7ce0f0f0214f406b86a905fa031c2da84a112de37cc02a81ed259e37e418d8dfb2fa24b92967c1ed00aa0e3496790a5216642d40098272a59f003400793a2a0031e0406b82fd06420c746fc8dfb306237dc8539001307525be253896ea0070bf418a83171bf23804113838d04e621849b64ad39c1e031c05d853d0a8e381c70184a10b0925ce2a18ad2817f1aa42da8df9044e38246f992cf1c020c943e981ef1c1602fc3d385cf0dcd02fe6f981ef1c16079c6fa80b10d5216d41138e09259e380418b8dfd064a383c3e980c7017e346c2f184a72f6a60a4702871f12e637dc7ee802f020a37947069003304613246d752cf85fa02ec0f6838d04e6222c7f48151259e05bc03d8daeaf6b1aa415380bf1a361c743b586832f6a25ccb5e87ad1bee58cc8ae58959be6624e1ce8e00b03f607c36c8e030d8e383435480cb017a00dc260806b240620b441a8e05216e039c4568dfd05fe0b3494283330e3a1e1c2258e070a3a1422c48c8031c15623e1ce816d2c770404b1d588d844a0c1c136588ba0e601aac44c2ff059a5d2c8a090cab10f5f2c6d7581d8b6a171cc0e50df83de07ac6f98df521be6216c298daea8df0c8468d8029020a51bc3d696370fa60a12a37c0ed005600a40a385b50642017c3688285070237fcc42814f1fd220cc87b880328dd43de0fe855b095a032425a8077019643dac42cdf302f63822c41c8e510b662041c0839d1be637fc0bb8150b1033e647c88e030d521b1c249987f89823832c3ed36d1be561ee2648907255e14ec336983eb0f3175c70551d587c221cc102831d1a3610cc400975525d20b243a48ff703a24752752cea51bfd61de38e82c8b0eb222c7f4987102a161ce187827130e30e246ff586f802a005c0a6886104d961ae47588ed1fd241b40a6801304d94cee02d80e301912b6e705815d30c623940b792af041a12ec704866d0b722b6c9c5848d1252111c99d8610a2171304247910b00dd619e04083092149618e0ac805d02de0e0429a818d1b5e3824c3598631c06151cc338e0f1bf20c8c064586382ba14d48b4805d02ba0634c388e071c1236bc053815902de0e04c318e0f0a8615247028e0b30de47ec1418df8b0c71aa4bb986d90d8a37ec6fc8e0d26c61324c315871814e02c429c85370a7614f47018e051c16383cb9196810d9e37f2c37c15d30de382cc3896c5ad8a380ac38c55f02b205bc1c0805d255e619c704586f8a8a380cc36c4cd1fb561ae0ae9869814e02c495780e70a7214dc29d853d1bfa380c7028e0b1c1e1b3cb915867814e02cc29a84bf0a8e383c064831f1bf6089cc32c26b30c741cc0375289a1e64a22c30c05f1a36426c0338df7006208ac879802eb0bf060c704585d886e37fac2dc7812db961661ce8df8b0af080c0b3585590063802c20c2230602035c2ae85571c163814041853900b25f04c2088ed214641b4852826b03de07ac1c08df321be37d2c20c4453082123c3588e0cb0a75f046fe80d7006e01ac41688e52f96383c2ae85571c163814c1a96c6b0a300dcb9c584b806e480ac0ec16d1be5541e8cd9506ad9b1514c0e8e0aa77b465c6fc817b2d9a612c17e80a5015e02cc17f8303060a05446fd8e011c1e3fa41198833213636bc9de8e07096e5b1c2498e050d521cdc142842928995b3647588ef1fd220dc0a78151000a028c0f681ef00ce38047058daf06420a44b668e0d309f3eec703584ba32e37e40bd984b1b5e034c25f909b105a216c0a78151002a02c4246584bb0960a442458e0cb09705ec70393bd0162151c2a281511c1e382c4318323303a237c7009417886e104a9dec04509b60a4470684bd2d8e1234702844327b5465e0bd830107124ef411193cf1c1e505c445888f21023fa4477882d029e054400a8005014607b40f7848d00ce380470597c11b5e0c948cb5849b092612c6f982991bfa613c0b78dff28064ef618285470d6a0e24138888b111e3fa447793bd029d613e07093eeb09b1c749428dfab0970384c22584981c24d7cc23cdf3308b06349f75843853237f2c20c4450a7e5b1c247906f1c1e1ad4a01c2911bf141be2da984126be37cc0fa906ea6bf16fc704506f81c206340b3965b02d64d7c00e8df507020c64192831f0646500c6fe8e011bf637e470380d7044e41bac20c55d306a382ac1ec0e100b6448c0648df303f2541ab9cc0d500d53eee704848b81c25f0402d853900b261040088017088a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d46f94151a71205446fc838d219e4212a08c2951bed433e431906d02a237e41c690cf1c1a0794372941101a637dc14a8dfca19f05446fc81f503e607dc6f98df51c020e349c49085219e218c7f4800720da20ccbe886a92ee141d683a806eaa9b0c3c8725417a5d20b22a09c6830e6e1b7a9eec51d0b0105460a880bf03ea4a4695a8daea0df131ca094151aa9a216c8378dff1c0207d40a89084a39b034cb66506faa9a216ca0b81e5040207f49ee8df32522380c8e6814d1c1e41bc8f757fd83ee38029eec1e5040207f41028df325224f74705554d905a5534b66c0bf1b5d476e18291daaa9b5534706828f051637f46fb957781a6426aaa6d54d1bfa0a1c6fb80372fa201b426081f51c0637cc36c91cd1c1d553606991e300dd505e13f80bf1b5e5534143828b1bfa38340699417105a01bc26396cca82f55341438dfd1bfe0e040f28ff903ee38041819416aa9b02fc6d7827f1bee00dcaa68dfd051e3834be8957710595f46033806d01aa5b362608e071f6a380aabbc38110b642160fa81f31be642146fa554d817e36bc01b838103ca034c033882d1ff207dc7008dff2a0f034c21b83032e96103416582cd1bf60f343bf5503851637daa09c53b21d1502e01b8df6a80721944778492a79f07fc40453bd927a23aa9c4c1f5256948662e38492a39b07dc05f91cd00fe07cc6fa51cd9b5e47348f5c1771bfd47366d78e01062207cc0fc8df51c1615248f580371bee0a1c8e680d31bf947ae0fc8e0b0a9207cc948831100aa079482f80d31bfa0a3c7068dff23d63fa4419806d23c7132470451db8ef60cd28e6c0f300fe0794137908aa32f16ec704518d80c2032494d82fd06420c5c6fd8df91bfa0204113989904da034c9c4888f30462384263918d1c0e1c7c8e68e04a2930c3c29a8762a2871ab426097fd0925441606a90e8a0df08cc6fd822b1bee009483786d9303e541c701506f8b6a00b47dd935f1c053eee2ad84b29f1b08040b648fd814a0bf407590fd12fa15442a58e031c1e3814356828d1b5e0a1cc258df68eb70a1c6fb46ff81ce448a28cc539006e131cb9c8837121e20d44ae882d11ea239406a8f8d1c1e1de435685710dfe43b428c88fd12c21d6c3b1830b24313e3629c8037098e5ce441b890f01aa15747058783220931b62af8291051e0a2c3638daf1bfe37dc01b8c6d1c0612ecb9c882d106a42dc7fc88ad30a60cc66d78e391bfa0c8c3ba871d250a37ec7c88381066237cc1ce8e01086e0c0c207832f079a0b2c3bf43319bfa0cc470445a380be0e6c3d690f302063e4c2d14c6d8d8e156c8db48d7851e37f2464c3230ab61dd23aec4d71c19122e14682911bfa5f747064151870e37ca05fc0bf051a37f41448df71bfe05447018fbb1c0241bc704818d1be60e1c198c5bf277905460a8818d20dd05460a88e0d017e016c070848b1c1607e42ac80c90646383c87e8dfd0ef60bf4b648dfb1be63eec70082890eba37fc6fb88c5086e0b344548330891702fc7dd8e011be607b42458e0f06220a343ae8dff1bfa230c1c3843711ad122e245886311921d7605f8fbb1c020544706828d1bfe37f41c384371c1205ec7f3448b817e3eec70080e100b60c8c2ad80c903e64a448ed826f870e37fa05fce090eba37e40a88e0d20de063403c8df31bfe0e243f180bf1c0e122c2618e030ab64f3c2248dfb26fa55347c6942f1bfa2ed413795bc817f0544706906f1bfe1f8c6fc818d1be60e2403c87ed017e380c35884bd0b7e31b45da8c531a72517205fc75d0aa241bc0c68df300f205bc0228df9279e3ed4a038dfb0d5216d47c690a730ea37f40f280bf12f91d766fc81511c1a016c68d8e0f0d5e0114704906f02de063403c8df31bfe0e243ae9873098612f44458e071c063fa47da94070a9a11243e9954b0b6a1e9c3d4814f01da502a3aec1511c1a38248378dff0fc637e40c68df3071205bc70786af0eba37dc1119383111e257ca0987031c061de47d68e06a0df382402281511c1a038403d8fb309a2381c2458e028ebb38240a88e0d1bf2383c357830f052637f46ff877b0fc61c0c4ac908111ea5dd413697d11c02609c38e875c9f1b089c18081511c1a038402d816f031a37cc6ff8389307a09ac064888b064a231c70084371fcd05460a88e0320de45247004151a806038426b82971bee09a48a18e01053237fc6fe83852d3e10dc4458fe9118e3e347079405004255dc0c68df302a238227c6c0e109ae0a5c6fb91431c0237fcb4f90b511520a646fe84372502577c70341519bfe38040a3817b03da0e941e48f8d02a1452614891491bf141be7048dff1f760a6414b8df91bee37f4c248e0f064a5b3483780e1232e611a7ddcdff064207dc070805b051a0a446fe8e0d23c603247018fbb0aa2613a7ddc05b1c1e3eec356877b1c0e47ec2a58e0b1c1238143f184bd0b725b1ca818702a3c7016c07081f7064203242a68e070ab6383c3bc85591c163824261866d09a231728a1c4d73086450a137c31703ee038c02d8293053237dc7068223313209bc950897d111e156c703895f1c1e1de48f15155896a4552c1ec2ff03ca07e40fb81f303ea382c7008df51be610dc1e883872522103446d909123b54f3e2ad80e100b64d1c18f8e010192448c18681e503f207cc6f98e0b071a4a448ed886311be41b49e78df71bfe) (q (ReplayFast.packedGroup 6 0xe0403f80ab0cae383ca8e8e070a72213446f840d086e37f4143828d2f8237dc6d7803721d110360f480ab005244d42068dfb079a1cd4bb3551d81fe37d40568381073a38045bc8e030cae383c9c3c02302a25a2232bc05903d201fc055802302a2151c42680b511be24f44118feb1c0e151c0f480ab0a96153c7028e0b0c36104c40c86569047151c2458daf2f9612ec14788230d5a38325bcc0ad073a04040818d1b07461eb40b0802b0da63eec2598559101902b608181010052346c14280ad1c061b5e36986db0f5902b668d8103020200a414283ed1c1e1aa407f8df50156121c05680bf1b5e2de436b81eb1c1615542a78e051c0e4e1cbe54b798a8e03b401490cf01a6381c6fe854b0a9e0a3c7028e0b1c1a111430d84c1091e60e44738dfb10da23dc9a988fd89e60f34c3b46d79a360fb405f8daf1c1e151c02c86a900fe629c36b40ad9a36040c0808029050a0fb4707802302a203240568daf0916039470340ad8046054406480cb1a36040c0808029050a0fb4707854700b21aa407f8df500fe02acc5380ad0daf208c82f84c1006e627a056c02302a203240f58e0b255e4b1cbe540ab8052346c17e80ab16f2383c47e8285015a37cc080810307d902b636b8e03015e03b405680bf1b5e47ac9af814ca8df4d7c0a940ad85fa008c0a880ad16f2383c01480ab11fa0a143b480c90d8e383435486d71c0602cc43288ef255e12e49af849291fb0d7c1c08b791c1e1b5c70180ad015602bc05280ed1a3623f46fe82ff060637ec7008735073a0e7c3d68df31bfe041c6fa96cd02ee052c8718fe9006e20cca05cdf700de0a2cc3f48fd82a20a1c146828f1bee36bc706989911fa381a5bcc6d71c0602ac05980a505fa00a43a98311060a38046fe8b791c0a11149c3839d1be637fc146828f1b5e38340bb86ad22154e1e7018285050e1aa4c24828f1bee36bcc258e0c96f30c146fe86d7015a02ac17e802916f20a141478b6296f302b41858dfb0e720c146fe83111c0202ac0528d1b07020d7c1ce839f0f5a37cc6ff81071bea0a1c1468df71b5e00dc0bb90e28daf02b40558d1b0dae381487b8e0f06222de470050f7805600a48f786d90e660d7c87b4b7980461b5c7028553060a4a846fe46d7815602bc05280ed0dae0e041af93871c020e745bc8df31bfe502c707830b060a37ec6fe92c11bee0a346d78177226f00dc89b814aa81737cc01586d91f761674a378108a70f0d7c05680ab0056346c18883091c1e37ec36c873521ef58dc7dd4b79ad9a0bf4011815116f2381c2a68feba55e03225bcc0af0dae02ac1ce8df3070203b46ff817702963fa441983f1073e0d7c27182fd0056008c5bc8e0f0db23eec87b900b0b3a17825bcc0ad01560074014875306160c144da8dfb1bfa0ae4c4b826728151b5e27180ad01560bf4015801d004600a468d828523de1a0c8fb86db136a1d0c3a38749058255ec3d68f93090502b605582fd01da008c0a880ad1c1e0c4418583051c0237ec6fe944d0b0e0f841e682db1bea37dc1478341051a38340648daf11fa00dc70384c70a325ce4701882d0ab2154c4358e0b26a63812368cb7902a502b605582fd01da00a405685510ab615742ab8e071c06382c70286d1050a0e04be086d71be6171c8b78b799fd65b1a36bc02901560bf436882851a3603fc08183a3073a3804b2b989a8da31dc4056c0ab05fa008c0148151019202b41648dfb05fe37f43ba981f0eb502b617e8023015600ac00e8d1b2af602b43ba83ed8da21b5a056c02b00460074abd83cd01560bf40768029020616840838df30a1e37d470280ad0d521b6470183ed16f262421f6d3850b0e0fb2056c28508524e1ca8e40ab804637e418683011c0237f49508df9061e383c2ab8e050ab6380c222855d1c160c1c6fd83011bfa0c3470080ad01560bf407680290eda0b0c16482db079a0f846fb8df504464d4c4378821006e5b32c56c7ff0e6a1eb2c54c8050f421cea96bc5570e664b5ac53ce09314b060c6ff51498d5e0c3c136888f11c24522842c753044200b401481511a361aa434398a507020d74a9b87d50502174c36f8df902ce0a64187827302de36bc840882d314e381c8679084b14f134c8bf58a580520544939816d1c0e12a4250954b81d61612939c6870d521d4c016802902a2346c86798a51be605b40b2927309521f4c250816f25d23f7411a954b1bf637dc6fc82991b5e62a4c4658a58d52629413c8df8b14b62940128151314e02040418dfb1c0a0c4c2a998ab81ce0322c54d081105a426ac53c30f0a7a433c1108f8ab14b00940f781ed1c1638042ac92a0b0b3015402b98591be5628e29e85471c0e62864be8e02b13f37dc1458e0cb13305441478e0d3132627607390fcb1370c246fd58998ab614647015897a19e01a4263987d851e3832c3ac53d06224292c39cdfb1c0220b484091a9a35237fa99dc319267542f618c90bcb0a71d4c24386e11bf21aa405f8daf1bfe12fc2a38183309e4e0ca08584f911e4204477882d091e0024036584985320a3437058479c1a14646fb583db07a610e1478df8b07b0a646d790cf02a21ad4707855d0632200c70080c930470c3402e8ea59be607b475257fd81020b348305415871a5054bb857d1a0da4d8a9c4c4c51c11433e06a96cc82a35b340a897fca10b426ca08415182a2) (ReplayFast.packedGroup 6 0x54468d80ad1bf20e3c06480cb0cae383c32d8e050e6a380c07486ff1bfa0e2c0f58e0b0bae12cc25584b5121a3f94706438b804605441c780c9255e195c70786ff1bfa1e0429e80cb071638040568df901fe37d403f83eb0e6a380c32b8e0f071e02b46fc86a90d5e21c68db8e0c8e6b195c707802302a20e3c06480ad1bf202ac39a465b8cae383c0118151071e03240568df90156196c7018735819602fc95786bfaf823f3c6d7465b8cae383c2a1802302a20e3c06480cb071638040568df902060404055802b1a36196c25984ab0d521f3425a87ad0d061afc706958f0ec625b485a86ff04da609c6fe465b8cae383c2a1802302a20e3c06480cb015a37e402b80ff1bea01fc08080ab0b6a402c70581eb0c3602d449e865a8caf008c0a8838f0192032c1c58e01015a37e402b80ff1bea01fc0818101015603b401580291a361ffc40187ad1c1607ac1c98e050a82186c05a884f210e24f447d93530cb60f342da8657059237ec9e686a90ee9195e38e868309e63eec2228e0287271cccb2b438f815a37e447e838f1bf6089c29a838b1c02015c07f8df500fe040c0a380ab01da054465e8e030ab2154c2ad8e0b0c76381470781eb0c36484438f884d109e3e2c39a882d10e2459483688fb0d5e440c32b8e0d24a21c545be839319c132f665e8e07015a37e447e838f1bf614d402b80ff1bea01fc0558fd91c1e15742ab8e0b1c0a07ac30d80b5127a423a7ecc2270a6a03fc6fa80ab27021ad444793cd11de07ac7ec8e0b088a15547024cbd91fa0e3c6fd8535017a0e2c70080ad1bf203fc6fa80ab0a9a44c42a78e031c1e382c35a81eb279923f61c58e01015a37e407f8df50206433c44b8e071c1e15342a7854b1c06382c31d8e050d6a186c05f8daf01a637f470485b930a632f40ab91dc871f14d40568df901fe37d4055838f03d6382c2ae85590a9e02fc7078e031c0e36bc35a97c110390e3e29a80ad1bf2015c07f8df500fe02ac05a884d214a213c843906d214623ec1c78e0f11fa154c2a58e031c0e1ad4c198fd8a17314843fd4fd98a6a5f0424748fd81fe37d403f80ab0a6a02b46fc8057016a421c42788fb071e383c85290a3017a0e2c70080ed003a00a4702873505920f349a98e0b0ab2153c7018e070d6a1114876848f1b5e12d4bdf815500f51cd67028e0f0a6a01fc0558057109e23ec85288312146213449f871d136a195c30d8e0b0ab2153c7018e070d6a11143af848f0ad213ba32bc5350056007427984f1088a1444701847f096a13446d798a700dd0e3e29a80ed0052156c2ae85571c06382c702861b26a6111447e438b815a37e402b80ff1bea01fc08080ab01da00a420181e90cae225c9c29087071614d42ad855d0aae213c7018e0b1c0a23ec30d9353088a0f448e384f287174e148438657112e03fc6fa8403015a37e408181010052346c1c586a90daa380c206838f1bf510360f480ab01da00ac11383d1279a429c0d0853f110e186470290a90a1e1c74158438f8ece10321c5d385210e195c44b80ff1bea07a420180ad1bf2040c08080ed005600a496b971707163814a8e840d1fb237ec30c93a2871700ac32b9717112e03fc6fa81e9015a37e402b810102064b5c9c288dd210e100c07680291a361cd42068dfb0ffa0f4483e92090f5a06841c7838b0ce218744b5887903951cd602b8d1b0e3a1ff43d6873521715c5e32b889701fe37d403f80ab03d202b46fc80570056040408192d7109e23ec9c29087080603b40148d1b1c165c5c702861b26a60f446fd840d0e6a1c743d684f3088a380c2ed8fbaae2f37d4a8e96578a1e142431f8634aa3b015c38e8737217342e46fd52d79a36547470585450a82380c7028a1d9f764b5c50e551d9a3658dc701951d0a7e3812b1bc5d71f754e1632b889701fe37d40f480ad1bf2015c03f8103020202ac01181511a3602d429a80c9270a382cb1b85390a6e380c70285d70daa5c8ab1bc65701fe37d40f4807f015602b46fc8057112e02d401181510a6a3faaa8ec77528031ccc9dec7fd0f594e1629d92ae912f008c0a880cb219e03242a88e068caf03fc6fa80ad1bf2008c0a88e0f0cae032c86780c91c0e15342a7854b1c06382c702861b306a225a8e3c71d081a37ea44bd2dd277a265232bce0f01fe37d40f480ad1bf2015c03f80ab112e2de405a90a5127a428c32b85b5238e380c35a971d0929471e2da80ff1bea07a4015802302a2175c7058e09132a4b3430c861b1c0e38148e394970bc9195e07f8df500fe02ac0f480ad1bf2015c5bc884d127e00ac9c28e0b0cae1ad43578e031c1a133c257465781565c5c38e8656a70b02b46fc80ff1bea01fc0f48b79005646e470186b522ff50046ff4b79820203fc2a485470a86382c7018e0520165c8a44bc7cd112d195e07f8df503d2100c0568df900ae040405580290cad225e3548e0f01fe37d40f48403015a37e402b8103020202ac0148d1b0f5a1a0c32bc40d1bf6089c1e8865705621c7c70293cd020203fc015802302a214d42a4853d0a8e14247058e071c06525c805917e8caf01fc05580ed112e42a484388470342151c2a186191c064014702440d85924e1416140ad815a0e741d1802302a2103406590cf0192381c2a8854f101910365bc8e0300b203fc6fa80ad073a38040f48dff0202040c68d83a30f5a))) (q (ReplayFast.packedGroup 6 0x9cc6fe91cd0056105425686a90956015c0558e09256a053c7f488332d3a37e436691751c1909ce1398e070056105425684ab0046054427580eb12fa42f456942738056105425686a90956015c05590cf1c1202fc6d78765029e4ad42628dfd10c63fa4367906d106637e4034800704e51d9601584150956382402b814f1fd24ad4262883310c1105602b84b5082a3fa441980bf1b5e1d946fc86cf1bfa4ad4430d1cd00dd115e02b80291a3614f429d8e0f1c1647bc87b835f3052115c08446cf82a2346c275831512fa628c3678e068ecb02fc6d784151fd220cc431906d096a02ac3af87651bfa029c2754765896a02ac36ac6d500d51d7eb5b86d5800e09aa20ac0571be600ac0a88d1b0eca38043af80b103ce37d405f8105020e36bc20a8df9029e12cc43086d51c0e4abc70784d3231a38320a7c0571be603b42da92b5029d21862758dfd015600ac68d84b30d521b541388e0f111e1e04bfd4415814610523afc0571be603b43af476580ae37cc07681ed0ebf052c327c0bf252113ae02b8df300aa02ac076802b0c9e0c6418a83170626383c6fc8e011bf607b404084eb214a433c703875f09a63834357936320da13544318daf256a479a3afc4ab095a16d43548b6b0da721849b1464f80460544c55441580ae37cc076802b1a3607bc0f38e0b1bea02fc8fe81051b5e1b5c25984ad0b6a12d495a947500dd10360a8840d1bfa10546fc864f31391b3e29b8e0f1c0a1b6487b87748caf015c1378df28c9f10346fe84151bf20c5402b8df303da020402a80ab005214d42ac85530ab602d44268e0b1c0a383c46e893f0e3e4dbc1c087650d520a1220ac0571be607b4040805501560e3432785350ab2156c05a8e0b1c1e23749b7440d80ae37cc0f68055015603b4015840d1bf20e3420a85350ab2156c9728e0b0d9e383a206c40d1bea041c08280571be607b402a80291a361b5c32b80c70a6a15642ad828525ca382c70783810d9f237c9b746579a3610346fa8105020e1b5c32b8e05010200ac01484b311f616d42a186cf1c1e0e048f74657881a37d4083810500ae37cc0158d1b0aa6195c6fc86d7096616d413786cf80ae37cc0f680ab01da43245b546578aa6193e02b8df303da02ac076802b071a105627588db082913ae84890b502a6458c9b1440d80ae37cc0f68403054e03b40c9865703421864369840d09d63814802871d2e6113ae07680571be607b432b81a10156020430c86d3081a37e41c6864f1c16089c01586cf096616d4859936d09d64312367c6a912e61b3c70746d38ab2154c705861b1c09103604080ab00ae37cc0f68055054e064c44980b51fd24b9449f802b0052103470788fb0d521b4c36692991c1a38143bd871f0ebd23ee02b8df303da02ac076802b096616d413790b2881b0c8c36c840c9127015c01580290a6a224c8f786d906be546c25948938a6a383c2a485431c163814b6592990f52402a32bc0571be607b40408055015621bc8438831212202d41c58df90cae0c8c707853d1c0e3ed41918e0f0a7a381c29a805700562b4c7d784ab1b5e12d43aed2b500dd195e29a80571be600ac011802902a2032420686d91c1e14f4957440d850a12cc1c085b526d90e2e43790b5044e02b61c6826a80af02ac076802b1a3603fc08081031bea01fc056838b0cae383c18c8325063e0c8c6fe8e011bf637e48e683d100ae10343ae8e032c6e382c50e8e0526a6150483f475d815a195c70783231bf20c94700831f1bf61d748d4488d870a37fa3aec0ad0cae383c1918df900ae03fc6fa83251c020c7c6fd83d1044e0c646fe91cd0716031c03f80ab01da00ac44390b5215221b485282b1034214fc38e875c881b02b432b8e0f064637e418f8dfb044e0c646fe91cd064a380406380ff1bea040c08080ab1a361aa436a8e03081a22341364657815a195c6fe8313062a37ec6fc8893110e23ec35490a691f7224c44380ad0cae37f418a8df9062637ec11395e5015a195c6fe80ff062e04043a980c7005612cc8059214912703fc6fa80ad0cae37f418b8e01062637ec1e883151bf2089c1c580c7015603b401590a910da0ac40d0871d0e3e1d7630c850f1c09195e4498e030cae37e405f8daf00a603fc6fa80ad0642380418d8dfb07a247341c580c7017601fc05580ed0056054413e8b790966213483e8157115a06fc3ae84350429224e32b8df9017e36bc02980ff1bea02b41908e01063637ec1e891cd071601fc0558547109a22b4c2e875da39a224c8ed989e8caf47341c580ad018e03fc6fa807f015600ac32b8e0b0a9223ec6d788fd1c06243435486af0eba12b2486d1cd279a37ec18e917f1c0123f68e686b5275a60946fb48fb8716015c07f8df500fe02ac85290a3109a41b40a888fb1c061ad49c08de9002e001c1c0849520be16d40b7816a91f70e2c07f8df500fe02ac05680c7020604040158d1b0e6a12d46f28845a3c6383239ac8452a9a196e35488708caf195c29e85472d8a381a32bd1cd2d9a0e2c02b80ff1bea01fc05590a5015a031c01586571c065be4c1b46578bae12cc25586a9096a21121c5c0ad018e02ec07f8df502060404055802b0046028c05881eb03d2382c700919b017e0c847078daf1bf20e2c701838fadf23f3a1c5c1511a3646342eb8e0d1fca12ca056c0ff1bea040c080802b0046) (q (ReplayFast.packedGroup 6 0x15c6f980ed0146433c8e68e071bfa105418c831302a6383c6fd885d11ee09cc6fa814f1c06186431889971c090fb602b8df3029e380c9af80bf1b5e0fb418a8dfd239a015c6f983211c0207b418d8dfb010202ac22b43ed8022382c1398df5020e041402b8df3015603b40148d1b034e1ce42458e0f07da1b6c14283812166195e0f698548917195c0088e0b091636bc0a78e0300465f2c143828f308e4b1a39cc14f1c06015c9af8df28917053c2458e028da71554c0a46578022382c0118405a3f6381a0d3c02302a2032c86780c90a9e381a008c2731bea192c32b8011070200a40d38df906420a1468d8107020a0fb49aa4011834e37e432b832100ae37cc0f7814f1c06171c1398df5020e041405580ed0052346c8b7886511de10148598081010600446fd8e05092a0f84354944d050a1ce41cf87ac880b053c70191cd112e10146fe88231c1d195e0d38df9029e380c01181511c02195c36980cb219e47347038dfd217a0c54707840510471ab4c3e46d39c02053c70180ed00ae37cc32b916f10ca23bc84881a71bf207bc2e382731bea041402a80ab005242ccc3380111bf6125418d86a9050a1f441d446cf8d523cd20d3c6cf1bfa053c70181a71c1e1ad4411814f1c06015c6f980ed06260c5c6fd8e01071a1b4c8b7482380ae37cc411814f1c06069c70786b500ae37cc0f785c701560e2a0d3c6cf1bfa015c6f981ef029e380c2e382731bea02ac07681510632225c36d88e9216605bc1c0838d1c0210f40738433034e085236dc2731bea00ac0148081010637ec36d8e048d9f1b3cb6648938e6e5d9a3b2c6b507151b3e8e680571be607bc0a78e030b8e09cc6fa80ab005600a41c586b51c1e1b3c04080831bf6381418f86db8aae1cdc16481b30a1d1b3e02b8df3015607bc0a78e030b8e115e07692b511d10e2e909971f092909ce13984571c1e008c0a88319112e62ac22b8e0f00ae37cc0f3807f029e380c02a80ab0a6a155c2ae8551109e38147058e0711de11142e397c1091909ce02b8df304e637e4c38838a881b1cdc287438b9bfa0e2c0a78e03004605442068dfd239a1d921c5d1cd08ae383c1398df900ae37cc0f3814f1c0602ac076802b018e0c9418f8e011bf60e341e8838b0eca068429f86191c0a1dbc287445784e637e402b8df303ce053c70180ab0d6a151c36d88931bfa4734367838d08ae3802449c6db029e380c1398df90d6a015c6f983131bf64d7c80146db829e380c1398df90d6a015c6f986db104761c420246db80ae37cc1398df930e21b3e0a78e030a8e015c6f981e7015601fc1398df90d6a37a2202c14f1c06015c6f980ed0046054406590cf0192381c2a7854b1c1647e47024273829e380c02b8df301da008c014815104e6101406590cf239a381c6fe831521fa42f488a82850a96383c7058381051e381470686ad23f1101620280571be61b3c1908e0104de1d92367c07f00ae37cc0f380ab04e610140a78e0301da00a414283810d9d10160a78e03004605442a385391c1e381c191968884e7064c20283210db6015c6f981e700fe053c70180550156208c7078273017e151c1458daf128637fc6fb882d02ee426a411c8231c0e101419093869047064c20283210db61aa402b8df303ce01fc0a78e0300aa02ac29c8823109e383c47786c71c1a12e490c98908db7053c02b91cd112e37f41478272880b101470686db239a235a36dc0571be638042028e0d0d8e383c32b814f1c06151c36d4765829e380c02b8df30db701fc0f380ed01561b3e9af90b2880b38040c9814f1c06015c01181510dd209cc1918405081b14d429c8fea880b015c0a781930dd209cc19188971be6079c03f8e0300aa02ac07680b51fd2195ca374273acda36ac36e87a70211053e0a782730cae3802139c0571be601542028d1b04e610346fc86cf1bea079c055807f0d9a383436c8e0f04fa1b6c354802302a2563c3b248458a9a381a3b2c8050ec6156447080c90196213a367c105020e1b5a22bc317063a37f46fd91cd2799103602b8df330e2053a202d6cd00ae4ad420280a7016214d413986a900ae37cc05580ed005601bc25a84ab0b6a05347f4969d1bf21b3442244058a6a053c02b8df3080a381c29b853d0a7638147078e0b08ae37e41c69854880b00ac29a80ed0162015c6f9882d10b605342da84ab029e134c7048e0d0b76382c20a8dfd30d220d4456882d2102029c29a8273029e008c0a880c90d9e37e436c83212d92383c7008dfb23b6101420646cf84e61aa40a780571be6008c0a8838d214e193e700929b1bf5105602b8df3004605443274273805609cc2568415099a381a327d19d01d6380487e838d1bf110560158273095a053c1c080571be6008c20a8e0b017e36bc95a864f016207b40f38e011bea4a846fe91d51bf6133c6d790cf096a38340378787106a20dc456890f2ef25e1a327c02b04e612cc02b80bf1b5e4ad486784ad096a16d46f980ed09d741d40a64415a19e015c6f981ef0a765b340158273095a12d425985b500ae37cc05580ed082a05344748fe900065ac220ac057256909ce02b8df3015603b429a85590aa615347058e051c0e07bc04190cf04e6193c474427380ae37cc2ac91971c15053e02b8df3015603b40a785350ab2154c2a68e0b1c0a381c0f78083219e465c859414fad9a) (ReplayFast.packedGroup 6 0x37ec1f092c1044637da4d0c4c11039101605f8daf0022054422b8405014a23b40b7906d232205924cdc0bf1b5e054401183191c0e032486785350ab6155c2ae8e031c0a382c876808311da428c8369203006e37dc1438df925a6429c7008dfb0eda4b044d683e107ba37b24a9c8110e051ce6c3c8df28e43112401746d58aae4cea2e2c1b51be9123e7018df90b8a37dc2478e0f305a5b322e2c30100b2433c29a801102a260c470785570aba38147058083088a5f042e29721109a250c85286b120da20b48518e0d091a60741c086d5305d1716008815103de37cc05f98351b5e5b1c47688ef20da20dc03786d502de1ce2247c329308262121e7c3291c1e155c702855d1c165f04222808304420164867853500220544134822b046637dc6fd82ff059a266cbfe884d214a32ec3c3889921464a14246848f0e4260742e285c10b8e254c6f983cf3125266e4ca90de932f37f43c391cd0ab6154c7078e05132e08ac1198df7255637ea4cbc5531c0a1564705855b1c1e47340088285132a5b344c9c4c7132526560f781f13129264e04183050a6a43a401884491fbd25ce4308e0b0a76433c1438df7006e23f42ad8e0f051e38342638779121b01ac41b890f2fcd21862ac88fd1c1213142ac805f00a605446fe84490966175c6f992b510c220c448680c911ae5b54706490da19e0c8418d83231c0237ec70781ed010261d247ec1513139235e46b8dfe91f70884c448dfa91af37f446b8833118e1ba403180bb016e004468d818315ee0e047f384371c020e7c1cb82a504ee4a2246bc0cb112f37fc0c1806e866312fc706828b1bee235c41688e5097e38341458df711ae20d4456882d1ff242dc2458063017a23ec44b83311bfd23ee25f8e0d051637dc46b882d216e5b1c702828f11c337dc05e80bb1bfa1dd4a0f984c91af00dc065806a912f0c8c02f85b91c1615749634889802205442da85bf1be60e740b64823860247340088151106242d4037875f02de4ad439cc38102c91c0622491cd307e15d470687812a4a383a36dc4bf1c0615348db46cba83e381235fcdfb259637d2245ce0d09b2122c70686bf0abe4aba35fcdff1bfa15440a88e090d7e0324704805b00ba01846d78191256a380c25f899a8d7f473417e8325063e0c8c7008dfb1bf20e1421b9103216a4204454882d065e0b346fb82971b5e060c03784bf1c06195e2249524891737fc7048fc70916016c02e8daf03224ad43f089a08917054401140a580ba018c8e68dfd219e381c05380a5019605441f690bd12fa44542028e0f1c06382c47686ad20da60d48a18007006e09b46fb82871bf1115e8e68dfd219e381c0a8806307da25f47018df326be4ad46f991cd1bfa433c703815100c60fb44be8e030982029c05180a508ae382c88a805f1bf21ac4c37986b091d115e95a8df3239a37f48678e0702a2018c1f6897d1c0613040538457080a486402f86b11bf1115e26088eb11de3fa441b93df000a01b21f6cdaf239a37f4053801102a20c6418a83131c1e37e46fd86af214e223c47783ed1c061304964984f0b6a05bc0b392b487db36bc8e68dfd062e38041f683c71bfd1056008815102ce05942da85d70702382c9b7899511120f3430c814e87db37cc95a91cd1bfa0c546fc83171c020e3418c8e0f0d5e0c4c6fd90a7210220b44458fe9219e381c0519415029616d4002806d096a501a1e3cdaf0dd20fb41508df9070a47346fe90cf1c0e029c065815100ba42f470786af2eea222c4479081118e23bc4af882d080a0ce470481830fc6132403683c70e02613c01883670d1e380c13390851f6910160a880cb219e381c8e68dfd217a383c4be80c91c06152c02b84451c090fb68e68dfd219e381c065815100be0c54143828d21fa42f44be8df71b5e152c7078e03006e3814260844500ae23bc41b985f00d909ce0298f9127f237ec6fb8081061200dc82f4153886e476a055d0b702a602ac6fd41538a86235c11983210106004419491cd02a60a2c7c8839d30b237cc4a181e71bea4b2c1f0927907b60b240d3c74905f5054e190805f11ca054468d86a90d9a1b043658e03088a125424785b5311e37cc4c98e0b2f821012055c71f0156235a0a7c1bd1be902ae942950280af1304941402381d642f2008cd1b0056053c70182731bea041408380110a6a151c2a2853f1c1e382c70286312802143a008c02302a20044705815307da383c2ae80c9255e053c70197c107da383c0088e0b017e36bc02b8df30156015439c8153034e1b6c32b884887db054c0088e0b004609cc6fa84151bfa449c703814f1c060fb46fc81a7015602fc35f4415829e380c1f68df90022382c0a98023017e47ec6d7982d1c0d054e39c83ed1bf2053c70180571be602ac22b81530916383c35a92cf1c020c5c18e8dfd1bf640048538e07111e23bc96e8fb11c09054e063873907da37e40088e0b029e380c02b8df301da028c86791cd1c0e37f420a83190626054c7078dfb10c61ad4be8448b8e720fb46fc80571be602ac0768325063e38046fd81ed071a443222bc73907da37e40088e0b04e637d402b8df3015603b43188e050106115c2458e0f064a38040f690f48917115c1398df50022382c3188e050c321ce41f68df9029e380c02b8df301561ad496792e31c021c7c18e8dfa88af031c39c80111c16)))) (q (q (ReplayFast.packedGroup 6 0x473405f8daf00ae38342458e0f060a02ac87480372a0502ae05f8daf002205444ca81f103de38046f980ab02ca20b40b7806e80af111401291cd017e36bc0a880c90aa2383c356877b21f6015c456895d11de476c38188371bfe0f0c03740a580be00948e68329017e36bc0298151018238343c384c7019214d405289971c065f7470783cf0aba155c1428e0b1c0a0e044ca808305ea37cc1ce8dff26ea380217ac5c70da25b1c00288ef106e0da2052c0bf1b5e383401291cd0022054417a8e030db215642a984a91c1e382c702827f04f205b4052899285eb1aa405f8daf098e00943c391cd02a25f7470785570ed2381487688ed11de22b441b806f02de087421a9787066e37ec1658586818303047018025065202fc6d797cb18da383a07ac2ff3075030601291cd017e36bc366828b10c237dc70580370a76030470787810fc503060a882f4814b07bc6f940258182381c6fe802500c203d40528e0d02a20a541478df71bf210544169081311a4e0c6fd8e0f0ab643fa20ac0bf1b5e00dc9c49738818337f4012806101ea029470680bf1b5e0544245854d09a6383c87f8dfb06160a3c6fc8227052a09b46ff8df7210200dc4168fc51c12060c03693550db500960528e0d30860294706802501821054702845789b24f7220ace03014a00942458e0f1c1a111420290092821101605f97a087db5be440e40258182380c07a80bf1b5e054470390cf0976009470284051bf643fc87e8df907da01746f980bf1b5e1054413830d108910560f68844880b00947028e031c0e0294706984301ea02fc6d790a121d900967018e070a7202fc6d784bb219e030407a815121fa37e401283ed175a37ea1f6c0f5017e36bc0a8831321fe0d1c02e82db1be637fc6fb838907d90096060815121fa37e470190cf01ea02fc6d784051c1e0c640648025082a37ec39b82c9083a608c70044158a7202fc6d784bb219e2eb2202c30f0809030670180f5014a0302202c0bf1b5e433cc1542dd850e0be2060c0c70182383405f8daf02a20a541478df71bf200dc16e8e0f2706223c84088ef105a0da470391150a96382c702983525b90da625d973885bb02fc6d7803700220544245855d1c0e382c86791ff097660741c083ec81eb029470680bf1b5e00440a884051bf20a546ff8df7006e105432d8e030d6a1adc35988fd1c1e122cb508e070596433c25d8539307a115cb9c8e0b105a20bc472908111c621fcb4f92d11c020da416e85571c0a020c22296c723be17042e3981d10a21e5c1c0896501ea440c44142dd8d6a383c18c86a902a2346c3ba871d0e92459c3fd82dd1bf5196e354865b1f6a381a32dc415017e36bc0528e0d052a37dc01b84051bf21aa432d85350ab2154c2ad8e0b1c0a383c18784cf089212bc32e93890106433c05f8daf0022054468d90e903de07ac0f88df31bea38042ed85d32fc206f41ef85b322b21eb4288869908f5196e052865a882b029470682951bee37fc2028df902a21d6c19e84151c0e23f470191bd219e14d42ac85531c163814041843d1c024b4c85a969e91fb02942028df9067a105470380bf1b5e383414a8df7006e37fc25d9739105a4204b4f8845887a38023adc7f90fea02fc6d780a51c1a0a546fb80371bfe10146fc875b018e14d420a8e07219e0d1c16582f9054e211470186b50d6e1acc25d983d1c1e5ce422b8e0b0aae20b44178e0511ca238c43f8083088a5b1c96891df0b82171c1b488510f2e259407a8883abce186c27948459c0e433c29a80bf1b5e15642ad8e0b1c1e382401b877d0a311f8e28c8e088eb7029470686a90eb646dc701475b8eb6381c3fc87f5017e36bc0528e0d052a37dc01b84051bf21aa40a886b5097660f470797391c165a8441682f911ca43fca0f805d1c0a37cc2e396c68eb710146fc80a51c1a122c70785850d6a134c7014519898a19b48d8973888af088c01b97390492220c41a441582a2122c70786b531411016c3e80a5817e36bc0a880a50d5210146fc805f11fa0a1c6fb84151c061ab470780230a31105605f8daf12e62112202c0a502a21abc3588e0f1c060f1e18c82f4814b029402e805f1be637e41e3840530e226fa202c0a5078e1ba49cf8a051bfe1f8c70443c7814a018402f805d0dd234e4a7d83c687db603c01b988a878f029402f80bf1b5e37e402e8df31bfe05dc1c48191133102964cd8e0f0dd202fc6d78151014a0f1c6fc86e1080a43fc0648dfb07da0c5c8538e011116420446e893d105a105405f91e31b5d0f1e052899b1c1e02fc6d7801102a243f41e38e0309821d6c703854b1c0a111402b88ef106e09fc1438df7006e28740368457121b05bc0b2475ba19e28743ad43c78a6a0c54008815112fa15642528e071c160f1c0188fdf050249ca1e3c0bf1b5e0c540a8897d1c0e131c3bc90cf1219029605f8daf02a226b46fc88fd062a0a1c6fb80a5143a380c4be89731c0d029605f8daf02a2115c052816f1bfe5f0c1ce83c71c01287605f8daf006e480c702854b0a33146470349ad9336383c05f8daf02a20c3c20290ff019237ec1f68317214e3804445908111ba24f441689ad1c06151c4d049ada2aa02fc6d7841580de05bc20a92b4880b0c3c05f8daf02a2031c29a84051342380c4be85590aa6381c7058e050ef2131c5f4914903d607c41138df51c02) (q (ReplayFast.packedGroup 6 0xc7c6fd80a503364f32052c14f0156380c030854d02a203241928e01063e37ec02b8df9071607c40f480a5096a382c6fa910320e64d920a7c0ab1c06053c0cdc6a91f69053e17a8e051c1e02ac701854d02a20184193838f07164a6c6fd871f00ae37e41138153004a0c0400890a7110e42a447b82b1079a160428884f10c32066c0a7438f85ea381404180ab1c0615340a98061004a015c6fc8301239a05441c793cd079e193a1c7c02500ae37e418091cd05ea381404180bf1b5e054c70780ab1c06153439a838f1c1a1aa436d8e08879f054c01280571bf20c0405f8daf239a014c00881511f1637a40038381071a417c4868df2871f0c9c17a8e051c1e02ac701854d02a6009402b8df9060202fc6d791cd00a605443bd86af231a4c641c5ce0103e23f1470543279c1e02ac7018153004a015c6fc8301017e36bc25a84d3104638344b6877b0d5e1d8a17ace0f02a602ac701802500ae37e418080bf1b5e473417a8e01064e5c8c93184b509a6383475290e50bae07c4705432780ae05440558e0300c2424c01283291c1e0bd41938e010a9a054c6fc8301017e36bc8e680110d520e2c25a84a109a6435c752816d0e6a1f54c10941320090e2e05595df1c050bd60558e030a9a054c05f8daf02a2463422b8e0c82a702ac70181531c0e0e2c7da415385ea382c01280571bf20c048e680bf1b5e054c7528e010156380c030853d2336383a1c5c1510156380c030838b1c1e150c702909315a661b21c5c2f51c16009402b8df90602473405f8daf02a63a9470080ab1c0601848cd42f5804a015c6fc8301239a02fc6d781531d4a38040558e0300c2054429d85490a82381c7078e05064a424a0a9c0ab1c06018405f8daf004a015c6fc801102a2346c0a9816502ce0e042e985d71c12382c29d85490a82381c7078e050916114484984c9063e37ec8819081105a5adc01895d52a3e3ed20a9c0ab1c06018405f8daf004a015c6fc91cd002205440b7986302da175c7048e0b0a7615242a08e071c1e38142459093099201bc898831f30e502ae0088151015602c40a982f50b6a059cc31816c8157015c6fc80ab1c0e0c6c0128301017e36bc8e683ec86371ad418d42f582a601741c5853f05ea38121c5c0ab1c0e009402b8df9060247341c5876506371ac42458e0e85eb02ac70380bf1b5e054484996f90156381c01280571bf20c0405f8daf239a3f3c707848b063e1ac46fd90a7111e4204477882d09220024b5b41538156381c01280571bf20c0405f8daf239a37cc0a986a905ea383c24584c113421514705935f30aa0e34bb8888b21023fa44168b6b000a5ada17ac0bf1b5e009402b8df9060247341c741539be6009402b8df9060202fc6d791cd00a6054c70786b50a8e1d944f88f8b1bd2250c003814927a5054e0558e07004a015c6fc8301017e36bc8e6848b0d6213046008e05283e37ec8539081105a1d72055c487004a015c6fc8301017e36bc8e68151305a123c25d85391c1e207435480ab1bf60c7c064805d1be6054c17a80830d950bd60298943214a43a4424882d216a001c037814904d5054e0f682f51c0102ae02b8df9017e36bc012982d1c1e121c24780ab1c020c940a982f5236a37ca17ac1ef31210a0e31481b682a7015c6fc8227010214e405f8daf0976009418091cd00a600440a88943214a212441690b50b6a01bc135816f0292054a055c0571bf2089c0408539017e36bc25d802506024734029801102a202ac4a190a5109220b485a85b500de09ac0b7838d02a7059c6f940ab8a7202fc6d784bb004a015c6fc8301239a00440a881ed1be60294135888f210220b4b5b806f001205bc0b385b523a1029602b888d1bf1015e0128329017e36bc02b83231c1e029470380ab2f96380a060c0bf02a636ba055c057018e5b5414180570646383c01280a51c0e0c84700831b1bf60bf48e680bf1b5e383426380c104fa37dc93180aa8507015c1918e0f004a0294703831b1bf602041908e0105fa017c8e680bf1b5e00440a884b5018237dc11582f51c06133c70683cf1c16218435484a1050605b46f981ed2f690f3e05f8daf002207c483780310e410bd619480bf310d054e1b4883530ba22b494040a580ae009405283231c1e054c3bd84d91c19054e17e83231c1e0c6c6fd83211c02054c8e683cf080e229417a440791ea1d821e7c3231c1e151c2668e0285eb5cb46ff40c18102014c01b82cd044a01ac4168835216e22b494290cb01ea0cbc20387571285029602b831b1bf60c8c7078025239a0294706877b018237dc85781538e3a1c7cb9f8e048183009402b80a51c1a02ac05f8daf064238041918e0f239a09f49318dff1c06054c26088ad21f502ae11580bf1b5e015c18d8dfb0646383c02f80111c0a1c7c028802f0892113c701874309821ab413e8c68814b015c18d8dfb064238041918e0f004a02ac70186cd24c6029470240ab80ae0c6c6fd8081064238041918e0f05fa00948e680bf1b5e014c2a380ab1c0a5cfc225851d1f621c74b5e847f304201444268df711324a12055c0570642380418d8dfb0646383c01280a5a39a0ca438f828b1bfe10dcb9a405780be05440528e072126381405580571c0502ae0528e0700be054488b4057814a381c02f815100ae444c7054057817e36bcb7c853f01060294703805f004a) (ReplayFast.packedGroup 6 0x1ba003c0a51bfa003c6f98025019602f405f8daf00a6250c852905f278e20b485a80070b6a01bc13684b509121aa42588e02802f003c6f98025019602fc6d7808100fe02a46fd8df527c241da009c0250156009406580bf1b5e014c0078df31c0207b406090a5216a42444a1882d017a015c6fc838d0dca37a43af80ad002e1aa4032801306d22dac70185b522d1015e02b800f1be638040f680bf1b5e054c01880371bee09be1158025017602dc05f8daf00220a14354802f295e1124702828b1c0630047064153801e37cc70081ed017e36bc0298025019603048f5905e8183009405b80110102020c6fd8e05018237dc11696e48183380405f8daf001e37cc8f580bf1b5e00340078df303da0094065826f226d015e70080571bf2030400880811bf608cc0418e05004a02dcb728df7001a0e040078df303da032c05f8daf256a44da060c00f1be607b405f8daf070202946fe885f1bfd015e0078df31c0207b401280cb017e36bc0a786e4801f00940738e09017e36bc00784c5002f0304703400f801e005c70185d71c16382405f8daf1bfa015c6fc882312160304703853b0cda1c02060c0e90049005e6fe80571bf20c0400785b5018220b44729081080a054c18d826d002e12420a9ce09001e16d4060882d11ca1014b638e051bfa015c6fc8301017e36bc01280cb1f9e383c84090b7017602dc00881511c0e14e4a12848d0d521adc3598009002e111c13588e107025b940b2822d042637fc6fd8383070a214470089651006459c705933f0a31030605f8daf004a032c70484bf112d015e0078025019602fc6d7801102a2015c0b287d7073637fc060882d30be6182060c2711c0602fc6d78dfd00ae00940608e0d0982054c46b8e0882a70544008827f02c903060a8801102ca0e6c00787d70b6a346c06086a90d82054c3d685d11c1503063748151002205941ce8e01051637dc70480bf1b5e00dc01283311c1e03049574271817e36bc6fe81510022015c0b28dff073a38041cd800f0fae0e0401280cb017a346c2e985d708a6382436b8e0b030612b44ca9861096a20b446b8ff91c1a541ca8140579bfa003c01280bb017e36bc68d815d00ae380c2e985db0bae382411a8e0b050a47bc35486cd1c1e38342a4830530f61decbe9405782de009406580bf1b5e015c416909b2815015e472800f02ba05bc6fe85b5017e36bc02b8e0b0a8a09c418282ff1c1e62046fd4271817e36bc6fe90b7004a032c05d815104e238040a986a915ee0a2c7c8828511f637da0a9c54511ca009405f8daf02a6124a138c54511ca009406580bb017e36bc02981f112861b3c1394057801e16d401280bb1a3617442ec8235255e5f0414285390d52124a007c025019602dc05f8daf0022054468d816d02ce05bc0528dfd001e37e41ce83a3073638046ff8303086e618441688351ff222b419780571bee089e115928880af0b2c21b83030702009405d82cd1bf608cc16083cd081d003e0528dfd00ae380c008815102da059cc31816f0702009406580bf1b5e014c1348301044e1ad418d8e0f1c0e12ec106806f104620b48408adb04d6003c40187d1214a3804a1c81e90b89089e0528dfd060202fc6d780571c0600440a8816d02ce618c01280cb103a054e25d92ae80af0094957802500ae02ae0738dfc80af015c70780bf1b5e3824262801102a205b40b3986302de0e0401280cb042637fc0378833106e231c48787010cda382c7fd92591006380421b83c90be617fc60840579c1202946fe830500ad0296073802480af02fc6d784c5002205440b6816730c605bc01280cb017a346c3c08dff00de20b441a88f5115a4a043e884370ec6380435483992919009605f8daf004a02ac70180a51c0e015c2ac855b1c16383c0a78e09098a19b4361414f817e629c6d74057817e36bc0a992b50156380c02b8df9029e054c6f981ed1c020544030929b1bf6089c41690812da237fa0a9c1530156380c01280571bf20c04008815102da059c1c0816f044e20b4840827105631aa48b4422782a602ac70180bf1b5e00948e6806f096a066e22484aa82a7029470380ab1c06018405f8daf004a015c6fc91cd02a2066c700929b1bf6054c35490a7210220b470498a522e5054e0cd8e01029e054c0558e0300c202fc6d78151044e37cc0f78e0b2336383c8c68870844f029470381530156380c02b8df9004a02fc6d785d71c12382c262866d1046242c380419b829e02ac70181ed03e21ce20a7c19b1bf6029470381530156380c030802500ae37e418080bf1b5e473402981510892053c85280831c0a154c94d80c91c020c7c70782270d5225bc86b84b51fb5089e0558e03010638142a980571bf246dc4f886af1c19053e0cd8dfb014a381c0558e0300c200940a8814f044e12b494d80c90956380418f896e844f053c0528e0702a602ac701802500ae37e48e6855b0aa6383c70287810106089c25786a9079e0fac70042278b6a009402b8df90602473405f8daf00a6054c0558e030aa63814041884f1282156470580a51c0e4b34704419b814a381c0a980ab1c06009402b8df9060202fc6d791cd00a602049e692e5214a1aa449f8449029e498c9be8e051c1e1c7c8c4414f817e36bc01280571bf212d441140a582a602ac7018061004a015c6fc8301239a05442a6814f0192))) (q (q (ReplayFast.packedGroup 6 0x2b5e502901a95a71c5cb494ab384f609fc3ba4aa584fe0e92537c4a10fa616442ee4a6d8c06423252bc74f245d29562a88024943b17ecab44a158ce64064502d2f9122d27c62c5810f26b127863a683f9067e533a0dac7ab06b60d740da966693a7044c0e249bf8d264c7c47a49ad9e52392c1678f3c934326845aa8b9507722d124d0c9a117520efc5f049a187620ed4620499b8aa216124ccc35b020a5b5a4cad09902c9203633289950c6e18cc0fe87a31019265e06486630eda264e4c989958fea62a24c9c6370c6647843d187a72abe523c406927b0e8525f64b980c90cca5d824b9c663235525be33081a492db1d9c8fb87430e921dfa49fc10106c924f649e85f714d924f649e85fb0c0e311249eca550bda295a498d441189e311c53785f919251f8e3f18aa51c292436073821c88a72b7422948fd8bc603dcb01465d8292197247dc2bf047923d61a6837091db1c549cf48e18536235e1908284914b0fdcaf683768e4713a44988722912f208c404488f86a65742446c74726e5222e20b835b2489222620e88232abd123e8f6873d0806123a441c3ef2f4d21ce32f93e490e3166491e4861848a251c45989e10d2502de05b87a72e21217e2f49018909b0d34b0248498ee22012422c6ed13a5209e3df891d12a24bb2411c4412d02201a030c0612b0d20760da81bb03fe18ca3f1c085154a3a241698e988f2f02141678e2e8ecb114c2554763803e00a409e4761817653e23afc029005a566c5a684808ebb013c8ca475b8e1e4e7a3abca150eae043c0898a308eaf29cc0868b6c8e73044c9e0473581c24d1a390c7cd10111c06026804903c51b960fb821b017610ca36dc2ab272d1b4607e94928d9f09ec20f95bc8d971c9497d83d48d870d4c78c8e8e8d8303e40f981b68d7f036c35bc0470135197608683b3030a31bc98d465b88a612ba327d5830c9d001e0038cf50b8a1bec37a8cf28b8b33d42e28cfa8c9f27945c2462980f2176e38882a48ba71d1c9d745c58d1e33d4add45c1805a0b04163831f27f9150e1f088728a832d0434945198e920ae41f982f88a1f02543f244d9882e536407f83a889a70ff4b19837c89930fdc1bf44a986a604b41bd44918b224934bc2812f023e129cbc5448f854e0f52245c341053d121e250845784fe5aba223c685094e1b7220ac04d00860642209c7f72375103e7a68f2707a23b32202c4a127250fb61fe825523750fae299844b0a1d0f6e2c397ba879f19a492a438f8056008409d438b8716043c0888ab287172b5c0868b6e85eb4fc417a86070c1a324a02fc05f0646536a198d7db2fc50c9e2aa92c4801f003c71e8e2b059a38d2192caf5021a2e5218dc7f708810bd69f88cc927e2180464e42b185623974753817d1b8d0ac61588dbf02ee39d2158c17302e2376a138c271152229e42f48a8484e759dc03282731cae05fc6e1427382f205d46dd427184e2580453742718bfe50fa137d2b30a1d09b63d187ab075109ae3d8915284c3021c7264233860a3ef2113c6830cfa1c6a0c0c07d05fe0b3c830417b869a0914bdc82ab13ae07041b8415382264e642d641518f6a5a3a0a7c3ff2459052e3a4873a81eb509cb8d40c18e920ae43a040bf805e1a2c15f80b789fa46b2056c26102720df2055c1f31e360fc407c953e812f1d3c04b40a98f521e841d340a58e9a0964b764065a7e605ec0c1818080af14ec0f88942804b0c94945401780b658b2009c525286500461c28412801f003c78e82d11dc1003e16982cf1db500361fb904e800f318495c941918e500163a391f68007000c01280e71bfa0c0c70082ff1bf60c1470783011bf202cc05780bf1b5e00147018007105a620c4448e08800f009495780bf1b5e039c6fe80051c0612ec0078df3019647ac037400580060c0c70082ff1bf60c1470783011bf202cc057800f1be6009406580bd017e36bc0088d1b0db23e641cb839f1bfe52340bb85b530c2620c4164003801e009406580bf1b5e000c957853b0a7a00147058e0f1bf23a94c2a4005800a380c05f8daf0a7614f47058e0f0db22182002c0250a724aba001c14f0006015c41a88ad001e37cc0f78e0b03ce37d400980071bf202946fe802500224abc0028397073e00346fb80171bf608cc1f092cb24f251341ed81a6802f0094065985b01e9003601280b70022346c1134005804a4abc0018057106a257441690b7001e37cc0f38df50026001c6fc80a51bfa032c05d80bf1b5e00440a8800d1bf600146fb93f9051637fc3548e0d0f0e131c3ef8702801b4b2c108927a800b0894c4440038026001c6fc8003014a37f40078df3004a032c05f8daf00a6417c0188005006e422c6fb838104dd000e0078df3004a032c05d80bf1b5e00440a88d1b0102020c03f80a9000600346fd8e051bea019c11983e1105a49e4a2681bd10b61d24315814b2d82460a003c00f1be6001c6fb8223002e20b4840987104d5005e0038df7017e36bc01b800f004a032c95a8066800f003c05f8daf256a004c0038057105a420442d800f1be6009400882111bfe5b448c986be800f02946fe8013001e37cc01280bf1b5e005c00381ef1c164abc02b882d21020194701982d2db90196012800f1be607bc70581e71bea02f405b80111a3647f40288449005e08847ee826d0baa0ac202bc025255e032c05f8daf2712) (ReplayFast.packedGroup 6 0x335c2f48cb8a0731d2434582b70e7913ae0bc84ea952b1de454a981b154140ae0f79062a0170fcc15c913ca0131dfc83483a6950317b454050058aae5aa2801c07f21cd40062dd8c1087bf07f41ef91089fd712eca124fcf819a3f3a7f3c0b9018a16127f2d0d50fc93f7e3d9915e9fb310747eac3ef07c93c867908fd4946728cc7694eb387123aca7c5c05b00825eaa74cc045090539a61ce88d698773dacb6f8f02984b05cc75e4c17800639a41678e6c942f1a24282874280e301c450b80e103ee109410d4a339eca3af479991451e29285e07081f700b6032402d8503132d1cd607081f7042d1cbe067913a86430e2c50b8113146501c607081f700b6064c3208735016e305c6128505019200941908071281e18d40d487a70f561cf43fb874910525674017818f2e4e45ac11e407183261cd461285050c5a30ec3d4879b0e5e1a2c32096c100b607dc0c987fb2e4a36fc0ed810900e200ba61dc19300b6038439a8641182e00940fb80c9016e1cf43fb8749105256740c784252e4930a65978b33184f1bac5964c258c8218dc31c87a710061d0a60bc5030c6e18e48cd87a70e851cd632080e100b61cd428186370c72466c3d387ab0b2616842cf85d30e761fdc3a488292b3a00bc0c79727045a323cb124c058072033c1678c04982708040b24c0581e207048c54c03900e5a044044bff87fa09541bf4be581020bfc8524bab8b6a560462f85f514bd2b1e27691012d8d208e9a5842310452b063d585950b2e58440a74a05ab022a14629860b199127963d287a90dbd23c69fa85328e47163c0cc8722899717ac80d88f109951d9637793a88e1f1d9437345ad8be2163c3269390846f10047c385ad25ea54ac7c384011d324bd42d68fd90e1e0ff41f983f90ff21fcc5028bf919b62b041de89e515221f5c11b8cab27fe044c56388cf122a16aa563c1991ffe2b16201880920aa192cae0887495831fe45608ac302163e2a561d68719b52b0666d81991e35281640c85ac8f93033c4744237846e392a2d6cfd90e1e3e1c74c840107f216b46118ac3186230b43e487e9182a16340898a0524c230aa502c6732ade301437789d3940a16aa2d6ce9907f210047ec870f1f0e274c6148ac1184e1fa46098ac5184a16b4ab78c028b5b19cc08985fd0dde28142d64ac593a63a641fc8f8718521f2493049d39f0e0fe44e988151881274e40a83f913a61fa460c49d39fb210041f983f9102a274c56288150226410c48d887d20aa2f8a4e9d2f51fb23e1c20083f905962f9456381991f323ffc2018bab0fae4bfcacf893510fa274a5d5c3f91f0e0b2c5f28fd908022b1c0cc85a51f323ffc2018bff0e1e30ec2c68bab0f821f3c97f935d0ce619dc60b96bf187d3f661fe83f928c60ff4a324fb58c0240f21f5c7f90fee0faa7d7c1ff03713e66469887b13a51c3e1fc870f29413e2e9268caa8e1f1c3c3f3498f931e430a79ec7cf0892382c2564e4baf0a3cf4bbe42379c9608da7c3c3f92c253d369b3909721113cf622496489e3b02141784237a49a11bc22e8f1d1bfe575411b945c9e6b5754017868b25b5396638493b69b7b36f40bc8e58828700ac01081429e5305840844f1dac5e4b6c09d8f1d2ba93c86b2493b49e3b1124bc24f1bad22409c4e94f198332163481c973c9d4b57547524ee180a21a8c8a34edb8496095c0174ecda02e50a2752c7d72106286a55ac1f72f2128669cc9042821f286455a810f021a2dc250cca791432044c51a4e9987e6100472e4325864a2a82747c35f26793a266788601197139763fc8ade9c9b133c3534adf8b32197ca0d87cf15bd303e147944d05e12cde14d8f9105e10ec659b8b65181e0ec45dc4e4bad4a4e9271ecf91050a0c8cb5e4e35a6020dc2707c5990cbe279cb8687cf1a7247c42f393490ece52ea706c7a50f3e1eaca0b4e0b8cce4ac2704c811101e331a703c1011f1938163d487a50f564ba4a2697670dbd380e40e86389c0320546484dff823e04bc0174b7d82aa5e2a4b6c68312d929560748a54911b22345be44d986be1362528c7b31e4113e627c8a509bfb033cba74dfb87e65dea6fcc0d300dd37de0fc821c9beb1c2cb7d4df38a7a443a5d7c029175d33860618ce0833b07a40ce44ed8a7e13b26f6c4c730a1196e3cd865a81d703ac4cd473580b61cd2223c7d3088d232636c88c8815b0ff40564c8b8316322a6f4c6832f1908c611897369bcb52f4bf44dc7819a5d126e1c0332ed536fe0c697289b771f4cb7b4daf82ea5b3a69cc63d24611afe0ec86be8d8307343604d1b83f6419206fc0df2ff133d6215968487eb0fd4a4c4cf386be58f25d7c01d175d338621295ce927b1ed4b224605927a181265ec3ef20550e461da839099770d74a9b49dd8e761d042ad89dc98df0fbcac94c6d81b6482a634c37f06f201443d280610bb93186266917c967b2cf4b0d8b7e989f036c9f54c47809a412a622c04f027530460f3975698030b3cbac42838a964f720eac1ff01f207541414be9863e1cdc90e4bad83e24c5a32dc7a10f52196a5c9c7112df92e4632f863d283a52ec91848f391e63e1a42fc67310be1bac5024b7d90d21d3c9b9462f8f561e8caaf862f1f3d2de60a48eb896db1f3c40494f10bba1094aee4b6ba2d213825a2c28104792d065a08b91207e2e4a5a0cb910f8a2e4a56dc3512081)) (q (ReplayFast.packedGroup 6 0x38c03d470f8f4e1eac387520f8b1628fa1bec76306f9482620e95652abd265e20e83ef132e480e3e78896a17b18bc85e4997883a0fbc1aa90fb1dc6508c647927f11060fc416d8415045a0c4c1058213023a1b0401782c30a0a265a0d8c41d0156220c0d891fd868a085a888c345222127d64078c5c81571074a118ee306aa220cb4b833d0155027e06e809e8b4727d42d150a193ea42824f9c9f513e547ee4fa9458a10727d484151f993ea5a0a2d0c9f50b41167e4fa859e939327d44e44b4f93ea2d3a857c9f5215d3cd64fa8f34988f27d46234ac193ea2b02601c9f518053b6e4fa8eda9bff27d46ff4c6f93ea31ba752c9f51d492df64fa8b7c93bb27d44ee4e8f93ea3a3a4cbc9f5132d06d64fa81b494ab27d452a497d93ea25f2444c9f5111112464fa849089a727d4269432793ea0c9a3afc9f50ebd1b464fa86d0a3df27d4a0451eb93ea5662361c9f50d85424e4fa9092a3cf27d494451e393ea5b92011c9f5004500964fa8024943727d450d42d993ea0b628efc9f52be928ee4fa8a3aa3ab27d4b21506b93ea41aa8e8c9f528e144464fa9110a39b27d4bd951c793ea5d828dec9f52ed946de4fa9772a35327d4ab9519d93ea5a6a8cdc9f52cfd465e4fa96d893ff27d44ff519593ea5c028c8c9f52d012b4e4fa8ad287eb27d41fa518d93ea52428c5c9f52a9109964fa8264911f27d4447441b93ea106a8c4c9f52c59460e4fa9632a2ff27d4aea517d93ea525a8bac9f52c2145ce4fa957aa2e327d4ac9516f93ea55028b5c9f52a092d364fa8b4ca24b27d4892516793ea52ba8b2c9f52679458e4fa9346a1ff27d487f515f93ea4b1a8aac9f52535454e4fa92a0a29327d4907514593ea47ea8a1c9f523353ea64fa8fa89f5727d47d540c993ea0322017c9f5005d3e4e4fa8f92a2771a24ae3513786aa5a5a0a8c74f02a128fe33987bf147d44c612289be922f1d3c8b84793848a044c82189171236252c45d837106e61e4ca79512f88063ffa893c3bb2af9445e1649767063a201a84ec6832139445608883b31431444e46783d49b9706646e592412e79208e4fa8822912f27d444b510f901e270a886c27f1bd140de1fb90faa0330d443de896a87a719d4274858d206e4064995891707a6526a881c4e9090944062c59328a1f727d43e88822a1ef3f1c87b89c318e543de40a880f18bd43d61228113137d009e3e68026a1cf203c62540bf88c211d405f50e5857254cc06050df848a4f9a05fc9f508fe5c440d980bea1af088494650d58c7a5bd4867c9f5225d432e4fa9456885710ac864c76f100d2eae4fa89c911061e9496382bd1fb128165d58a04a17b512c31950578fee415a85ac8070f42174a83dc65f0bc11c963e68721100a100c3a983d50f261c92827c76726a9210635f81d908ce04fa156c03b05a208940448841055941164fa81332c693f3e07b81669f3758ec0b34f098cee3e6a187c30f1f9d3ba61a68844829f04dc0a787ab0b652b5e2c58a88941719cc56b49f59f8e282c40889f49dc70d547ec4eb38c921fea74bc7450ff5388e29c848c9c431d348e94b418eaa2d0270fc0a300d136e62df8efe974341540cc8ba110e931a677186b51dd12c7e1c383851d2d2636339898c962b3acc784417b928a253c46588a3117605ea519d1f12aa649fa1f1c7ad07c65d524e4c3ef1111270e4088c5c8dc71fd463343d78b1e41ea02ec5571009016e09883d700b601740c843d78262132491b87ab00a201842d986430fea4114501835924b206ec4e187a5207e0fdc82790b50f6642f4b72802f08ca0f5c4088bff0f521e943d58c67058e225c3d487a50f5605bc63488030bba381c0c88289052e1b8c0038a3313922c5415587e11e4d2c5658f85f7162931a60b78c690dba001c46b96a71f96178c51989c90fc236e2634c28b1379319e39d8741063e5d5255fc31d1c190f5e2be8bff26721e94264823f06b206ec0288061157e1ea41a487ab07ee413c1eb86e9000e36ac37182870512419c0c8880318d23e321ebce0107ae319c5778cdd165a159c0cc8e2087af2f9c40a83d719c52f9e40a8af487af066434b894511960f5c2018896957f2ba462f8ce719b606645ff8c8515d24ce459580871c46387c25b84bd300d270e0988bff1385271640a8bfc938704c426480512192411491b8359216a271455f802f24a2270a55fd2370f4a40fc822846510222fea4e2c13109920144864904507ee48dc3d2903f047e0d6485a88111616271485e802f17ce11841078beb157e159c0439097300d432682292370f4a40fc5fc90c5901e2fda85ec46f08ba5c0285ac357246d041e083959ca15f1ec4aac9470a1431eccb1485af188d426e79e85e292eb144c4ba41a785e208dc0d3944ca12f2ff437c8be698c7318c67c94ad19fd3cde79b8e4501ae38da79bc0cf01a23cda847ccf1290a32a2712c2cd1c49422e240847d0e964eda635c80f18d5302e8458c09101e302a845c813102e31ca2d1c39b02ba16842d1462d8c5a1554b255089a8060532843c81119c942162a38492a1071f5c2f193b50f562d3a81bc4e9206d41fe407904a969f4a1c5a7427185ea09c22d0c7ad0b3f16842cf802ea0ef3d9c3c08f38981b204c4078c0ca0eb00e40e092a6a0df14f43c08574a0db19dc3aa861ea0cb14bc905505f8e2256a2825cf9519e2) (ReplayFast.packedGroup 6 0x493e3e887b10dd25e5c35387f70e96208c92782a1053a01d41a38319085e201a927c7d104f64abc1cb90f3249d0eae1af83aaa1172eecaab87710dd21f4413f9393079e1f64845824f0826134474797092941422e5dd86e90fa21f64a2b93b69b775af48968b8d8eda141a5afd6290279104e33d93930892553a1e7cbbb082611b45dd84131b760f3c5c68b5e9b7716443d8941888272eec6dd83cf082609745af87d9049e527ca20842328c605848b244138fb251bc1e787d90826108ca4f44139776104ca208dbb08be11c48bf946b2829104e6dd8bbb079e2d7ca1284129b772eec3d886e90cf609fcb1792f91b76508c8458045054151be81b94a0879f1f64a2c83ce8ee70f041df8a4c879f2eec1e7847108be45fc3b9946b8fa21ec40b0906b29661744404477397760f3c3b9944108e2117c8bf9414a8cb0cc4378860c949b29343788a4ea8c74d8c8f68ab307491dce1e787d117761ec4374867b094258bc9c9828122c90f3e5dd87d90dd21dcca2083cf1c9611e4232917f25b61a74a3154158fa20ebc13d92ae879f2eec1b387d10fb20f3ca2194650d3a203c3ef94a1295250549178320a8cb1f645dd94410dd2518ea509363084647b455980e2a84b118c9f58f878b3a4fd21e7cbbb0f623e1c12f824f0d3a2d3c3d5917f08924d0c1e78667284a584a7c3c15d17761f647c3847708c6286ca2cc42329413e1e5dd94410fa21f643748f8728af1fdc41194a0a49f11f402282a1054a09ec7e04f8782ba1f443d886a7146e493cb3280450096108c2178429054a505c7e08f8705f11dce5dd87b10ee61644a0cccbb28131194a04477397761ec433d962f0fa21ba413f9557014a36ec3b9941928461fdc84588231f824dba8f9c65f23e52e3612e847308252d7e5c686f116bd2e365b086f5171919fe3fb8ad28c1b5f64654860d14ed104e209867ea8831f5c3d886e90cfa1d14a1394012f2e54a4a1fd42323c6479c226835b18cd509636792b4a847097c127802ea8331ba4b76952904be00baa0ac7b11cee58a4ae1541381fa570aa08c0bb018e160aa05c67b0faa1ba423c84652aa24e1aa04c67b08f24e1a847c609211d501e0748582a80701e415254018f6219f4b174c7d8bfe17b463e4159884205641d243ab82aa0eac144962903212b46a5c8ad08cff1ba4a94835304ba1a9c1bd867f0d865a329fac7d72ce94fcea6a82f6a7e31ba4353847920d5223e7d4867f111d4fae3748b4d88c62d32790c67f1e414f9605e80c50435325e33b861e94630f0c1df8a3094e74f9464b85fb14e54f9630385ed14fd4f869a3925894e32a2c2ff8a70a7bb11748c44c45988a49629e9c5910bcd4f36a078555275d4f1e91f83a492df16644b753b584761cfa9d7c5930c7a380c07c8638a7074e0c1d553ad9f261eb29d2c7f91c054e8eb1891f116b10f6e1ad841729b22abca3f83daa7331ecc2c987aca7134dcc01753878f663e4c8ea4ca38c661fc43d649d193a2328a9c2c23705f14e0e1a9816701ee0de2892d37322491b0e09c86c2a703190c9c085b308c237fa9c0c4751f254dd609291eea6e7013c2d9536f80a2564298cc59326314db637b86ed26c92eee97f86f70dda2eec9b2c81119d14d8e9a5855d25454d4e2ae831901912eee97f86f70df6270c9a981bf1776584a9afc35b082e5204a6c4bbba62e1ba48868bbaa6a74bfc9a986f726b320445735353a45e584a8a5c3c322954d269a48cc70bf62a3a9a4c60d0be62a0a22bc45705414ae695c90c28d87049401744a98faa09fc99e87b509521b0a9a3c45d1bfd4cf61af966ea67715748ef53298ee61dc406453198f6601448ae448b80ee122a98bc41729ad4c067e18fc088af115cb04827f0faa01cc03b917f074e0eac21791b4a5ff203c8434457893e1dc422b52fb88061b2a5ddd60904fe1f543748423269643ec5dd8aa5074e55c4b1187f91ff645fc701846b29754be613f95a69c6b162c0898e350b5112a612d84a898af315c37e8ce4a5db1284bc2522587e64892972c59b23d5404e1aa83ef191e096c80983f101f204f283bd0771eb9106e20d91a8872322f41c84ac1958216ca971d46b23094b762c695fb21854b5e282873aa5a709e48c4476b867e5c4ca4a47698ed21dac06452c985564b22968d2e9058d228620e83ef0fa24d2c45092a2a59f19d4a9888ce9143228455752cd810e0eec0a48e188e530aac39448458696211280fc7b3203d4b26274858f033252ac312492d925a1892963c7cf0cbe2022962c5f50cb917360cc85cca5730664afc52b584260322959d14905e13c7619f8255191e5c545ff83490806042c1ea81cb054e3c72957d769100d4a9e3e689c8a543084c8fc529b8e8e3f7a94cc59123d540ee2c781990c9640ea948d77718894a367cd83a4a5170ce41a080c8a51302ec191807b053d3f0e05d8fc2a50707d40b55273817a031410a5209883a1914108820924120734abc8f9f174a1e944f98806a41349342d987a32411068e0d1919c835708441048fd113e606ac5d24e9b8cce0322746ce191d1a0b4474d52618c362b1a601c43d180549568678742a4830d140645237a7624172918c775101521263e786671091078eb2081e2a45f0fec87d522dab1a202290ccdef02ee3af290ad5ad2f2206f2909d72f08fd4846003871b1ec9038e150829d008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e6407935882a71f7434d85a902a6203c234940a82a71a6c2d4857b0af20b743ec87cd2c26471c8cd969522fa07fc65e880f10221f7c5fb8153295116a640782dd284208f43ec88110fbe1f74a548b2917a22e0c6418ae7010e5c3c08988b9000621ec48c81432456410c2d48dcd2986064c66c858925e638225edc23d17ae1bb45ed46f58fba1bd25b9c1131b9927462ff85ed16e50b76b0982dd01be36d216ec7dd101e1a6c4e882dd08ce421c37693651092501a16ec80f05b950663218ff685bb2d544e890870dda4d94b09823d0d3620447048ae717a20b7432e979a911350448a2955e85bb1f341fc8079042647e4444854d0aa20b724e8c80f0d3627442bd85792c26421c376919b26ca5a548a2872093a3203c4e854158a9e59f24e8d4112c261a6c11e86e90dea27443068079067e0a94151882327f11bd611e87d910221f7ca548ae717a22e0c1a586f4a8174d943769086a8131ba43d193e31f254fce1a58b9885bb1ba406c86e108de09e4a268f93268e1fd43fc82dd2efd291e3ec8813148d27467ca86f713a14fc6180899ea7d711740175347a68e16ca64cc5ff0be632629d3c4e10936120a9c7c01f04965a8a9b7c3f3005600748d49171056606b406451b58f9e46d257bcaf7054546d606491b52fbd29f63768a7c99830434b434ba791065ebc87c49d1998227425a9c7bd29fd1eee3dc87ba94e30cc43768a7096872d0c1da83b916a52d0e5d383bf168529c67088a70a6470f7c0fe92d3828a0de2968c64520924a2294cc13707fe0de4237845d23054a263e984a10b2223f4926524fa08a096c1268c6a835325bc2cc81a92a79472e2cd9602a3831b4447e514b8f560d64b01504587fe473c1bf813323052eb637487d309424f8c5d64c6b87fe41148c18378975b0ffc37484471b5641141bc45498a922eb21bec35706f91e463c8869488370fbc20d4bc7893e19aa202c7d308091ca61a887288f771eec3de8bc69387055c79046fda7e60bca37ac11326051a6e37a869b18d61bc44e146f58d361bd437e9364a21f036c17b4fa9940628120a7c645026e11940a785b30b2e3ea262bd3af24b11a6e34d90f68e731d3c7ef469b8d3602943ec94a1254e1bf462b87392117183c3048a8e8e731a6c39c908b221b494482d90e788ca0d5c361508b8dd21a6c39c84730dfa422c3e6881108f2119487392d30825439e6768bf716520aac64187cd0c8a1ecc2c8884925a2556c8f98cd909d23caa845cc570d361ce423986fd047a20445948bd119062fdc9918a8f15ce021c814819303323364804c5930c7a5c6a62bc7dd0d361ce462b83f704ba5c2a62bc69b0e7211cc37e823d041e20445948ae717a2320c9918087076a11cc99c8e46987b1ecc94c4c0bac72376c2608f5097c74dfc1524b0f8c8611843b9cdff24991ce63b980a50e722c3c8734bbb8fb252a2587c7390dfa20446544739901e270c39c877304ba2eec39c86fd0c06204c3ef8b0f187a1dcc37493b70e96566c7f182c7264e2f8a5ddc7390dfa180c5dd88110fbe1dcc3d886e910d233b45948bf704ba323c1558e051e4930263a593a697771dcc39c825d0dd24edc3a5857d202e0fdc1bb837f009e04f4030818f12e11ce6b0987dd0e712ede20188968e73443c37e873916ab20445c147398e721bf411e88110fbe2d52392c7cd10d22f445948ced17ee53f415588b71162259446591850e4a100cb4a880704221dc40fc80c896ab21a45cb95b326051ce637e88110e722e0a581c13f00051ce611e87730dfa1f7c4088b03047e1ce45734b038dd24edc3a58ecd26722c0c1a5930302262b9a581cb0315762edc0438113000529361a68e3490475c54109884923351dce87b869b8df6204462b45a3a71e2e221cbd1ef0dbd08f63748bbb0f621f441cb823d0cfa1d14232847922fe1eb4a948f92847b2eec1cb846d04790f3e07b98568757030cab0423d8756168c1d5823d0fa21ba49578807017609ec18c95cc87570e5c5dd83ab049e50221d5cbbb072e0f3ca05823d0dd2168c411423d97760e5c11e846504be093c7c987d10f6245fc1d5423d872e1f445dd87b108f211948bf87730e9a1a6c3d68f9304ee08f41d3842920111dce5dd83970fb21ba4353941527e10eae34e87ac872f0f3c3e88bbb0f621ba41cb867d0e8a4434a1397972a520974526835f0f5a0eac081877307510eae33e87b10fa20eac526c7450cfa1ec4a1f4773884610a43b9880f1026306460f8a4d16aa4e6c5f148238fa2201c957831904f64dbc9444397872e422c3ec8c0929411dce3b9882316aa1bc45a94c098fa2301e21192af245e28c605d80c3042d208e8a586f11461196e0c683a48b47108c3ec8813101e56c4605439797761f641cb85a3049e52843e8936325462acc99e91648b470e5c03c87d117761f6437482a104ee168ca0a91648b471ba403c82a104ee3a3c13d94030f625e5c3d684710b4647041364397879e1f445dd87b10cb6097c1cb933d2846118cb0981590fa2472c3e893632696208c917866b0ff206d21cbcbbb04be1f641cb941520d50e5e5dd825f0fa21ec41d5942308c6422c13d87d117761ec48e58397255d196e8458bbb0fb20f3c3e8924f0cb64fac2be945717761ba451b8045054a25c48e68813180e1bc460453eb9776422c3ec924f27d650560aa94592cc9) (q (ReplayFast.packedGroup 6 0x291e56885ff0be62b3a41fc25d24a21c3e02791988dcf2e740b48359249119fe5ff8139226e0cfc523867f0dce51345f143b98f461c3a056c7d9107e02b41dc94a114932ffc89b8255067e4254a26818f05350ee641f96970f4a2ffc89b83fd2c260cfc44b8abf077102b641f82551fc620fc12a80ad0e22584c5ff833f1492291c38880a50dce11ea524c0470082303c14d46e7867e2ffc12a83ff027219fc60780db01350ce63e987a90dce460a17cc2fb05f20ce41644a4784aa4254a26867fad2e095414d937f00f64ccc05d8e0c87db4ebc28480c5028a4f32056c83f04aa1ed40568bff191e0cfc33f8e0507731afc99940ad949220fc1f68bff2d2e1eac3d280ad094223f2056c83f07da02b40318a4707712ce60278482949320fc05280ad07da43dc031880f149102b641f8b3901590d063e68dcc815b20fc05287cd1bea43dc3da80ad1c0a02943e680ad22ee0ff412a934101c630142248dab0ee22f8c1a0828d0b0225c25f1c25517c64cca056c7b5015a57626fac83f04aa1ed4b098c8f067e19fc94c82a51c0a47d499948898fa6222259cc64302a1222625085912c0520fe444870b04ba4edc3fb874b107e5c2c59c837f1bea5a3422494832c26084c719c77123f137d643b8df487733d9440783b89bdb585c14e4889907e22249349612975b1f648474889907e584c02d880f175a22244cbd653132d22261fb87d90f9a225c40894a91c12100c5e88b2919ca33b45fb858b0cea22225d6c3f719a1293e33383d4907f20fcb0983530faa09fc520c423074d0ee652083b90776293a41fc80f2c2620fc1fb860d0f9a272444b906910222a3c5948ced17a22fdc15583bb1e4920feb0987cd07ee225c213859706b205944e49069101e20fc4088e09151e2ca46768bd117ee05241dd925a907f584c3e683f7112e109c2cb835902ca0d5c60289c920d2203c25393d30cbe20fc5d688110af22a3c5948ced17a22fdc66c819907764cb26e6d1ef2759292604a8dcd2046204c61a8ba9149e495c89343ff87fe29226e6c6030c1e29da520cba907862902373c4a70dcd372e2cc91ea958304dc5604cd190920f52602c6c322ea0dfa5ddc02b094e472a5d6c1370c8a0ffc927802b0042112c230959d2dc648525a5c47523052bc6304860f2f352bae7998f65229a3c5256dcc051e890df638884a10fa64f8c1be465da30619722cbc7cd0b2a1ed464792490f5a096c9ba459587ee1eac2cb859521952a0619f82a4919b0b648f64725883a4aba083c7f50f5a58a4083469ba506287233fc74f15d5018e407806286fb452c647924904b64702129c25306f9061e1a897b680c7061c031837b8fb2562a031c37b00c519768ca802921950f563e792a080c7018c0c387d9102252840a9805b0cb90dee34d818700c606a612e887706f60ddc08e867e830f08f44668a8103520f540c386450f6608f43ec88110fbe5284672815317062b6c9d88b29048a1c9256dc8110d36061c1ea81a902a61ecc3ec94a107f619143fd8ce50f9a2a045c187df0dd21d4419f834b19da11bc22e8c9f047e462413c96ff27c52a0634d83d52532061a466c81117a106a634d846d030f1f64a548a81119a18340c383d50d3608f44088ce502a633b45e887cd17061284a34858d03523362540c8cd030e2a041ea41a98cbe06a2540c3ff0d3608f43ec88112942054c3e684a1175a225c9278427100600ac2cd953c919b08f4466818707aa0ffc11e87d9102252847048a8f02a62f443e68897169628723edc7512495061e5dd83d50c1a1f6c11e88110fbe2a3c5e88b830222061a466c8111c122a3c5e8970717051f6e34d87d90fb6528243bc35710ed1f6e928905b02661f6a3b1c2e924e90f5634d83d508da0f54031869b0fb25284928905b0ec621de1ac916487ab204443b83d515cd21de11e8bd087ab1f7c4088a8100c61a6c11e87d929422a3c676815307ee06c43e6889715e22fdc2018e0906a22b6c45f8877119a3c741ea82ab1651333661a86ed187128761dd8a1c95e3164494487d309421fe48a588fd06f117ee1dd823d15da05242fd92831d512bb666686ed19a12bae1fb87b504aa0cfc89b96971c0a0bca540c8110fb22b9ca54961300c60fdc4088a8f0fba1f7c34d823d17a2054c0d887cd17ee225c20184272646372c66c8a81198e05acab44a818f9a12842cc88492836197c31f85e716b2059401585088fb7117c8c1465d8fb21f6ca54869b00c61ba4b7e823d2c260fdc32e88111c122f446768ce516521f344cb88970b1619d45fb840311130d4480c82ab222520ae2a894068fb7018cb0983f704261f348fc86f58a9e15449aa44c984b604b4264465d867e095431442dd85ba1bc457546079502326c3038a828b5310743904063901e1a6c031846d0de915ee5e885ff1781061e1a5930280c72d54031940a82a733943768ce880c71a6c37a846702a61a6c11e86e90fb620443ef87dd0af22f446768ce50f9a0d2c33a857b151e4c7408688b11172209441585890cba382425095af0bc6018c0a381868af712d4374951100f252ec7ae8ddd1eb2327c06a8ded0a6e46c216ecaf10dda2bb20a9c80f05ba054c34d846d28150b7634d82dd08ce054a16ec7dd101e15e4a0882dd28421f343ec88112942320c5948ced1112021c1628bf7055638ca0a9d5a302a6) (ReplayFast.packedGroup 6 0x1c3c462c18f06fd1c3e14b866f87ee19bc64787a5112e19bc647835707ee46ec032843d015a2382337c25d02de019403187d907ee10d41b3823b0416084c4dd8f65015a096c12682550132444c41988c7078a0e0432e802b02da3af41c483871e2a235c7b7423b8fb202b438d406587ee01941bf870f00ca0fdc1bf818f047512a675e8f1507122baa252c7a513c908ee1fb8065237643dc1bf812d191e0d5c254820b04260a94150833d21fa465414284a51e8a36aa032c25d0cde28947e3866f118a08ec56b8065009a432a56bc3f70dce0d4c10f48c58c0a2b5c52f466f84ba05bc21a836704760f2c4638833118a22a47e3825504b612a41fb89bb042643dc04c866f1fde0a4c14483f106f259643d28dfd000e279671989e48cdf084c10589bb04b605bc1fb9113000e197489c82a304fa0324252866f12e144e619e8287019212943708f4581d625c26fece551e6637f47a251139bde468c72a42db85b656aa886c54d2a95441e60188e0949319dc3aa910689530fdc254837f0e1e0fdc25491bb191e0d5c1bf8a490e1643c40c788e094930fdc254837f02163f8c3748fc7221a26ec0c7829b289a2924792905d1c752926524847aa21b12a4878cc8f21db1e9460144a99f8e08ec12e825b05160a5c38d84a91be21b9c30290f715ae0194865c13d20ef00ac2404df187ee0d4c3ea83a7084237c256bcaa115ae29e26f8c3530faa4e0a254cfc704ba1c6c3548255052e096c14a843504761ed41b3816f079626ec46188c5118e2394454883320ee082c1098099228e1204225802b089a12a40b6819106ea1af46f891a31ca2394c8768e4ea0ef3f1c12e866f0e353c9658e8f25165940fe5999023902a2caa514ca2915413d8e1e592f71ec5403e01a80330005396e15188d7088138e61bf804123312386470844082fb38e441988c707960ac40be81771cb53fae027805106fd38e671c8f6327a205dc72d82b09fbf0a5c4524df19bd637549408df09ec738e48d193d10005066e2ac819a82a308ec7e3815098174aec03d813906fd24c660589309e733fbc1bf460b88c2408a0a8c05b02a217e62fc860b0be22a122fcca910bf233225ffc57d1697190c1fb85950b6611840928b4b21952e9e89c9250951311cc2be422384462ffcc0042638e963f7a0a8c05b07ee098c5d38a891e7219bc7ae8f890ada190c5fc81512c2e4c9c5954f39a21a4842498cddf1ebe12ec7aa46858f521a1434386c38d860de211dc23b12612b5e5428ad7152d3c96a66934e9d972054664493192620fdc1318a89087a3fd40738217018607e43909230981305245e94a8988823ce421284271fea085ca3d80e11eba41dc6ee878710061dd47b28f630d521b1c362853b1dfe3fac7a942639f8e2a8466b90370dce55a45f0423b9f8e098c4dd83f7132e1f343378f5d0476317c5748cab19922fe46788f890b16225c544932319ce3b2c604819919b508ee40a823a8cdf1bd4a3d423ba4d2265c4dd83f718e62bd45f08cd719722ff444b858b0f860d449918ecb0332338c3378cfb047630247ae8c518ace3242337c6752655098e4dd899724d2098c62f8cab19d62f4c6648bf919e21bcc6284263902a19ba11dc57d28f61d2c13180c70a96154411d8f591ece1c7c792466f98e633f45f08cd719722ff433b858b09120d447a993912eca19bc7ae4f6b99d2331c2448c5c98a319dc3aa87bf06a2162c2449106987f314461f421f86ee0de4026821e998b0c643ba4c5b9eae3c143588f6a98a350d489b4c3f987e444c02d900f18a232dca298cee98a3016c97a8c49998a314462485e918b5331681f94610bd6331281fd44f194d403e89b87ed07ee40fc3d28379025a22940b782132d2e0a541458297049a026479c84411dfe377472390f1201e3c924ecc9d92035444e8898fc7153e31c43058ceea2731a8c8738c8ea2273f1c889483f87ee318c886883ea22731c467f8cef0ada444c7ae513799fe449e40a8ceea2273fd4a3d50e58e1e0dfa84acead1d4e1e0474f508f8ad2423a61fcfc7187d423e24484ca975b52145d68c4aa10f41ac8bf92daa0c7164c650844b0c71134e1ad84f922fd115e13f871108ad0ff6191880684c70ff4269826306ee04b4831507b8b321f3c83d44d388c6098c23b84d2a0eb47a496950718c7e2b7a63bc157005d31d663b85f318e92d9e06a806893a327445b385f316d141be33a9070a0c7118c8c15043a8465bb2811cb4b06f132862c98ca1281d1e3e1b6878f0fc92a36546856b14cd40662539602812f459c04b4a778606418a1c5d02529650c86190838b14ed3cf63d2914b0932460a74dc6691d353c867c8829a862b0c541424f1d818e465a784c67b1e4106c64cb81b09d531c4497c4e0d81a241d2705c0d720dd300679e95e28f4f033460043938f4e0e4a4d8c4b51361101638484049c0f16bca094e0587664c726fbc3f321c937d63e78e0a89f318fc27c4dcd81d237da5d7c02b175d2afe1ee8abe99eb0e64703419580fe06525ffc301227112463d98490836b0d7c0da4181819e060200bc045002d24e60618cf48f2f07ac49c475f86521e5a22cc01f0ebd00461868010872711641c949b1898e26c251cc749147129ce31f97a48bdf29cc2f74be381a65d2a5cec0db277d2d0e5a196da95a31c449ca4acf8f7e3c22132c2652089))) (q (ReplayFast.packedGroup 6 0xfdcb77942702d23fac4f28247015a038c18a82a4848f15f43ed423b801a091c11d86a308c6411211dc247001a083c0a883f71fd61c6c5a5924f089a113c225856904aa165c35e823b14511af6227844d005600b43da93fd15b61af41aa85c08b2f00341078151048e1c6c2cb86e707ee3fac927844d089e112c2b4802b0f6a09cc1ba916e8ad3473c3d283f706fe042c7f1924f005a2d2c32386e903b21b8c3a78747094a08ec2b48c031c751b8e37487b52392525463385c1047638ec2b4cf251661091e006820f02a20fdc7f587b50afa0e7c0a7869f0d4611f41bf84490e16091c45281bf107e060c6f581dd0d7e472472995f113fd091e1fb8feb001a053c23e8449041e5bbc80b816906fe566c2be8151037e10d43da836703ba1afc8e48db505360a147c882fd1c76091c3718b13143a2bf2123c83f13fe091c7de85691b6d0e7e1cf8ac108f527fe6ea8f4109763cfa123cdeb048e3cba3edca5f0dc7314c5da8b790b2b31cc621856b18bd0e7e322864708f50d0652a844080cb2974529856b14b10036006805b07ee01940708c0a80cb019400683f7068216547f5839f155a323c7f182a506ae01848c190f72cbe0cf41a284610dc50e7e1a083f7001a09343ed82a31fd601942b68449073e2d8c72d439f80560fdc3da8353073e479a3edc1b1001a01941a0833d068a0fdc1268feb0ada1124230802b21ee4b04371c9712e8631c21cfc39f0881165612a8a808683019400683f71fd63f1c1a08aad191e3f8c1bf835721ce459c38d85950dc625b414d46e38e36597c99746c397a619fe40a8be08b2b1d2419f91f707e31b1c14d4341801a01947e3822707ee3fac3da8255049a15b42ca844b06820fc41bc85b30f4a1b8a1a0c3f71fd600347e3825d049a15b4015871b0f6a0dd41a04569898a12ec727418383062a3c2b48a628b933f6c96189b48b872a746e8459784fe37c2252c2c3058e02ec06180c713fd01961fb800d00ca323c1ab837f027219fc2b690e70b6211843ed417d94462c945828b0b16562c842e68aaa80cb003402d80651f8e054412e8bff000e1c6c6f790f72bc63e02032c00d07ee096c1268bff00ca15b4224866e80cb43dc1fb800d049a096c02d828b1be215b4224867f1696028437386e9285e05445ff84a504ba02b421a836700ca165c1bc827302fa0d245428a97153e37246f385c90b8641ba2cbc00d06ea165a252c3f7068a0a1c14a84a50b2d05460a88a048bf317e47b2467f801a016c33f45f9a43212a22b6d1830d85060e2b3856d14d10546ac085f880cb10d40a88c3e801b0fdc0068f39001a28940068255110a019412e847b04ba0fdc149807504aa0934021874703061204225802b0d1214cc56d9067063a0b040c783f0830716142a893fd0cb9003600683f721ca0034032825d04b6093412a8dfc82ef3a540bb818302f23a8c70c830f1d59060e7238f53061e3d9a0bbc18302ee3ad475f830f1c353a5674a8eff02f23a4274ac18302ee3a526fec47b0902112c3a393fd00561a243a0831f1bf938e63a494949bfb0b0409e83f09b9f441487480cd1c89312662486af0d623d5a624cef90d5a3c12006c4c9001a5bbc647918306ae3f8c03283f718920a9414d8dcf0426082c6fe8e3d0e3537f613e80c90a0225b26e7d42f11c13126264800d191e0d5c1ac87a91fc6019419f965f15b62bae8b3912c95b711ec8b391ac801b093412e84c900ca0fdc5758c490546373c4dd800d0426082c32e802b15b60c6c6fe8af71f220c8c4624dfd8ed209f48fb850101912b6e56d88d6801b0fdc1268dcf04ba39ac0064dcfa73e50bc72d4c4995d6132403283f70416197462490f7068a25c489c95e2801b001c0064c718b0215448499254989315f407593fc95d70974264806507ee3f1c38d82130416197456dc76927fa11ea56bc20b01912a7677c84bb1df929d618f82c0918b433c39e48a594ba203c52f483f9b9e3bb425d8eea8cdf25c487b438986020e2227fc4ff0c75149e647835711c10f1676a8e2d05a23bca1c4c0d3066a4374033406587ee0f140328a251c7101961e283f7118a01941e285270cde0e2489b466f878a0fdc14b88c48a4f3f7c3f643c580ca22941e28a75153a20fc33743c5914a019454e83c52dde323c15282a106ae0cf414280ad226d0f160328c49153a132445283f70f6a09746318def0cba43dc23d84491f0214a4293400d9eca09540b7843506ce0e0400683c5118e20cc82e9112953b1fb4452c3f7153a5bbc64783570f4a01944528ad70e16441a56bc23b226d2a7612e823b047e1ba40328fc719f2335465b89d918e119be3378ad724323d92337ca9f101e2a72129c80f102233b2032c3f70f6a19bc0328a25191e0dfc3d287a900822d7a032c0650fb219bc302806307ee10d41b38253015a2b5c7b292192bc63fac872825d049a095423d8481202643dc27c802b058e25c409e81bb1e6612a42958e831da60a1c56d8e5493cb11f42be870f889225c2129c0650cde0fdc11d8253015a0974b75905b0f4a441a337c06507ee19bc3878389118912a62548f64871305bc03187d907ee10d41b38043051226ec7b28f1504aa279432e802b07123dbc7f7838507e2596457543899e2a3d948088f8d15d60e2475e49e5851205bc21a836707020034575818b20220e92387c66f07ee) (q (ReplayFast.packedGroup 6 0x4cc40a94a915222fe4574903d19b505f610f85cd09f60fdc05689c9112e109c12a824d203a096c12e8ff52336501c1a2817d100619ac50b848282fb0034a1a83f7043e02b412a825d07fe149c4e488972646093480e825b0dce10d4402817d0b3e176a0bec0a104e21ed41b3817d0c923b7c3fd872b16be09cc7b18a111bd50ffe59983ff15411736056800d07ee093412d845d0ad915a62c78a3e89f700341fb80ad0a4e272444b9323084e109412a824d203a096c10f87b5286a173413884fb016e45f42b4837916be41743418ff516d60a542cbc80f0b2e3b7c4088bde89f7087c056825504b61b9c27d45db8c76141424145cd87ee225c0568255049a272480e825b043e1b9c2b6868906ee13ee05084a9901e38242bc8811151e2f4459492cd1905087e1fb837f043d129e3e7876d260d0dfe3e78a4f23560f5210fc3f70f9e225c20189c9001a50d4056824d04aa096c80e84a706fe4c8c25485cd026613ec2b48379043e1b442f0864b295220545fc8bd315d23c6466d45cd8f6a197c4f3859f16b214143999183296513ee056825b001a09741fb824d094e1ed427d913b090512a6056837f0951165e5108aa916122c6c5948fb5164515a63d483772305149e03b8ff523f10dfe12a87cf13920fdc44b824d203a096c213800d0f6a493c0158689227612642cd816506ea179c401837e895300341fb80ad049a096c25387cf139250d427d8379043e1b442f0880f0c1a197c25444fb815a096c79e800c895320442bc94a9151e2fdc81e8cd8894f1ed42b68f3d2275128eab685870545111e64185ff18f10ffe6488cb915ea27c466b412587ee46ec00685db024905ce76f8c1702e6386c75082cf1d390f4e2548f65184a3a0a1bfc377142e2314ad695a086ef13ec8d643598d121d0a1abce891541008e10481dd2392032424b845b09c2112c3a8844f00461d0a099caf51972338c5fe8aa11f6a33c2056c7b507ee0dfc64787a50f520d5c0998f8b001a01dc43b87ab1fc643c444b842523f23fd40ee81d92496018480e80ad08b61d42183c81519b5099665c8be119f62ff46718cfd19fe1f041e941699e1a3cac7678e511ee23adc7be830703ce0344bb7414f9e2a3ccc75e8ed311b23dba09bcaf519ae2a845f08bfd19e217346714133801a323cb77835707ee43c4152871111c104864089798823b154497040ad8f521e943b688050aaa1d0a030c2f105f61d24a0b400d801a083c056400d80c20474021800d07ee04841bc87ab0f4a460c0568075112e04cc251919a82673f2c2f140ad80c20fdc05641219fde018208ec06107ee3ce2030d037023a0184132802d07ee00347d5820f024204cc12e88e08267003408e806107ee083c104859704220cf482d80c90f4a5bc42ac914a824300ac3e9901880c304741fb806106f204cc09b800d024243dc2b4947b1f8a15343054121823a0fdc03083790266048400692f50f6a1c6c972924e80c3047410783590f4a1eac00683f700c2580a09cc02b1f0d047600692f5206e04e408e814f04ba096c89f414f87ee0184647412587ee149a08ec11d0f9e003208ec3f7024a04e408e814f06f2416c3da875c829f00341fb87ab0f4a0d641ab9603099219740a7825d0e3643b472d414f87ee0dfc0a78463067a1c6c342411d801a1f4c1fb8169049a096c08e83790f560d646689602823b1f4c3da83750da247ac08e88fc82d300343e983f7191e1eac33741399696049681b8124825b3a9c7a5838d1df9049609292f5001904962be812506ee111c09c812d04b60a541ff90f6825b00341fb837f191e1eac3d2835702d204b48ca84a307a905a68cc80212c9212b40b485e08273111c1fb8139049a096c224856c827300342238125068a0fdc1bf8c8f02721e948c184a323f1111e1bb8125067a129c35e84470d091af61bb8125001a0fdc14a871b191e3eac3d2866f86b2580c52785dc894f0ddc2be84a70cdd1a1664782a106ae0a12253cba70e350dde00683f706ee129c342844707ee5a341bf46858d0a29441ac835718090dde092834506ee1af423d825d001a1f4c1fb8c8f1c6636aa35ec70b08f50dde1fb800d0d0a29443e9805b229504961fb812506ee1af41bf92510dc51af6223814f801a0fdc647829b0f561e941ab870f025a1974224814e86ef04941bb925108f50dde1bb844784ba11ea1bbc00d0fa6323c152829b0f561b340a7d0790bc5049600683f7024a0dfc928824d0d7a0fdc1bf825b06f2460c25383590f4a016c0a7828b088e225c4018c1327a5053e1fb83790f4a016c44b918306b2304c0a74125801a164402d8139024a0ddc3d2835706ea460c14d90190e1f28c41424377824a04e400683f706ee416c61e86e3849a1af638d8e5a8c1741e42ef40619fd601822cbd0792d1605922b4c70f090114a62248ff087ff45e44b843398d060ce21cfc38d1e210ce64c292e5005d091e931937d136908ee3418a5082d303148a7414f8f4a0ce4253880327a502b65128f38801b053c056800d07ee0dfc1078a24829f3fbc056cfc7001a02b40a7846304c9053e0b4805107ee003405682470902112411d814f21ed091e09b860a82d30034056823b07ee0dfc0908b4d07ee3fac00683ff047602b424090f70892053e4b885291f4502b6006839f04ba00341cf814f2b36405c10786050476) (ReplayFast.packedGroup 6 0x440466447638f862312024c0490ec528ae3e68767209e201c4cb97ac9447203c3064a21902a32ca102c7cd26aa56a440386dd040a2f1a50ec8111651285e2be8f5c94234ba488b4a05884a5a521ecc3d9242e0a9c4ffc4e3225927c63e687490ece4f0c82788070aaa109c33549e58c964d724e9c1491d09271658e8b210bd22caa4cbc7670d06127c2aa896d2911264e675881519f925c640a8ce68fc71f8c642480d901a2f0a491d4bf196120364068bc891b3205466b48d7938a2fe2462c923204122964528bc90f7e2f72452c7c10f86334a43bc1991d89217e335880490972c840438c7e907f52dc653482b99aa33bc2f48cb6901b17a45e947e38bd231fa3edcae915b217a4570475d89fa499239fcaf5102a2ba2395ce0119091c3e67092be8dcf163c83746d78f7e1b5a371c59929651b7eb038b6a8daf12241ba46bd810e601a35dc81919511ae66678cb124de339a1bbcf9106ed1a4e349881710323392349cc2b102a30d2342c7a10e7919be3a0873b0ede4afa32ecdbb089644b2305c08729d5181e5c687408bff3f1c01145f99d36593a1c5c59d07150ff614288d707f9179e658860119cd176e7d09069100d17362c689d28b83528c620459f8582407486445978042007c3b7876d0582141c3a045958e7a1cfc344850683fb06e40fe93ce8adb19940d245018a021db439d4183901a264a032c18300c90da601b83688ad31ff4b79873a824b141cba981248663433c198802e8a4f433c96b802e8a0b1f4421797ee89ff164c27e8a7324b113ee33986ba89eb2f5c3788bd48993333437b86f11865116e31e8ade800b1d1c3e68767000a116c425909c89531f3422d402380465282252d52f18ad125e407934888b71a0c94b877f0dbd0ffe303961887ef498c8ab873a87e34a2c14f43d38fc605c45bb421f803e087a1bec04500f50de697082a4849b49ac40e41e3849a1a5a0dec1bd03c50ddeb2f829a837b027405c81bc86eb19cc35c926d0d250d6634483318b820dda08ec4e1023a0a9218ac58b223509961f882a484bb28ac179425ba3ea3c8212accaf1971093695b8c62843f0a9418a82a083631d1c8d68a750e7506a67c4859482fb1d140b9d16718cd05a63758aa082970cc454d41378292335a099c02b0c7a14147014023a06e008a092c76d101502b63758b2e804702b410780ad09920fdc32e800d0046116c006807900b6265c1fb82130352132432e812504aa00b43da81370b3e052c3e687cf02d2031483a813282d3084c03c94072336110414a8b6a82970fdc44b91f9264604ca092c3f7001a1ed464781250f561e9419f889723f24c8c099845b026f1d4475941338cc613fa056c023001a50d41fb843506ce02b411f824d04aa097412d84a51dc604cc3d287cd0f9e0de43738169005e15b463580f904e2087c82e912902e6396c19e8345050e052c2fc84f500c604da0b9c7cd0f9e09c43d1823f052a3fd422088012cae29cc2cb813682d3003422d813302d20fdc3d28379015a0954011825d0f6a1d440ee87fa82d300ac09983f70f4a0de4056825b001a117409e414ba336032466281f9101504ce0568023049a096c12e800d07ee1ed444b8425084e04cc017856d18d6460c10f837916be03f48128711225245f4270849f0dae466c1a282a2826704cc1fb8897015a093412d800d0f6a00ac0a5821123f214d424b941508b6113c8b391e706ea10f40be88d707ee08440568255001a50d494c92ef04e21b9c011824d094a3b8c12e84b5086a1ed41b387510ff619040e8835907a6018c6438169036232fc0b98265184e2cba1acc29704e60d620bec7111c661b720a5c00d08b60fdc056825b0056052c09e83790f5204cc373800d286a087c12e802b027a09cc0be8359824206c65428a9114f22a5c54d885f154105f6388849b274e20ac36e414b88ba0032099c0ad0046093412d825d001a1ed4099802f23061674a59837d204904ce00680ab805612648e5402387ee008c26489970426197405587a52d2e323c099802d02f904ce109844104160cf49608359019102ae344802d23f204cc3b685010295008e00683f70f6a02b4126825504ba02ac927821102661e9401183788267272444b91f9203a0d62055c0ab0dd202b412d825d049a00341fb87b5036204cc3d287a10f9a0de42e6813d0056087c72d92c109061d1c85c91ac843f01dc1499006829f466c22040ab815a097412a824d001a0fdc3da83ff0f4a0de40a7924f0047008c75780aa80470844011817d8ffe40740be919a80470844220833d05264b0414a8022829f0fdc1ff87a506f21f343d080ad04b6097412a824d043e1b9c38e800d286a06c42548271027a03e40a787ff203a4a5c89444a9895202b41fb825b07fe1e941bc81b10f9a0974126823f043e0034a1a856d09f604de09b881519922fe45e98ce719b633ac1a88568826f04dc6788cd70bea2a82254c0ad04aa0fdc12d83ff0f4a0de482e81b10f9a1e84126821f0dce003438e94350a4e09c409e80f9029e1ffc80e92970951053e518844105824fe414a814e8a4f02b412a83f707fe1e941bc905d043e1b9c94d84a889f714149d743ff815a095412683f71392225c80e8133249e08448fc83598eda05f6280835882670fdc44b80ad04aa09344e4901d043e0034a1a932309f61734138817d016e)))) (q (q (ReplayFast.packedGroup 6 0x108c209846d0826019405087d907b62abc08e840504e10476384811c955f0f6c209806501422cbc51143db8826019405085ff15b61ec45a28b610cf61c243ea979526720f6c2ed8aae96c32d140328a1d01412d7e40788110af252a421f8b8296b313743534b45882601940508b2f0e1201e47314b2fa5461f44bb48323074e4cf41ae9164823b01e408e9556880b09fc2024b13a88626ec55995bc920b11e4232908687db315c92c844b07d9104e03280a1120a108c3e892a306325da43ea870b04fe038cade8412961358a4a144afd8fa24a8c18c92ae955f04fc7998ef11caa3a0c1688a0e920b0284482870b2ec528ce1ae8b4487b71f541ad8417155e53641ed858726a228ccbdd4aeba89a5e54128964d0151287621187d114624aba4dbc591249a4dcc1c793f50275049620f841702492416050890507f626da482c0650142108c3e892a326c62acc39488ff8cb60a6a396d62330ae0e92394c4232546149e518976887ef197c9a543e78f421ea4211826d8a0a4aba032c26d014219f4032846508f245fc96d84230fa24a8c9a58dbb07522a0410189f284db028433e806508f211948bf87d12731019633e874501421f6491196ed07ee0194a2189bb02ba5e0cb23826d0c5a200c4da4065814248bc3a2867d01420f9c0329661068a1f444be43e7a44619247a483e680cb02847a49223202e566c05094270e8a0194148804515d6149c18f82c1082e3f2c1d24065a672488c05087450cfa5bb439485ff1d9a15f480b829b04f61cb49a5888330ae1dfc1398e3b00ca283c73e472d8322084c1d1897c8e530fdc2cc865f26851a7e1fd939c8b2f1f5cacb9252830f1ec43a6818687eb27240e894c4814317fc59880a10f090b16238845f07e9061e3228ff6824b598c16487172b35028605081252c261d343d88ff703c25252092c0a10b2e584c0c3812507f619144348adb0f62203c408825319062fdc66c8b2909d20aac3fd82c528661a7c79642c599c20b12092c1870b2e028443496130f7a2b6c3ec8877101e204412994a9143a320c5fb8cd9024a0aac274858d0e2e1ca433886770d4e33a4a1982050e5a3cb243bc5ff2b45061e05088770b2e17fc320886920c6064cad1880f1022094c5948bf7030e233c45a9521263521de56d85ff0b2e0284b09890511fe083c43b4905ac26568c40781258fb22eb409288112b6652a247fc5990cbe2db44f348778fb2203c40894a91c122d54b838a8e8b2f1f64a50874501421ec41fd939d0ff6407c9118597083a084410481d114a224147cf457b901e2872223c80f165110fe089934d28fa1f921bbc65f2b4909363dc87bd179d03d61c783ec8143584c050874d292a2784052833f04b5028607a85ff15b60ddc38b80a1101e2d54126857b088e0ed472488110af2021c594411d8542232408e412586960ed4092836e814311c4050437781ea2c2407a85ff15b60afe4078b55049b1e141da850f131215e445983b50fb25c3ca544125a0a6143a07ac0f508da203c15f85ff049a0494b09843f06ee06ea21fc3b515fa20441298579037633643e789c917ee176c0fe82ab10ed0afe5e88609176509365c1860916c103d640780f51022320a07ac5ff15b603d4598850e81eb15e42ff880f2c26049412680f508da0ddc4088b3116523dac043933918023902126c98911fe20441298b2919b213a4a7040f58b2618f433d870b0f9a03d49cc846508f20f7c0829173049a1c82092d6130bfe1ec433e9223024a0afcacd9017087e1f3c32f86e32abe0d9221fd6130c920f9e3a287b126ae165a15fc1252446584c15f83778c7a383c32f90bc857f049423284790b2219f43d887cf2b0a42bc5894125a44604940ddc811101e38242fb8c5c824b509c38592230e8a584c09281bb2b36405c15f89b52d7a149c281804507ce0dda15fc5ff16620afa1f3c3ef083a220c5d597af068a43fc4f742bfac26509c38585ff15b606b45ac41bb824a584ca13870b24461d142ff97810b2618f40dd96bd1f2210fc14d8fef0b6506ee23c867d0f6206ec0d6c20b035906ee31e9259027658a43fe9776835b084c5284125ac26488c3a287b1024a165c3249356824b17fc5989613165e11e423294270e1619742ff8adb03760afc8b9841d005e0f9c09281ad136a29441098b5883771ec43a29613165e1fec2d8865d19c24ce4160802903764bc42bc4b598f761f945a6c98911662d2e2bc8811101e1e145478e0517052cbe2ff8b2f166320444078785076a2e0a597d61307de509c385865d1f224ce49118ce1058200a40dd8435087e0a6c7f792f11dc928e608094b28a3328e4025851896471f3cb0f94b2962f06440fa816c96271ec43d587a50cfa1d146338dbb0a0e031cbaa4b09901e2eb257ecb290c122c5a478c55111e12b7e6598c9b0912312a2cbc7450cfa566c80b8ac10ede165c1608aea85770aec20d4adb8dd2509c0314ad998f6021c58e4ac1ad7a26d416080c726f12ac67cd965b30ae03142848636955b02e4ae44aa9a1e61a3254fc59f058d10c63e880c308624aba54ec7672d792a6e0628508950302e4abf4a799f2e51fc2f04a738aa2153c4054a698da6512a531c0871665297e4078c8294bb18fc8954a55956206da346cfdd0d19294e5fc8bef0bd22fca380c7012b3929463b7876d019123166558ce719de) (q (ReplayFast.packedGroup 6 0x9dca3948fb85e6513414d483f9f264d1a3efd6130df717fc102443f993220fa102c43f0df643dc03186e9004e4db43e68a05040a08444be45f98f9e16442fc457b841208443a3864707f63e94a3680bf23f110fe598843e80bb0c9c02e44a987f6107451789cb2abe4cec403448f8ab2156c40541a38346402a21fc027087e568c247820f101e1e1430693490c8a407c92687490216094ca74931a891f568c40788110f0a2ca412293c92bb510fead18811101e143c4c48861128e009c3ec9257165252a480f8749269e33b21b1d65502ca0d8cb5540278bfe009a1edc3f906fd02fe3a38a5116b5009e5988026812b119c04a4027804e584a04ac593017d009e04a80630df61ba401390f726da1d9c34185d3040b1d9c341820483671d9c25440958bfe009c0d987b30c864ec404a95a3101e20443c29467165106ce04a87d92b4652a43c2857929d25c3a04ac027012a1d3c0d987b3283106ce04a95a304a60fe43ec880f0af252a421f8f9506fe183204ac1b32b46094c01386430f661d1c9ab857b0e8e091440788110f0a02545fb884529fa0f6c45886830ece1f349e188cb0ba642742478a2b1fb506cead187d904a6203c4088579295210fc5d683db03663e52264c079067e0fe417986291e41009e34785ff004d0e4601581b682a7204452f4027902623ec3ef88fb0dee069c11f89a502a6018c3748ba9099253f46f48391004d054e4d288fb0dda1bdc03186e9034e08fc408878519d2054ca7e8de92e2a0e46458826908060e424d2c8fb0dee2d5247dcb3111f5263e026916d027523ee0d395a3047e1e149e494fc908b0d349f94541a2ee5c0a245d37304cd0d861b088fa88b74f8425241bd837a2d42126c6831d51069e0d3961283671d9c5ea41a780ca4bfc03287d9049a06cc0d3931704fe108c9a592a326c60e943b3820308b62ed4ade8b13094a19aa22dc42304fe02a49a587cd15e22ecc75490f6834f06cc502824d08b60cfc0d39715042618a42138baf109206ea0d3c1b308b6093457890f7034e1c4450287cd083a16a440397af228a085c070848b0db213820d3c24d03662bc487b845b092e1c4419f81a688b706cc22d854121ee1bec12681b308b61f344e4854121ee182443b87e1101e2ca45fb8245109915063e68c030c51116e12681b315e243dc22d80630dee2f7c306445b849a06cc57890f70e224ce443b8811101e15e46418ba7165106ce3ec85ff049a150419f80651e92263c0d9845b10ed06ce20e93712f5e28c47fa92af0eea1e943e795cb1f3e06cc138445b9022203c2bc8b4b0c1a4d245478bf71172116c086887b20aa3362373c7b30f9e164450845419022093443b83db0fa227242a043db8fc20f6a2a0c7e1101e2ca46748bf7048a3ba21edc80f0f0a2ca41ed8ce8849b09342a086e9178e018a2a0c811049a150443b8a05067e3d242ff884504265c544418427175e2e5c3b8884926aa559c33189f1101e094c70486e719b115061268f490bfe01943ec8541108a263e19f83f917ba1c6c03c88e1003e2cda422ca3d169a143a2a0c5ff294909362ff8065049a20440a9c6f7047a018c374815317062ca45e887cd1bd21d9c12287bd076a0d2ca728269100e5324458424d90220932223ca510307198c2818182849b09342ff8877088e1f3450289c90a8209fc211936302b2490447f4541931e02564078bf7012a2cc47f2444794be21dc12685ff108a15e422392a30ea6108c1228087101e33a404a867324e215044a2832912a2269447f4845908a263e1228446908b203c6748bd116622112126c811049a21dcbcd83c10a1e26244308446849b21dc408824d0fa227244078579151e0f045e7810d164e2c1c3dc898e849b093451e87e5131222cc4308aa7143e381457f439586964c6c1ca810b2f8d13d611e84f497bf4d242c8911f1112040411d4b37867e2cdc109809a97bb0cfc1fc8bc7298e0a9414e831b23ea0bc47c8841728992f56341905e979f09141e0810d10c20dcc4c488b70fca252caff4bc787f20cfc3a494c6976b01e4bcf43e788461f449a58bb325461dbc13d83e725192ece13f8aa52c46615a0d3c29d054a47d40d34bafa2c64aca5d5c41d004d2e9e12280871c552e962d993732e6604ea5c6c253226d23ee34588fa8267164c0994a338c7a3282343c68714651a263d995848a031a2428043938aae0e4a5bcc7f920ad06ae2ae81aa96c301548154b598f9a38ca5a2cfa913752cbe2ff915c8a930c442a44afd8846522a4e1c67b1385228645094d895d709149674a0b8df2282a558c28b181d2abe1ae8e8e802f117400b4a818c7a4a4492c4a4b8f465882301c603087d104e15c8dfb13dd0f6e122884483470ae46fb8ba5244a155c0d141b3836631121e1d31f27550ebe56e936884a3203c19041bd8782292a092c3bf078628b208ec42f04f656f2083ca8113e50286a00890480e7162c96f4065ac2602842ff8065082604741fd80730cf61c242388e590faa5e54434812520d228cc22f87b122fe041c8b241258fea117c3ea867b07f61ec410791d522fe381c08395b7037a45946e58ab105020eba039c41308da0474209806501421c5c039874d13c2094409282c515d501ce050842301420474209806515fa21a438b83fb054a419c18d807316b22b4cb328baf01ee346cace411d8142) (ReplayFast.packedGroup 6 0x2fe45748a910e52336c0cc810d0cfa165c3d5905518ce21d427196148ed3004467384b5199211dc4dd8cab0b164d2c91781590c962ba4675905102264c2223bcaf10fa22724917876908e60fb2231c70b0cf6118cb35426d86b211dc017416386b610a41364159a696108c3e881590e16058a3e5c67d0ba51da633e9399026611e48bf46bb8c8e44aa34bc46308ee45fa335c7950d2d173681381ca89ff064c8974421963a044c555424da1f21102090c353239d02b60cc8b7e81531d2405488f5047e0bec1798085054e072c9139184815322c445c88cb10f646140e582a7010a44f204ac0ad1665004640c922f1032004404a812101521a3c50e87d508f61c44211934b02c72a9463285d7176502a60908819002210843ea827f262e108c9b1934b21f6281455280a9176639740b18ea928f60932210c0111439048640c922f084220641fb812088d70d7cb384121812a17fc008813f08421f5c40c81210d1e4d7c7a492a308464d2c87d97910ece29443fb87f30ff2036c074904d021e52a427f800308d6264c39586730b9a4f543758a628b9b1734479446b8fae0d642358533143645fc0b085d127f60e9a27fd4431299121e05e84f711e24ed2210c819245e00447fa8a31012a206482682710bfe04fc090810f08423d243e889c913e2300c4a394a922920b043358c1720451086578881887d7534c90343e79f3640940b3424da22245241f58440812b413404a88190022288412683e70fae1ca21f3c7b300221f4421183e6849b09343478421084609fc05484fe8843119c3ea894704fe190c23086bb1f2600bc36b875a849b28742ff868f0faa09fc211934b21f655c45d987f9090e2e9204ac81900222884126876908425e443b480c5012a23fa3b4c423012a190c2ff8769082a119c4db47698f661f543418aa51f3613fe23a8aa6812b1a3c04a84fe849b206412681f92695093640c84230022206451089bf082a093452685ff0f9626da126c5910fae17fc347827f049a1da48338ba4882b4d8c20a4a4da3fa419a4dfc819137e27c6332934a937f206421180111032288409084a58f6612941ad92211141129687d868f07f212944f885ff0fa24a8c9b1931914a2444403b82a50dd2496408588d7132619cc4df8815170a44c459549bf972a32544df49f18b2618f43d9827f262e32ec09989f0944348bc40c49d988de4f723b4c683068a44443b4954687cf4abc21883e6929b001c38d8e8291e72dfc66f8bf5164a230e339913090334134a5047cb8b224dcc22e8a1b02c23cd23b2c8f30ec9121e13f8ea9090e29bc40180a8877b30c454883bd17091d6e8c0847e8daf0d7c07b8b4a8d7700749b987ab28e5116eaf78b9486eb2e543758b8e8023116c00885ff06ea5ad40ac8f490fa2083c4e48aff024252a44c986730cd61bac40a8b8516562ba487a8bf88cd72e5466b904b192a2bd45268bfc89a719cc4df437588b62bfc22d8f490242116c00885ff0eb60dd4826868f000e134c40a86bb18be282c66444d38d1e001c38d866a86eb17fc34784d3273e1ba495190f70ea60dd45b48ca51632324c12286d686eb1ba42ff8a21102a2dbc64d8adf16361efc122837489a726ec38d8007193a31342698cb48eb7116c0acc27f02b24a8c109932888b70044a5096b508b51aee62c8b8119862c9c12289d88cd733f46788c73197217f466b84d38912578c7bd445b8f961fac3ad92f521ee1ba422d8817102a30b460e8a0b1829116e22d84d32752253448c901b198e206460f44d398722064674445b8d763062198cb8528562dc20dec7d103790046afe8f49174e04bcafe8b4d00220cc43e892a308464d8c9a58aff16a22acc1d3843109a619aa198c0112bfa2d343d9868f0fa24a8c21193632696228457f8ab3074e05641ae845b0cd500465d3811f025e57f45a687b3002222841ac833122fe2bf2008cba7023e04bcafe904d024205bc1c084350792230c7fc8b4d0f661a3c9518423269622843b3940d00224fac1ae8afd84ee2bf2008c57d0352001c38d8f6d1da244d40f480111e621dfc7884ba7abfa3d24afe8ba9174e57f45a687b30fa243ec951842326c64d2c4508aff0ff22acc1d395712452056488486390cd52ea6321924d26c64d2c92c8fd0974f57f45bec20b042629449514b5bad6a52820d4c1a919e231446394b55a5d209725a8c12f0f6611842d7917f16fa2d2a5a6c20f2bf91056335934a824317fcad18415078204825a5c27f29f510562ff8414966f31f463a4b1386ba1f4411a8afc8fc3013413344158fc21052587ce9b26952bfe367934b0f27084c74d4415882a0dec57f8a1f0fb2203c40895a3295215e466c879316512bfeb0983f7082a0decb098a1f15fe2c1e1f790fa95ff204440787d92b4652a4704857916522fdc1228a4c8da351fc3608190882b1a3c50f841506f6584c3688af1a6c623fe7e8934a8da31a3c3e8842326c64d2c98c8665034e444447f82772701049e0ae87d72cf6046c093802f0da212642f14a2b86ba09dca2e4415882a28ac587835d0502517220ac59120921ecc0ae87d7034e10545974a2f945e2e0a553c5910f6611848ea4a5f8b3a3ca2517c3bf185d28ae2338e4a943f3d24b0949f18faa1a0c9c397a90f564dca4e5c033133d2696af080c8837b10a4a1c4125824a06f24a3c02906ba))) (q (q (ReplayFast.packedGroup 6 0x2af4065807d15be3a4402a81ef1286213c48389410ade14442898efb0bca186432a8afd8b763bfa56fc0e91dfa3c0429d8abd019602f405d80e10dfe374477a803300d620dc4878e0b15a760fc78286571e052b466e8803301d23bf429d8b9f157b03a477e8eff098a2abe0708dd0954f1dac7794a8f90063bda52fd0d326ce0b2c1678ed517d23bca526c3e11de5291e046808b059e06fc9658ef2948334d43fd4a2f841e01ea50dd3b1042208243cd8a510ba509d613a83fc8ec349cc3b091fb22460422297c25914361ec43a6852e8fd700447b2452f8a5e5e5c3d087eb294114be1fc833f0a5d286e12c8a1b0e2a1ec43a6852f07f25282510d45f172914be3fd852f05f528762629158875b45fc1d64a1b867e1c54a5044a38802128a4ffcdf71bf6512a2e6c10d0b9a3812312c2a713fe1892509ca130fbe043a50bc6a308f5281e55e8113178519ae089866a92bb18c4b79437586ea2e2a2d1c01f2eb5166e04091a087a700442d18cfa87475ec458f8b1487372574381426d8ef215c20becbe1040a2f5a050cf490bfe2df40da9401014217fc5be81b50fae0d7413b8a4081432c1c136874515a623b42ff81b50142508c2ff817d0369028600880a100ca510c1e9417da8021d1433e87b10fae2c1c01680210b364a1c503839b074605f2503c021005a1ec4224908293eb0d1458749f1a88639da4dfd7030d463d6c2898e4884b70fbc74b4187814a27846da833f04b2061c12d499987f6128a4c6d0472185251e20e83ef128e1d34403955f131a331405d831f05ee44647db498d87e6251c957494d82265aea4a3ca0708251e36155878d21851f6e52387da927f384c1c3838d1c5924c60b3918b02c91f8e3f18c7a91ff08bc49f48f38f5a3f7408291e291e30164041853f214921ce3548222904f43cc623430f9dee375c7a38e3f061e3d3a1dbc011076d20660088b428ed708b42ff826683470fcc20e81a30825030692187a901811cb6122872c8eaf09148d2472d8bfe2d1a394c4a10fa623f2380c5d10bb23f722eac5d50b9e3f72219c0bb017210ca35dc0cf17c91a4e2ac96491fe25552302c0d720c243ac16585112cd1167e87787008963378c6de817f02ea3712252c01d20ed11deb2c8dec874709643b542698fa2108c396934a836b0e8c13481b487a706a450b43a3816e21cc05b88ed002209a43028e77074648bc12843a391da48bc087426988ee02da0dad22f027d02de05b96b500221f4487d92a308464d2c91787530e5a2ecc13481b504e22de473b8757021e284c3dc823d131a1f920dac7d108464d2c7a48bb3245e4d8cb5a8fd103f24c642338729034e129481940ebac4e1a3205bc0110fa24a8c211934b26c643dc3968bb3096202dc147828d01d624c205bc7d113923d24211934b0e5a1dfc13d8bb326c612c487d87f90fe6251c87b922f086a00447e881f9228a4524bc98f3712625d3405b83a9133206d4018804f0b3e0e8c92c8a0e874700441c08b771c5e3a341e990e31c3902deb2d83a302ce02dcb9945f78aba44722a2c029003a099a1f3cef90a8a3c021d1c3a307cd167e7378e671cc20f446d940118bfe00422cbcceb19e2336c9ff906d19dd128e3d886ba88d70fe421e845ba21e1bf222bcfdd16a910de76d82f0877f1f5c23543bd854e4e5a0b9c11b0435058e0b195172f99058e1df8cfa823b1d343d88ff68023004408e88ed2941004608e80110d2504767a4811c824f0d7c52f4125910a027ca7382a4823b0ef408e84370f6205cc38b845702c60494515815d024e3f0c7e0940304be420c24c94230d3a58ba0b1c45715fe05cc21b84570b421f5c08e8163180d115e7e394a1086e21cc0b9c3bd023a05cc4fa443780224bfc08e43bd902204720b1c7b10faa58242348ad104fe19ec2cb8064823b3f1c00885f719ce05cc62f8717170a2cac67883bd080a1684675816319de1d5433b8bf911e20d34155807914562bfc093811d0d963f049f284a3186210dc3ba8f1e877b3f1c2fb8b8502e6317c0088ce7199221cc1de846d0b3e32ac677858b08ae33ac0b188190f7e19dca2d8bf888af1f4422d8456903333bc6788b2b19d6058c36d8bf88bef20647e385f7104e168420288f115fe5282478cfc70fae301ca5045a1a446500422f942282c71f440b1459f8f621f44911867d0e8a11c4234824f15a62abc2d081550f5a1974aae859e90333f1c40c8827294221ce38b87b10fa243ec951842326c61fdc5698af1155e54a400e96230b4219f4559482782e63f1caca48199f8e17de0088bbc8b2f2d2c1d394230206463a22dd60904fe4cf4a11417388b605cc2cb8a2f08b605cc11e8597002233945c18159078233a454792a3269648bc57f87530c962b9c66384770bee1224654882712222dca1dfcb89077e30d222dc81102e7165c7e38cf10b2e3f1c5ca81730b2e3f1c40c83f710e6116a40cc5971f8e20640088cfb19ae528465c85fd269648bc0ac864b28be40b467e48198b2e3f1c40c83f70cbe5df422d48198b2e3f1c0088cfb08ee52820b9cfc70b2e2064a508ce30f621f4487d89c9245e05643fb8bfd15ea2bc457f8aa10e523ed433e940119721a242c8835d08f205ca40cc01119f51da623980648b2f203c40a8fc7170a52840088ce70f621da43eb90fb08464d2c4e4922f15fe0fdc0ac87f70c96) (ReplayFast.packedGroup 6 0x381c00b813b027e00a407c898108da3b0c24581e7059606048308ef306060b9477b81f727d9005e77f81751cca134477c85bf0a72016402b816f27de3c0c3c385ff1c5a35740df81cd1d86079c0c08ef3045a005ca4e81db1d3214444c5839883b707740ed917a82cf0d5402b816f27de573477a8f030f0e3bfc0b3846d06d31fb41abc60d06ad059e0fa805702de085c7168d5d02de17fc1aa805727de573414e8f0306d2399401c81f509a23be429c8ef50f0e0abc0df83990a220e840b38029002e44a21d0ce2d055e3bd402b816f06aa4fbc78187872b9a134477c85391cca00e41cc8511053a16d49028efb089652c44c0924c873303447fe808a86d31344022923f01ee32340a08e0728621c0400b4355855e17fc71680d102de35746e8829b054600ccb9c80510d4620bc41d8eff1d2a05fc732923f20f2323470387d7037e5acc59742af82de015c25a95cd27de08e66e8820d898a3bfa073c53d0a763c148c88f0081bb01fc7818ef5053a1e1c302857106060bfc4848ef71de621b411682e322c24072058c07d0582224c1658f0501120c4441c40af8bfe050202bc0b11e02037405e80b9017645240738e2d1dea02bc7328aff10de015c16582cf041a3bcc76181eb04720b040e080f122c1015e57f883d017202ec05e91491c5a03846e8803300ae03a477e80cb12ea023477d851126f109be0bf8efe815f015c0588f010d823b0c0f580dd015e08bc05c80bb017a4524716807d01c2374401980e71dea03a477e80b11e0214ec55e8dc31b9e20bc181830505fe20ec77b8f051de62afc1ee82c10e6e0b2c4ba8efa815f02e405d80bd229238b403e80e11ba200cc0738ef501d23bf40588f010a762af40658ed51b86373c169882f060a0bfc41d8f051de625d404683a11df5015e30c80e91dfa02c478086bb01c2036c71680b11e0209bc057884f15a23be402b8efa84df03a477e8abd01623c0429d80db1c5a03846e880e71dea0d5406e86550b6a09bc7488cf51dee0c0c1574355962a24ea137c0b115fa3c02058c0b101ba1ea43d280b91aba03846e8826f017a02ec8af8ef50172452471680e11ba203743d287ab157a03a477e8d5d1b8e20b485b83550a22144c77d844b12ba56d4761871d06d226440e08e6501f6013c0178c4704723b549428ef286d3037405d82cb05a60b3c76a8ef3045e01448b982c086ab2af46e3882f107600cc06e87a50f56032c05d8d5d21a64d9c04582cb059e083476a81bf1de63b0c1178051165e0b040e0917308ca0d540a18e6484df05bc7cd8e94841b03743d487a50f5602ec6ae82cb059e09ba058c5b501d23bf410680b3016214f429c8f051df2195c2eb8eff1d22038478180dd0f521e943d58abd01d23bf406580bd017202ec6ae8dd12292457c7168ef500661e1c275899f01e60b2c1678ec304df0f8c779420d9dfe0da406e80e11ba2083474a817f073241e4732420d86d237442da80dd157a02f405c80bb229238b46e3882d11ca216c1068e9118224a54761420d8b6a03743d48abd01d23bf405e83990202175c8d78ef90426083471196c70dca200c2218efb07ba507413743698b6a03743d487a50f562af40748efd017a02ec6ae8ef701b638b4070915f1ba23bd41818eff055e07a40f68ec31d22175c77c84071b8e20b44728e232d8e110c77d895d11e614441b4440782de05fcb2a8e6506b64792157cdd1006601f455e80cb21d103764a08407017a037405d915f1dea03846e88eff157a03a477e85d91b8e434c41b82cb05a60b3c4878ed51de64384028876b243a3c143518737055e14dc77d45d9880e02f406e80bb22be03846e88eff01d23bf405c8d5d02de3a540bf8e651f9e03dc2ec85d70ba243cc62383691df1101e05e80dd0176457c77a80e11ba22af40748efd0a22144c77d844b2e325d4c38e862d1e0a14f41828781108e371c203882c908f03846e88eff1aba05bc74a817f1cca013c42380f7219d18b628880dd01d23bf42898efb0c5a357449993bc908f02e402780f712610da677a8ed506d243449b3426d8a7a09b206ec0e91dfa3c0406e86bb8cda3bfa157cabd01d23bf40658f031b861e1c94f40dd9e02037477c80db1c5a038402b8ad11df5015e0708dd10066015c0748efd0a762af48ac80e71dea03846e8807d00b203a477e853b157a032c05e80b91aba14441d089331de6112c9bc82ff0a121c74157889521522264418884726d6371c1b481eb1d2205bc0288ec301fe24c2157c2cf05fe0164157928504423b548f18b150d7607ac0f78ec301fe3a421d0c5110896401202bcf05161e01f402c80e91dfa14ec55e80cb017a02e46ae83051c16242c4848907106220ec4a18057200603841b481ef1dee3b0c6e88ad11d2200cc6e38efb01fe291c0b7851102ca596c1d097891fba478a362c5b91dfd0da66e883691da903767808adf15a63bec22886c51c5a037477a830505fe3c14779852520091b167808adf155e2b4c77d80e91dfa14ec5878abd0d8a242c58ac8311b852b4e0748efd0a762b4c4858aff90622bfa587c0e71de92bfe55e80db1c5a370c5574ad3957a03a477e80cb0ade144c71680dd1dea0c145694adf909e250606d8e2c8d8b2af40748efd019615bc28885e5157a03a477e8d5d1c1660fc7828f030d8a24cc3719722909f03a477e8f010a76)) (q (ReplayFast.packedGroup 6 0x7e40e68e2d1d8608cc6088efb1d220d7486a893086ab05d401d84cf1df2119c2da84b51dfe3bf42d2801700ae1adc716845d09ba37449c582331fd224a477d86110cda3c040fc895d042e3b0c0c4826d98223a4201dc4b51dfe05d477e85a5002e015c01d812b04da119c35b8e2d2a2212646ff8355125220cc6e3818f1ba10d562da80171aba1844309866d034e1754780426d807605d4a88803b02563c0c25a81751dfa005c02b846708ba482c2688e2d1ba203446e38837121e0d54b918fbb1df63c14289826c86ab12d46e880171b8e20cc4948eff0b4a015c24f83551e0219b43ee861686ab07e40648a05043500ee7818eff02ea3bf400b805708ce11b41aa836309a23f1c01d849f074219b478081f9043a4e843e691f887432a2c54886f7269100ee7818eff002e2dac36f803b018a3c047e785bb1d210d8e77f81751dfa005c77c836314c229ec2b58a8286c716e42df8f01079e3a421aac17508ce11b40278f03096a3bfc77e85a5002e16d43f3835506c63be427085390bfe04ec64580ed01f23a4476181e702d242221b1c057241638b42da84b5002e13446e88dc7106624a4308866d1f6e3c021aac7e702ea119c22e846d009e3c0c77e801702460d8c27095af06aa0e8477d851305590e866ae85e5297625bc867893120f50d8e09187e702ea119c236804f1e063bf400b84d1237a05a45468a9886bb141c28696f3018a3cd48a785de86ab299453586ed14cd05a60b497e5152d05a6376816884df015c1aa417582ea015c13783558a96160a137c26f09b637440ba805718c23be477f8efb06aa3c042a7858286ab005c2dc82af84660ab635f8e2c84df15f40bac05702ea3be42a684670b0908ce25f819c842b304476141759dfe005c29584670a3a38b477d81751fde06246e88e9103ef12fc2df819db012371a0baceff1f66374425f90f682534b64748403b94fe29f4542401782de005c77e81751ba23bfc74a817f1cca48fc83c87d700764134a2185911e3a51ea01dc05702de005c77e803b1c5a05d46e88e9503ea3bfc0bf8e6503ee3bd491f90790fae03dc10b821d037e073421a8ec3042a3bdcab88129033a3c747799407236e119c78292a504663b5210ac1751ba23bfc0bf8e6500ae05bc74a81f5043a108c83c41f782ea374474a8eff02fe399491f90790fae03dc0fa803b1c5a033400b8efd02de015c10b91dd037e073477b957102523b0c78e90ff280e3bcc23382ad254a3b520d2c5ff036a05aa01dc03b03b239941378175802e3bf40b78fb28077005c06f8efc802f05bc02b801702ea00ec0d28dd123ea22144c1833f043106960ba816f00ae085c01d8175002e05bc0fb81f51d2208640b8906723ae399201dc17500763be402c801702de015c10b821903ca07cc0fc81f7086a3b0c7808ef700fe069444291a7059629dc77a41a580ae05bc0ba821703ea3a4410c80171aba37440b88e65246e1afa0bac01703b23994137801703b239940d28dbf1d2205d477f41a582de005c9bf84b5007e078401d8d5d034a03748e4853124ed037678184351df214e402c8ef501ae1e1c06e8f0518921b848ed8ce9115e257c4a941a582de02c206ec1cf03be07840ec86e9053a3bd406b8e651d8603c40df8d5d0882167c7eb85111e0207ac06e4181a3221b54780861b1df502c602b93ee8077005c0b7803b09a24dfa01dc01704de39940ec816f00ae00ec0fa8216802f02c400b803b9d2a374200bc18103ee3bdc0fc8f0103e63b0c06280b11d22015400b8e2d01a201f40b7805727de0114149807b1dfe3c0c2ff8ed5096a13440ba85bb1df208547328e07007604fc233940f26f23bec2899260807700ec06280d1037e069490282ad1df63bcc225840c830302c474880171c5a05bc02b8eff1d2a05d46e88e6527de3fbc78184b509a20abc0c08ef6855f3be42df80e700aa034403e81ed055e3c048c88f05189261d48519084855f3be4068807d0cda085436a8efb0a263efa10acf0518921de42a44181887a2432058c0b1247e3994137816f03ea05ac2ff8167836a36fa058c1f502de015c0b38165229e007473280b11dfe05fc6e884d100f502c671681f502de059c8a78e650072595476181c1002e0594073801d0b6a03442af80571df201640588efb240a12d403d85c2816307d40b7914f1cca00e4b2a8ec303820594076802b003a00a402b81811dee07a483e8ef3062602c41b18c6f0429060618b91530f9e01720b3c5b5002e38b43eb83bf02ce399401c8181037e0abc781823d06ba454c97a83a11df20d5425c93e3240a264c77d855718910e8697a8f030ab6127477f8f0509861de4639435d855e38b400b8167030206fc7328039077e16d40fa816f132a0d741aa8449075a3bfc022817f1ba10d5678180571df212e49028efb22ce01146e891ff18920b9618c855722450abe0b38e6502de015c9f7826f84de37420c0c1f502de43e20b3c0171c5a05bc02b818127de059c0edcdd10066013c2da855f089a113c2258449127a3bec77c85c3303232320c0c04f077e005c716816f1e0608f40b3802d089a113c2258449127a3bec77c8c8d2b86144c25c87e727ba11846214167809e47741d640179dea38b4068807d02de015c6ae85ff055e0d549f780451dfe3c0cae6829d0f0e134477c80590a72059c74881751cca) (ReplayFast.packedGroup 6 0xbf48fd41dd9ba2075425a81db0a3a04820edd26308963f6c02b85e5281e499c630847d08f61fd477e80510e0e01940d441d5896a015c77f84c51dfa14742bf4147807639940e080f1105a20bc435883b033e00ec73281c100ae07ac0f48f011dee15548b19153028d070e225804509b64f6a0cec6191f61062e07786588313015c2ba983f0ef23bd41e38f0482eb53540d3413d827e04f40268fe2829712fc77f41479de61e9c77a412184723bf208dc5e50bb902be6e380cd2365029e4e883308077029c08d84b5002e136c2668eff1ba23be401d8e910b7e02bc77d819d2d8e38b447580df1fd2074c10a40af9ba23be477f8e910b7e0d54137403b807602ba073c5110b0502be07b804f015d029e01d804f014e03dc057c189015d029e7488efd1dfe051c780811b096a005c0738ef90b7e029c26e8dd106ba4e2c30c8fe918223b0c3188efb158e067428882ac814f3a4477f80e71df216fc08d8efd0242029c0a38f0103f200ec00b80571e0613840c782170bfe50d40ec81cd04e2381c7168ec3223e034496c814b05fa31240b9c55d0191039e08d8efd02423bfc05381471e0207e4027803b00ae133c2ac818b019216d48b48fc70f9a4ca4502817304e1029e25a80170166029c29e85390a6e15842b280e71e0a3be477d8ef509a237446fc882f106a20ec4568a5f0666436c7164121828e3c0477e811b007635740908e9102ea14e477c84cf09a2039c1514121809e03dc7e4818920f248fc0a087d706a604842e8882682eb051c78081f9009e3bfc08d801700ae05d42da85bf1df21124267855923721f34bcd80c9265228140b9c173072d05d60a38f01009e3bf408d84b50076015c6ae818b1df205d40f681e71dee3b0c07c81cd0d824794a1e81d524d6511430c8fe32d823bec1778ac70a2638b20c5c1471e0207e40278efd0236005c02b844909a215646e880d501920bf496c8ec301f207348f2943d057600ba0baceff1dfa046c25a80171fda053441689250c2a05d45b38dd082eb3bfc08d803b002e13740c78f0314f617fc11e8e070e5251920a6c8e510b6123400a814c828f015c01d81471d22010407b82af1dfe3bf4336864b009e005c6ae81d9039a07740c4907903ea48fc7168ec324ce05041a9812103b6223c84c821d150e120cb60861b0a463bea0a3cefd0a763bfc336811b028e37440c58174828f3bfc2dd81471dfa19b4325811b002e070a157cefd0a763bfc336864b009e046c01d80171f923a442dd818b02ea37440e1c4d1031e177c53d4175896a005c0ba41a1899e3c0a0c5c5bb03de005c42d89372002195476186190d8105d606a882d00dd010607b8041031602ba08dc03b02363bfc7e389ba823716d40d0811b1df200ec00b80571dfe3fbc6e884bf055e14440e18fe906aa3bf429c80d502ea428c477890b106e15bc6e3866d1c5a3c040ec947903f2003410d41758a22046c77c804f0076005c02b96c7091a3bec004925f00d238b4417817510763b0c0458c11037e3f247484355802e14ac28e8e2d04663bea157c11b1df200ec00b968d08960abc77d41a1823600ec6ae80fd01ee12940d08f091645070e4198017097e4e2c6e38efd0a5638b20d0c03b094a046c77c8eff137643dc25e87151e05046e027803b1aba44fc224847d0a220d54761811b038600a407680fb01ee3a440d0867b130a58a43e389bb1dfd06860f38449002e498c25784ad2c92455c1238efb0b6a031c29a8f011822186c42e886d11ee068427883cd05924cda08dc03b009e44fc224847d09461d2c00b80571aba0d8c08d96991ba20e84770869d1e0658a47f880c50a9a154c2ad89dd1dfa21a423b84c7266e296a1d0c05702365a6401d804f227e0e8434c82a0874303f407d804f227e112423e874b1aba58a435386c9296612ba1b1c03b009e44fc224847d005e3fbc3a5836308b2195c7828ed51dfe088422485110d1e374401b83a120861a4c88692631e023bf47bf866d14390e866e88ed50a22005c77a9577110220dc716890f0a56438477e43638892508a1aac03b009e44fc07c844908fa1d2c0e1864703a6410c57941c38bfe50a20bac0f9039a50f400694288077042c00b85a502ea3bf477f803b06aa3be41b18e9107420eb46e880d508920efc52c813102562d7456483cf0c222494494885b106630446e3975f28a2070a1e7c5b50b7612ac2ac8f00877f0d5477c84490b6216bc0ba8efd075a374406a8eff00760d8c74883a1002e015c6ae866d1e0215640fc964909563fc42da83bf1d8630447f488331b8e5d7c7168ed503b217543b98216877f013c0e680f922d650321d6c03b1fdd0e862628fef1ba10d8e77f81751dfa015c1b184c3098a3c0c6e8818b27dd0d8e77f81751dfa00ec1aa8ef9230e3c04336801714b204ac0c583a11ba20d8c7ed43a19df63c0469c8c5528fe5b821b1ceff02ea3bf426283551df200ec00b85d71e0219b40c48a5886bb005c9c58fe918221b0476143559dfe05d477e84b721ee00ee1aa803b096a3bfc0ba8efd0b4a119c22e84dd099e374477c82ad06ba16fc91f8e9086bb005c6e38833125220b442d82330c223bec3368f01247e257410a8e9086ab00ec25a8eff02ea3bf42d2801700ae35742da859108ce133c77c8355140604d409193ef08ba37449c58fe9125218443368f010d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c040388e2d09c6015c0338efd0a960332082c0711c5a14940388e2d00ae35749778fa72e32482c07fc4012c4d033628f8582811301c471680891e021554318937a811301c471681cf00e238b427180891dfa019c29291f480cf374406a8066811301c471680df00e2073c71640719dfe00ec7328017011237440668ef9097e371c0388ec30382051c0ce800a80e3022427180711e0218c47d884e3011201c47808631019a07e42aa800b037e3e5cb618ff2819b138c04480711e0207e402b83270aaa374401d8451019a3b0c318982901fe002c0df8f97036e06e4b61801d020a0af40c8841b0ec103fec14863103f21b4c7fd8a51032223346e640cd88a200ec73281c101fe08e2044c0cd024213540444121819a154c77f803b1cca015c77e800b037e07047618fcb23f63a440908f01305218c47f0842b1f5d0486068853b0b7607aa066c03b03860332071c057031a0df2066cef91dfe00ec73280171dfa002c0df81c11d863f2c74880e31e0219b406640e38c6215544d48ff2819b14e40f7818a8113015c2a9858480e3374406680679dfe3bec01d8e651ba200d400b80671dfa19b429d90c700e23bec2ab877d1e0901c677f80671dfa19b46e884c50a76005c01d8e65006a01a441b890f0ade14449bc861921ee374477f8efd098a00ec7328017006a01a4416885b1b5e3a440fa8837121e24dc336853b00e23be42dc865280e306240d0406780ae152c28e8582802b6024034400b80ce002c151800b1dea019c6e8801500a2005c351812113220b2c1678aa68017019c6e880151dfa002c26382951e05002e03381af0596374400a80510076399403880f11d8603bc748800b01da3bf40688039002e015c0578dc70a22144c4188efb0896459c4ae822d1e023bcc29d82e523863c1477b81f10b35019e00a803b1cca01c40778e9101e23b0c0768efd052e3c0c00b82931dea1e1c03390f709863bfa033c1fb00f2596c0b287e7047a2a8200ac03b1cca01c40778e9101e23b0c0fd80ed010a015c76a806703b6005416583c505a63bd4189834701c601e4b2d89f502c900560ed80670076399403880f11d8603bc74880151dfa034401c8089107a428c0f480e3831a038a0f4c4b509a201e477c965b0b6a388a0edc0670076399403880ef1d22015cc22406780ce06be6e880172539019e0ed8dd10076399403880ef1d2203c476181fb002a3bf40688039010a005c02b83c521fe019c416882f11ca20ec9548efb042a154c2aa8ef91e021b1471140719dfa00ec7328039010a005c02b8eff04da112c13780711ba202bc6e389910a2220bc1658855022e04542d28367035e3be429c81e91daa076c1e282a1048a40141898f05068e0a0c23d8719055a20443be90c6855b2a5c1078aee8507019438a8717035107a6028970508fa1a8c27041af8076399401c80171dfa3bfc136826f00e237446e3882f10aa04541b381170b4a20b44358991059602bc288844b0aa652ec2f290f7099e0a84b82869d05461d1430c803b1cca015cb3080c903ca508c9bb81af1d8501c677e8eff04da09bc03884d121ed04a622593d90bc901c677e8eff04da09bc01d8e650072005c77c82830a2204a408b885310b221ac49580711e0216e4336861080e3112c01d8e6512ba5d4cada8ec30c324ddc0f480711ded04a614185111dfa3be429c80451dfe09b4137844b01a2015c2d2847d1d3213743478f0302520ab42dc85bf0bda3c0474885552b6a080c3a2867d0192598477a983f0f0e1c1448542ad9dfa0344136844b1df214e41418511008a169423e84dd02523c0c74c82ad0ef21e1c7828ef50aae14241499426855b3bf477c85391dfe09b413780d1002e15d448589270fba1852094c5a50a223bfc00b80570cda17a42b58f01064e257417e83691d86063409442839dfa3be429c8eff04da09bc068803b1cca00e400b805701160e6441e88432146215c48781170ade19b42f48f0109260c9c87b84dd1e061e1c62483191de909be25b80ff1df109b677f8efd01a200ec7328039002e3bec289808b107a210c42b890f022e09b46e8826f096e130c2fe8ef91e0615cc14c86571dea1e04782426f802e00ec73280391dfa3bfc77d851304da374402285a501a2022c421890f0a6e02142b7866d0bd23c049028ef908921344b24848108fa50bc3a5932528a909b626280ae847300ec7328039002e371c05785110bca257430c81471d85085625a805701fe0a0c2e141db9ba23b5400b95f11de9004e2928057241600ec9eb80570076076c292920b08964bbc0258483042a1904009421580ae00ec0ed804b0a4a112c241920b25de085411c8013ad7e004a11cc599039e18d210ac52508962574a0d975283bb587456041db8a4a482c9eb925e83ab12dc77f40ff896a112c01d8fdb24c603fc7d381d51dfe49346e880450386120477e870b09863c0a07fc4b51fb616d4931844b0076399400b80571e0203fc76181db03ba144428e85230a4214940228efd1c5a01ec01c81c101a249340458481107a410c848815704d903fe25a844b1fb6015c07f85e50c5608541418efc842b157c25a803b02424934022847c81ff12d47ed85b524c6154c225803b0a3a148c29085251dfa38b4068853b03d63a4409080ff249a0114821848083d701f401d8e65002e015c07781ef11d2) (q (ReplayFast.packedGroup 6 0x49647e387db233601640aa81bd21f655c49d2405983ea004c01d8e6500ae5d040b6927f003a3b0c90681c1013638b201ecef91dfe006401c8fcb1ba212fc01d8e65006a015c0fa8217043616dc2de85b500263bec222853f00b2020c00b80d5007a01a42f985e9105a20bc472883b10aa5d1c033816d24fe00740768ec3103604647068679069e38b4412897b18da4194a8588b1117e245c1ca8bc32e824602033cef91dfe006401c8fcb1ba212fc00b803b1cca00d406a8069105a20bc41d88e300ae07d410b821b1aba05540338e2d18da419402585311fee542a033c01903ea3be40098efb0076399470685131d865d44276403d80263bec01d8e65002e00d406a8069106e243c2b785110a2631b47164039807237440df85b500323be401d8eff097e16e47808071003a615c58b820f00ce55c401e808e80cf019c0258e2c80e33be477f85b91e0200e46e885b501123be477f84bf003207d404797410032040c01d8e65006a06fc0098efb1df2111402c8083002e01c2047ceff1f8e2d12044c5b5003207d4044820f04d205aa044c5b500723be40df801903ea004c01d8057043a0224ba0816d24fe2674014802b01da31ac04786410c71023e77f85b91e0216dc2de8dd1097e00ec73280350b6a004c77d844500b2020c00b8fd31f8e3bf405380d500d220b441788e510362154ba38679069e045c412897b0bd217b445888bf072a2f4a044c01903ea015c2da80391df23bfc2dc8f01043a374425f803b1cca00d40df80131df6111402c8083002e055401e8071aae2019c71681cf1d8603c40388efd01aa113403490d7005d01c6217914480cf004c77d8ef9088a14fc00b80570016371c2a78fd3105a458c30c880311c64cdc279403d9df23bfc2dc8f010072374425f803b1cca00d40df801700ae00f4716800b015e153c073403d8076267493e801903ea015c10e81551df23bfc2dc8f010b6e16f401c8dd1097e399401a81bf0b6a004c77d844500b2020c00b81cf251e3b0c31c80f11fa63f1c77e84e1014e03543748069105a20bc472881b10aa5d1c1108679069e045c8b288250bd217b44a2869119cd00e62da801903ea00ec0c6816b24fa059a00ccef91d2236e403880190076399474880ef00263bec77c84450a7e016404180cd2d8e022442e88f7107613b427786190e3a00f4780861b1d86019c0df81cf1c5a00e404580cf011e207c77a82cb04420aa4ab68ef280cf07cc0f7803b1cca03bc0098efb0a7e020c00b81b91dfe12dc25e8efd1e060a6406f80671dea1f24716403d9df2004c77d8e9100320334044885d11ee13b430c886311be20ec43696c700ae07e401e89f31de604140a688031dee045476181b71f5e007401583ef23510456184843503ce0f442084105837e04540828ec2822b06fc01d8e65039e46447168ef50072033c045410583f2015c4f98ef300763994077919f151d00f677c80131df6111429f8e910032033424a808910ba23dc277871d10c6237c42a883b2d8e01c401d8e6501de016404180171aba3c1462493370eb23c0c14b8ed5007a207c11081211d86079c094814d037e045486c8241079a023c16381051c5904a6094841d2c9904a621a8ef708220f3416382c907f20c4c220412180b2004c77d8083007639940778445007a207c11081f90a7e23dc277871d09da186425a805702423bdc0f68129028e053680681d51df9051e01d8e65007a215441d8017037e073c08a8e2d0482023a094c43508220f34b2081b9003a28ba090c3e12c9902260098efb1df23a4400c80cd088a14fc24a80710076399407780590106005c02b8d5d2ca260449ef8c112fe607941c08f011d863bdc8a18c491e060a5c76a803d011213bc47c882104420894779854324f6458c18e83e124f210f421d8663100206e4030810585ce4462044c0572286004c6ae871d0111033601d8e6501de004c77d84450a7e005c02b8d5d11ce23ac47b8fe909de4f7c60897f30e3a3c047618ef72286022699b854307c2200450840719d223be40098efb0076399400b8dd1006a022406680712d8d03366e8814b1df102267488db91df101c647588ef1fd220dc70f965080333a4400c8efd0a223be402b80711c5a02246e884db0afe3c040f780891ba23bfc2df84db007639940098efb0a7e016400b80572ca2219484888ef2d8e12f478182991dea160494985511e0902260098efb002e07dc77f40719d22006477e851100263bec77c853f0076399400b8d5d01be073c76181e700e23bd40448dd1006a034c77f84bf0b7e01a40a6882c8113136c2be407181be012c29691188033144401d8e6501de004c77d8ef9088a0164041801700ae144c716804b18da4bbc62781bf1d86079c03880d71dea0b7c1748eff1de63b542df8fed044a0062038c1e7007639940778ef900263bec038885d212221b4478819f05fa186c78081f922921574782830506163bd416f8ef280e3079c01d8e651df2005c6dc965080cf015c17e80c90aa23c14188830b149a3bda01fc0570f0e1de477a93531e09004e01d80711c5a019c01f80130a4a1344094401380e238b4033803f00ae004c292809a802704147808eff1df216e41f38067007639940448ec301e201c471681bf002614940e18efd04de19b487b879709ba1864781961d18921b846614067820a) (ReplayFast.packedGroup 6 0x4ae5358b65190233045f54107ac1e041c3ef92ff08da06ea083c1bb08ce1f645c685ff102207ec008828d0216125c09581a7047e0dcc4589035055e041c70442af892e20442ff81fb00220a34085812b101e0fb40e98ae72d0e3362083c1a7102620443d987d9069e041c58382ae869f1ecc2c993e10fa23f72083c10729822284325930f18450a3624b87d9069e0a34a50434f869e20440e98a1f0bfe20440fd834d101e49643ec81bb198e2b9c6768cd91652119c9648152869f0dec24b428d841e105ca6c925926be51fc36887a3074a0a3483385b2820f1f441f995450852550ca6081ff020e201a16ed0c303a508e692c8ae4834305a408585ff00ce04340888239034209540b489930bfe019c16e834f19f619cc322924d19ae0d2c678815524b2338a0aaccf702aa18743b1434f93261bac4b842dda066264c3758be104aa48bca50423982d217fc03381110342043408582dd04722f6c37b84f484731914926834f04722bb43788cca84731914926823902d10d3e0b486f70bf509569ea8aee8343068412a97d70fbe1bc4656416982d22a6454983478dee264a09ec0f923ca073409e43318dd6285218cc051165d0c4e4c980110df62062188c78517a50c2e58086fb16090c26014938109490bf605e876d0075089617f822525590bbe40881d285d3119c1f642e7809e0e3c09d952d0d3258a2172c4891ee50b7e1a590de815f00cc05740d181a24aa2163c46908c50af6377876482a7054c39542bb80220ec2159c01114790abe60694ca819b1f6406642ad8f762292154d5a317290a5e0088b3c83c71a3c0f1428396da4542137c7a10ad109b60088b3484d338442f3425b822616340cc92b92d72491a11cc3810d3508ce12c852f00c908762d88ecc842b180c5e241d787f20ae4aaf841d034637ec0eb83e8841b0cfc4f082592dcd0816008864e83f7568c7e38b8480f71d9c3e6942d00f507de10881f9265107d600886fb0c9d07c6122834d193d06260c4810483d71f3c70b41e995ba44ea0f2c32712da17da0f0d2a72941077e9888ec12cb9076e0898bc483ab124472541d3a18a3f1c5fc41c38dd6264a0d7d423053506964258ae0834308f4beb419f97e629140a48b9a833b2d045ca418b99ae40845f0418980220ecc5e9411982322c120c0c3f92c4d059e08285ff29421ecc40a8cd702ce32440c08be102aa40841d992c509d2247c57a8b8d116619141fd901f29fa589c3a28c9519f506062ff81b52941059e40a8cd7020a17fca5087b30c864ec481f8167036a2f820b3d02107664b1448f8af511662664aed8cfa82ab5714810414d821a2ba20a5c5592561051ea0a858281cf1a047e38a34819b039c066412995b2021cbfb4121940e2d1a01ec38100223d7c6ef8f651c923c9c00584c50079046e6248c3a82331cb45ec411788c24e2208ac2711ced04162ff958881e30aac1a887c10cee1d5436d89550d9503be25087d32dd22222076c7b110d20fd412d40e380222a4451e85ff1459037e00880df01c603b43f68bd281db00441e085ff167d039e00886fb13a9038e2ff80df0fda004407183c10cfd038e00887ed2b462d1a06fc01101be0044c0640df8fda290a06ec10f160503362ff83b6816324bc46783d880f71ec43b38a05209e1f3403d40a387de0acc20c83e881371f6400882051341023e00889a081130594080838a808f011c07c81d3027501ee33d8745153a4274bc7877f2eaa4afc72685cf077101c6bc4811a80d300b4010826680cf2e1c1ba405981a64a1401b913280af10fc415403f9bb2378201ed15b1b8500ee4669150802b33fc6488c9719c5004e009801480333c447c286b51ee9005e78986b11eed004eb6f8c5a801700f4288800b0032133477e80131df6144c7168c6d0892012c00b80151ba212d401d8e65006a0354034882f10aa06fc6278ec301e2045c2d28b9d090500f600b80151ba2006425a803b1cca00d400584cd1dfa03540348837121e004c77d8537099e3c0c77f856f0ae219b478081f9007d006600c8efd002a374410690f68033015caef800a802b002c00a8efd1dfe134400c8f030073130c87b40199dfe002c268844900ae011403d818d1d220f3c01d8e6501de004c77d80151dfa14dc04180170cae0a5c14c8f051daa3bd418280d70f0223a495581ef03da3bcc7808ef70ab2458a00acfad001700640058015031a3eca00acef91ba2052c01d8e65006a00e40098efb1df2005cc05400b8016006425a80e30b85002e01d8e65002a06fc0058e2d039e3b0c07881df03c23bf401c801903ea3be40098efb002e3574b6388e710da00f405180d501ae067c6e88ef5031a20a49bf8dbf0302472414c9849034a3c1493b956f1e061d2c54a403d80263bec01c8ef92d8e23bc41b8015037e002c71681df03c2073c77e80190076399400b80572c7e37440c688291b7e00f4288809d067e4fbc06e403d8032005c01d8e6500263bec01c8ef92d8e23bc41b963f1ba2063400a81bf001638b4851890b11ce23dc0e78ec31dfa07d429f8ba30ae23c0401f80b11e05005601c80191df2004c77d803b1cca005c01e8efd1f9637442e1803501aa005201ec0390032004c77d8ef9002e3f2c6e88eff0466037c7164039803207d477c80130076015c2da80391dfe16e4780821b042e00f477e854f1fa6))) (q (ReplayFast.packedGroup 6 0x204c16587d9034e213433593cb03a62f1408587b308ce4ecc450897e823f08f400887e50f1e1e2c9904117942639da080c63f2761036606c83b307763f1c08240d99f8e004406c83c117c220540c440d99f8e54d2060c2dd03f502462ef85290bc1022604883b90111024697a94a100e302243a48237072e0d0c0388091287501c63d983c7011201c406c80770e9208dcbc0929b0bfe1f3c0608dbb242503662ff81e88183030404482370f661d241cb929b2f0204e417e92f500ee0f1c283802f020226d418480d8820316443d98803315a04040f540d98e924f0c39d83430e923fdc1ca82271cb5030611b920280e3022411b929b01121d248e987b30f9e164404485191fba01c431e970d224a47ca038c08905721d243e78237094e104c2ca842d100629e403880c081131fa411b80890e72045c0d38259078e03640444117878e022471080d98fbe4bfa044d4a1078e1f3c06c90490f6619149d88077035215f408e85ff0422082401d932901121c6c0038ebb023e03248cd811704ea3db41cf817c823f031c2fc411780ee191408e803b2652001c38d87b3276206a42be87cf078e03248cd82751eda3c4440a838d17a5036606c811729421f3c11b95a50cbe24e43c9411781b21f3c11b85910f66047c08b801f0e72115a08bc6e7022e4e046364117823e1f3c2ff8077078e1ecc9c28117276601440af411f8e9e049a08bc11f025e1f3c2ff8077078e16443d98fdd022e057e12c9212824f1f3c2ff8077078e16443d987f50e9a4dcc90940efa3520e441f440d9846e528439c87cf0bfe01dc2c887b31392284455a90f9042e036c06c977f0e9a2e9206cc237156a43e422d40ad815a2d2203bc3c7046e16443d98467024e11bc03b92d10fa6222494480ef094200a43fa965502be040419c870d109252847cf919d14220bdc8fa871101b101de164825d2ade0f1c0b086fb132619cc2ff846f08ba049c23382370b221ecc3e782b70fea115c01782b5072e075c1a1807705d208fc34a894f020a235c45d834d06da0dc419288150312038a174c23711c10ad60b082c908da1ecc1c581012de25784334919d05690ade16485ff08de11b409382370f664934b1382b6859305842c887b3046e1914b1382830cd2049c1e3899d0f9e23f426884cf093a048c22e89d9188e08d41f8425d82c20b243a4956f0bfe11b409383c70b221ecc3e78201203e3fdc0eb951525fe2e2c5ec8aef19ba2fec12e83b32d0d0b260b0833f056a16444ce81230f660f1c093846d02c208043e7845d2412076450882f11fba0c7215bc13b01f60e2a15ac1610b220a0c33487cf08de1174236812708ce08dc3d9824d139210946368a1100c25dfc7ee8aa9249a03ec0174239821604344ce823884bb042c086899d15dd08b637d92fe82c355bca504139805a04e2093c59108de4124233845d024e08b40b0863d027231dc0f593e51fe6133c3f694a082731d24345813882c30584093422d87b6049a0f9c213072d04e615b83be824f1644237904908ce08dc3d98127045a07cc09c87f50592097209cd24d046e119c824859108de049c11683170272016c0f987b3056a0b263e792e8856b08dc12e831b06760d0c646820b134907ce41f87f503e60972116c13908ce049c18b845d08de08dc8b891a9056a20fc62787f5292907ce3fa82f9059202ec8324127862e1174236859108de412411b87b3024e45c48b98a3b28fe08b488f838a824f11742c8846f0f6607cc7ee802f1bfe055c093819083e74124174835302ae047cb3681f303710d4e22e8eda863b1a342ff8364862f0c5c03c845d156e3b6a18bd04908ce2e4422e846d0b2211bc1e382370f660d4c24e84a106aa0c5c1ea8432862f482c8da8317063a0bc21aac7cf085a0d540db83ce86a741242338b910f9e11742c8846f0bc6055ca3f8353079f00bc8b997a286a71f3c2c885e30bfe11bc8248467046e1ecc508825d0fea3234926422d845a00ba015c02b0275094e11e835306920044ad18253266a4bfa08bc5910c86045a1e3cf4902710f1600883811e463b248608f4a877f181c39e43b98e92474a095c12b15990d7e1b681fa82c308dc3d9962682734bd4a5040eb81d62d6a093c4d12dd103ae01581270fae16740b085e109b20fdc7d7402b877204e42ff813f08da04e43eb835f02c216741dc911f077e17fc09f85b10f6600a40159703046e03aa1dfc3b902c21f5cb7484cf09a200740158b5b1d4a27d415243b9827217fc09f85b10bfe04fc36b89b6827300a40158dff077e405c25283b90e965bb409c43b9803a00a41dc43bf8b3a05843eb981706be0efc922820b083e4ad21dfc1610fae5ba4267939f29410ee63d886970d3a2d3a1dbcb0b15562bec210968716490eb608797cf1ced0e861d683a08763165c64243ad88e2117c8bf83ad248a16843e88405180d0eb621183a18e2652821ccd4a9102a0444548439785fa1f3c8e3803b0ede3a6a100c7cf0b320fdc32f907b13ce5074aaf88092caa080424c849d2746499c96a81650a121ccc3f88a38872b1cd4833437b9a5e1fea1bac7d3177505ce0fc8172845f021c720422d845e08b452a901486d326a49b989cd0b650d8e0fc979286bb164484d43558052007481291d086a354ec1b8430986125cca1a7cf731f061ad478742af8bd6538a146c18d2505) (q (ReplayFast.packedGroup 6 0x5840d6873c82c301ec33e942702c219bc27e82b282c31ec41f7841d02c10acea13867d290e0b0433794112e46544492e42518f0a568c2bc83b5042a43da099c74500c6041c3a580650d4204563f58f6501bf17fc598408185c21ec418e80810fea0ce407a87b10bfe037c08a83f70f9e279ca0e907b0cbe08042299655274650141c9925c822b03d409985ff027e1f6408a40df826603d412885ff027e0b843ec8e770bfe0364441829501bd04ce07a813284a31f64745820104e1020607a85ff04a203d43ec808105c208fc2ff88112b462f1415993c08687036406f43398bfe03d4170823f0f621f6431f874b14ba02049ab875d00c6094440895a3178a074c159934d1fc90b8607a80650fb217fc4cc813f05020454099c5ff04a1045608a80e381b2204407140f58ed218f43d88339026618f43d885ff24b211cc232869d0d4a428480f87fb01ea2a043fe96bd14620b82099c769026618f43d883398d4a4d5a099c4730ed20ce41f68769067204cc3b4824f1bfe496219dcb31056f17fc15b850e86731ec418ec6a50d3d01ce3df8072802f005c35786ad1e150c5e09f8114861311cc4dd42ef8dfa4e3cbb34161835a0582163c113260908f69738fc7183506ee24784b282bb58ac20a403d86120b1c43b801100be26244598065047e42fc0ae803d1226203c5f68bf1203643da0aec8770ed2017c4c488b3047e004485f82ee80bf584c1848811101e08f43ec80110a1e017c82581bb1e922ca4013846d25fd017e211979100be422c1e390f716520e840138ce480bf4d8c951842321f6057482c8f492b7a1fdcb32821314ea2acc02f874086131f444e4961285f31ecc18c401d8f9e0fbcad28cbd083a0ddc43489390cd206dca86801c85b71f4c250871127c65c0a140c37720e109fe6da852f18d9071e3d88b0883871e6c3d889bc80b7016c6e7417580b62d8205ac05b0169040e02d894281fb016c85940eb8386362a057c3ed0bfe02bc0a1968d07da02bc03c82db0bfe050c59c942901d600f438b80fd01f21b7c31d40af87da3f1c008810302ea0c24042816f0bfe004425a80792cf606448f8827f038e377497880ae82eb0fb47e385ff002205d4b3d82f90501071e08381c7014d0be6109920a8207004408182db18da390a0bac01102ea47d417c8e4682eb3f1c00896791376084c7ae8e4702ea06a2081c3ed1f8e0044081830985f23d740d4823d034e285c7b242f99f8e26ec2cc96790d9e5e0c91c80750ab2198406441039f8e004403c967b03220b6c8f8810285b75c649a541039eb23b1c0818e728503391c00180a703b7076c3ed427f8a263d7473a8ec9020707043ed403d8cf61ec43ea8709007a09fc67993930936508a01ec03d047a1c2433d87b10faa276c72c84712f2a509c22f87f722fe475417c84d1020645941408687074e53dc834403d8e1219eca6895570cf61ec43ea849b0db233cc01e8745208500f638495570db211a426684d1054239ac02482db0079040e081962904e60bf60c88a2885f319ec38494d085d307ec97181d285bb074c40888d685a7232c81a81990c4a487a168c5ff03f633245e28e3515d10b26122932129d909760ff825d19c650d487b42b986963a1a15bc811131222cc0d142b580664fc2134c011076a2f2a12ec81119b108de3d28fd919c21f3420e877510163b64ae542278fa20d6c2544083883a020c4ff41ff9f8e203c18341dd849e1d1433e866f08d207720fac1f505a20b4c6b441f59a8e0b3c6a441eb9c5e1d7c1688edc8387056c6974137826e05f208bc16906ae29c40e1826881cf17fc0da8271022d037e06f8a29076a17fc07341e9832e22c20ebc7fd0e75071e6428acd18fe31ec4a68bea837b198cbf6880a834707ec5cb835e82c3202c3a289b50c4e1fea0afc80f26c904e6331915e81df17a4adf8105069a235a06ec1bf02564ce41db808701b900760dc81b7003a03ba058c1991d6224540584083883a0fec0d182b913de489404983e903fe2942040c271288641eca0d83a12ca901fe518914480b7016c4d5880f00b501f63268f8f0b1e1efc24485f10b95016e7e3805b139e205c506405b80fe020c03e80811f8e27b409c89a300b6278c90b893510fa17fc4dc922b041e269a02dc0811f8e04e44d189ed00fe020c03e805b1372145c80f89a7038e24b443a858f206a232c4f4862313ee1f3c325955f138d04e6040815f1f8e27b42ff89b902c2278c28b807f00fa04e44f4858f0c9a4d6c80f89a682c304443009232827317fc06c80811f8e27b428b89b900fa1ecc80f8071134e173466089c11142271a040c07f00fa17fc0af8fc7137205844e389f711a2234c44f890310f604e44d3922b0a2e278c04087b30c7a3fdc4d74081810601f404089d71402538423989de827317fc4dc8161138e27dc46889651206227c03e80810c8204e450089d7243626bc5048a1b13be3c1c506413987f617fc3d8813882c317fc1f7841d0c5e0ddc4f48161134e3abc91d81898356201a0b0c9b900fe01f428b978113c6044ca5a922a82bf3f1c4fe41398a2e4e72097c7d90bfe20440fa4027804e584c37d922f0af1049e3b38b8c823f1fe487d94a0804f047c40885ff03f609140df8027047a0044165868f2e06213413b81bd03a5047e0df8027102217fc0fd8245002208f44308989023e) (ReplayFast.packedGroup 6 0x473421e80270b8a17fc0338fd9015e1db48c88a510dfe08241058e8d04aa06840cf80872d0e000c8fd813f281e0972057c80b064e1d0a032d1fb2c825b5c0e881bc8033009c3f68c29002e220c00c82a5053a59a4031c77f00bf38bc0f58e251c6d00663f68019034205a42ff8027110630a46438067002e08fc1b988b1117222f443d805f17f60d34031950f04a9018e01383fb245e08442208bd9072e100c8208cce80bf1fb42ff8067004e068411f8373116e252c6148757132500f6a1b87e1000500663f680070bfe00f200bc7ed0bfe0d0c00b8019000e00f603c82a300be0a9200bc5ff0686084c1058011004e264c19e9111087a300c5288a73091e202c3d083270e863e4400b9511035100662ff87ed0686083c092871d004e006401e82a300bf08acb81403d8bfe01e42a0401980220a9414e8079031e3e442be81a91e62003c73f8f431dde0bfc84f4017802e0062013c0270466009c2ff8065133202c401e805f00224d8c21192a307422accade847300c63a2c3ec8b5e80bf009c03280b1133217fc031846908e6094201ec1090162009c0328999007a018c02f823f015d017e3b480be807b009c01e805e817f018c2ff82be80bf02c402f8431082902c601380a1017e2724071802701be1da403289990bfe017cad183b5101e03d4134884517822e6408980b081c7009c33e8065017e1d2c3d880e3100e03b439d40e38bfe009c032899900f6037c56d84690ed2038c40795a3108a2eb401385ff2b4601944cc87e5131222cc1b781ad0641038e3de87b9177e2d4c55c86031761037e013824f00be019406f80270f6202fc33e874b0cde1484b60922c81bf009c03280df06b21674a1140df80ca0d64013807b0cfa02fc3d885ff0f5a0d9447f8469048e5ba401380bf00be2a7cb5e80df100648b206fc0bf153e009c03287b10cfa17fc3d683652c5211cc3a584690cde13dc4cc87d9238e0d1418482130d4614941a189f11dbe283a032c14700ca4d8ca03815c80cb009c06f869d00c9037e0a380e3004e11b405f80270f6217fc032824f0212097c0a380e31f261eb41b2962911fe018c11f80df056e43dc083860f0c1249341ae87f910920f54bcd414780be009c03281090e1e02fc3d885ff0e8a19f43378dbb01420eba071c1090bfe038c02f8027017e051c2be815d1662057a0aec05f0212018c0138065049e17fc07194e7017e07f438787d9086a00449b1842325462acc005850b078a26fc0a94147804e017c0a3936326964a8c55983a102b9051e013871700c601941278109047e02fc057816b00f2300c10982a3028e56bc1fe416b8fb217fc176415f9022018c032823f0bfe07ec8628bc5034622e448c815f042a29b4571415f8bfe07ec12e825b1591038e02f802700ca042438780bf0f6217fc0b58423041e038c3a2867d0cde0ebc6dd40e38212009c03282c1047e1f642ff80e302bd0bb61a1815e85831a9480f416b87f602fc44b415f80c617fc511850f102226240fd93152189042605f89c881eb568c1da8aba817f009c3d8815f0e8a0b0405f84250ffe26d4b5e92bf00ca03b629096c0817f0b04013815f00be02fc032870f0cb902fe0af80270f9e11a4160835901da17fc3e887b70f4a1e8c02f87d908e626ec05f80b9042606e40b580f4817f1f643e780270f42057c234847313760b041ac80ed0bfe1f443db87a50f46017c05f8fd110161dbc0d691fb224603d609f810928462b6c59880f4817f031405f42c1804e057c3d28f9f0f9e29a44da876d022903d607a87e481db009c0768027133201940af87450f42017c337870f089636ea0afc7d10bfe2cc42ff805f0f9e1f343e8810700c61edc3f289870fb2204440795a3171a1e140af8e091ae23362140c751203d094e1cb8a51017e217a116d563101106be403880b2b96069e280826e804f009c11641618ab262a2013cf491022203c97f8027165104ce49c872481031ecc31e81811465017e040805f1e9208b202fc2c10cbe020402f82810bfe084c05b405f8bfe0b0432f8081063a0b0433286630192466c88881af021602040d3833b045a0b0432f8107088205842ff81330cca004402f87d104f614144c485db0cb60a6c1a49109116608fc176836d1dbe4bc455141a7826602040d3823f045a4a8c282876f04a506be160866501020ce40d7821314a24a8c11641af82660b040b085ff010206bc0d3866306720d4c2a2973b00d228ccb82435387f25c54109880123f106be16086630cbe0ce419d8107035e1bec097842325462acc9e38e768677198c33282132336294485a43398582197c04085ff063b02dc116413381020fec09942e185c2466c8e3880b0f4615b452842e18a06292c4b942c1a6960a0208ad7af02290a0637d81af81024bfa0b0c08107de04ce87d822c822b444444140818f6217fc04083f706ee279c83d865f27460454032893311fe1b8a08ac9990501020608a8717010103d64c481610af102be2ff81070675020616081150dd21ec4099869f010203d42ff870b035e01942be8295110602bc15f41af81021ec434f80f50bfe18fc9ab84f9057e1f449b1842325462acc662865b2c4606ba15fc107057d0b0604082c100ca06b43e542c18d4604520b0c9130fb23824a548b732b45045607a87d920fe045456d869d00c604cc04080f50466)))) (q (q (ReplayFast.packedGroup 6 0x10e0e98ae900322b0a01fc67f258a2f9a018cbb9190a4b145664019829a07ea009c0270bfe006406c801303e63f1c51440139f8e17fc00c80d90022004c3748027132628a410780310e2e43dc0d485c90afa1cfc01f8c85199212242658bc5030e4ce41308b2a807f009c4c985ff00320364514820b042600c452880130e2e06a42e4857d00221d1433e873d1f2243dc40a8cd70be20d3a018c027006217fc00c80d91452083c4c980130e3600fc39f85ff01b2009c514820b041e084c02186e900b6017cb8a804880bf083c109820b088e466a02dc0270216041440a811324b232e2021c0270bfe1ba40fd8a51030644448cd90672e2a201c59587a30086042c08985b3295100fe01384b50bfe0364514820f0dd2097401f840300b6041446b836b0e7e06647ff88cf129249c4819405b820a235c5d0873e807f009c2ff80d9145201e4109820b00221ba4b8a922d207e29443d0880b035e0eac18d80af2cbe00a40b6803f0216010c024c81519f60aa45fe8c9509a5010e67381d3118607ea01fc0d905f900c62ff801901b2004c01397af1392220c3d287c5068a0a648888f9f1452294410781830da10066018803f00320fbc20e97af13923abc1264019803200c47e38043009200fc2ff806d1fea28c402f805b23ca168c09f838f050a503c040836300c60a6a036c3fb0412084417086632222053a031c5ff131e017e92c80e680b717fc1a29111027247ec104940f027e039a024c5ff016d00fe0218af1004e00c47e380190bfe28a4009871b0086264c25a805b04ba4a0c01f84dd04e64794024873f04120844528403f8062010c94180271f8e006451480130e3600fc35f84dd04e500fe01880431f8e009c00c80130e36264c02f84cf007d017e013828b051e3e4471c805f207d00fe9418027145212d40bb84dd007d016e25a802714520fbc20e97af160e2724441824d25061e941478345053244445288f9f091e073c0bb803e809301245bd8b47015a274a024c10d2d0e2e6c5fd8bf31c0a19cc0f440438032004c7e385ff00621c6c26784dd04021f3c4e48ab5072e300c05d8211008601c42c8846f0bc60be4646829b249a5f0c1ce90668087009c2ff912928520eb408786491a5e060406e40319f8e084c1cb82130416294400980190e36010c0138079096a083c2ff89930426012402d823f052a0a2ca6a888300620fe4b8a845b0806466c153818305d2097440a82a917fa42ec57a403180163cdc44192a30426082c0b785ff086a01a42a2816d00c6201c40587a123721cf401f830f0ed64eec0188e9f212a0e22031c42523364ed495f868500b9016e9518079004e132481f820f2672082c02d81832222220c031405b841e4ce4951820b00b606bc95e806380c60a6a02dc41d139204540d3880a80934a8c00980190e36010c0138079096a083c2ff89930426082c0b787f50fee1d2499c80490882201c4058295051e0cf488887a30f4a04e41938559001600fc187853518d200dc186903f023201b402d838d105e102c41d809d1f3e0d8493f86c1268e24fc0968e931cae04a4068409d97f609145a44049841e1d2499c80270fee4a8c00980190e36264c212841d257a0124b918731207e017c6b189ad0516019635a800a80934a8c03c85ff00920a6c470877f2eb9012695f82310e85010e03c8213041e082ca0894070a9e424c9b18a730aa2060c402843d315210743d087490e863e44387829a8033004c01380a10e2a1c5c4c98019035a084c2be81a92d7a26d401d8f611f225c8c00586b51ea1006600987170e2a02840138a29003202ec05c834501c2084407481a9002e1f3c38b87b10bfe1a8c173829b2f860ac200cc0130e2a009c38b8397002f15f40d481511eb9004e01385ff0fda004c3d887450cfa5e5ca1380170686006414980e1144a220c1cb81dd08da1a7c0878316803317fc3f680170686009c514801301421d14a948e3d0f62264c151834523920e5c94180190eda29441048aad04e62dac10e4019936a5c8c08d4017802602843a295291c7a06b410989b5002e0a8c19e843d064e202a00bc213002606b401d96bd284e19f4bcb87450526063c44182b324b21c3a009c0270fda264c2ff80171e920cfc3a49715084a109c57b80e1072e466c528850120720a1414e82570032004c1a1807908fd0066b918160802f009c3f689930e3a17fc21a8017003201244418f3b00ca0274151966900863924133876b019e088479393311121027611f8f3b051208ac3bf8ddf286e3c9c069933111222bec5968b3304524f9a032cf3b054a0a7477396690efe39243978f268093006400b87ed004e0d1419e843d00923b9c8e68c03072e04643d187a501623e441428fd9003e00a4032809d081e3b5c58540b185420a341d140498032005c2ff8069050e0124724843d067a0d1401387ed13260e5c0dd83970fda009c7aa811b0eda464452886ff1ed2082475585c70349006600b80270fda264c2ff8019068a10f41cb80b100d20a1c149800b0d6202fc062820b155a12cc0d093611ce102fe1a28a512222123c62440b1803247341a280270fda30a400b80b1013a59a410f40b1a39a10f419e83450fda321c013899301623e4400582a10d6202fc009880b091e457a05fc7ed000e321c0138a5104120954268822e8163300c3d087a5072e) (q (ReplayFast.packedGroup 6 0x1f344c9867719fd017e02d80570f8a17fc3e7805f19ae28842c594492bed017e3e787c500be162c66b405f8f8a1f344c99501116257acac58a2880b71f143e886c2803b1f143e886c30f8a1f344c9801d0f9e016c5e28cc919e2017c1988ce680bf1f1402d8cf1190a1f3c6648bc50f9a264c3d0805f2f2e1ba438b908f18bd017e3e2805b190a33c43e78cc9178a162c02b834b00621f344c9801d0bfe1e64595805f19de1d14a50869f15d20b4499c8113010e08fc00192231d99017e33b95e92942258c36d801503a5016e3e294a900b6004c01f405b80b61f143e689930f6e017c031c0152941017e03680ee80b71f3c3e288d880631f143e7805f0f8a1f4436180310f8a1f344c9805b00c601c412e82bd190101c63e294a10f6e1f143e6899300ae1f3c4fd803100b6018c0098673069619348e280711719018e02d87c500c6205465c406380b600c43e287cd1326018c12e8c810ace122426586f319c5018e02d87c5177a1f1402b805b069600c43e789fb00c619343e287cd13261edc5c68677238a01c6274815280db19dc5c640638f8a015c02d864d069600c43e789fb0f9a264c00e87d10f6e1d1403187172a52117c71e932b205e09bc35986ab1e2d018e3a287c50f9a264c00e87cf0b9201b487b405b80ae0d2c01887c50f9e27ec3e68993003a1edc5e2960b0ce619dc6738cef00b6172462f857d03520b9202dc7c50e8a00743e787172d7e488ca94823f03ba0b44b0682c480631f143e789fb00ae1f344c9801d0fa21edc018806300fa01fc0388bc500b6336a03fc9fb193a582c5e440718f8a1f344c9803100c601f402b87d10f321e940388bc3179a01fc1a68b9b010249bc4889035219a064c7cf97d481030d345cd888d140d01fe3e287cd132600c4031807d00e21f445e187cf13f6015c3db897912324e349378a292b16281a03ec6730cee33e2038c0570f8a1f3c4fd95f712321f1400e85a72951018e018846921ee1f143e780570f9a264c3e887b700c627ec379881519922f4c677848906962922031ccff19e22f8466b8ce30cee0d2c2d640318f8a1f344c9801d0f9e1d1c018806308d2172466b8ce321ee33c4036c4890f42193403e84e303ae3de2031c0310e8e1f143e789fb00ae1f344c987d10f6e1e840318cf117c2335c67d8ce3069619cc32695f70ec6471448c8a2909c649bc39d945f0eda1dbc8c6406380621f1465c40318f8a52a43e28031102a3f32018c7c50f9e27ec02b87cd132600743e8806312e220543e687cf08d217243e28c5f0062266440b8c3080631f143e689930912015c3e88bd319b61f3c4fd801d0f4a17fc5748031022608141578e7b1222013ca2282d31f3e074a031c6731416097440a805b97a657dc48c908c80af1f1408240558f421e8c2e987fd2479010e3e294a880632ba41638cda803b1f14a5087c50f9e00c400e89c504e226ec03c8043124617fc05387d1101a0d2c3e6899320960fe4b8a833f041e084c2018425083a1f6c57b8a532952044c1f580a9047e23ec14d88e10e9e53bc558401d8f9e1f14138904b0062010c49185ff014e1f44406834b0f9a264c12283eb003a083c0ed401d924619cc37580a70696437c164801d0409010e3e287cf137617fc05380310f9a264c0218469002e00fc138820f0fb6004c00a805714a6015433b8bc519922cac03988751ba501563e787c5102a412a021c03f0f8a1f3c3e889bb04e21d3412c84c8807f1f14a5040318f9e583a00ec23d0bd2308200bcb370fc500564e4841d002a005c31792c7041e0fbc87d80130bfe1e947ec8f9f022a5c5493f888314d2031c33181bd0586487469c87f5003e51140c88079053228dc23d4017883a0054109820f2f5e004c00b87a51fb23e7c67081b700525c541614017883a0fbcaaf8807127205ca00ac013002a005c00e805b083a0624aaf401d9fea004c00a80170bfe0074317863d217a5c641b48638803b10741f782372459005e044801c802b3f1c20e8013002a1f3c963801707de07840994017802a5694009841d23da1f3c601822d003a5ebc10882270952477c0fb89f326de1e7c0518947039e11ec0558436802b3f1c0138a292f5e10741f78013086a0bd400b934b1016557c4f795790b524a0c3a987a3236e264ca0f803110d258840e681d105960cfc4fd811d08f612d412e803f0342231446c864d002a0e64082403f9cbe39b473c8e7d1d020c0c0ba4031883a005c40583ef13de0c7c2d480131fea1dd200bc5ff036a192c7e3802714521074009801710d206ac40387a50f9a3abc7cf89fb0762064c0e78db508f612d412e8621125e248440a818a802f4a0c0138a2905ea1074bd783cd0bfe10d487c8363042e01fc09f810f0196036c2588e5f1cda370473e805503da0c0c807841111b6237441888ab016a5ce42b183348027004ca1780130062084c0138017145100c63e68767100e10ec20e904f0d0628140f291f8802f004c3e68767100e10ec20e84031806413c50291452f3a009c00b8211020a17fc06c816f007e00c409589e718fd00fe2ff816f007e0c945f08af517fa17340548a62807f17fc06c816f0086279c9418ecb212a00fc604404381b2205402140178bfe03640b787cd0ece201c20e904f004e0e5c8fc8997002d017e46c8fcc80b73abc90440499792335c59082df199d) (ReplayFast.packedGroup 6 0xc2c3da86fb0145015e3d887af0f6a058c097805680fb01b43f987ef00e6002401e80a930260a9401b8f9105e61ec43d7871b096a1ba43cc87b5017200c44c9827507fa007c03e8099016635dc02d80b10156205c04740b38f5e1ed41668d6b00b602c4055832b011d02c6107950a813302e403687f30fde0bcc25a80530f361e643da8d491a96351c06c805b05fe01bc41680992fe211040098427042625f4129409991ca016c3cd87990f3e1ebc3da879d0eea5da440188c9017a14d42ab8d551a9a02640818d4f19465b1c1078651052d01f603687b10f361ebc3f787b50e7a01f40588d491a96356406c8781033a01bc67d8be105922dd2058c7ef0f361cf403687b10f5e1ed40588d83033a091467d875519f102c6166809b1ae900de01887b10f5e00dc38d40ab8f621ebc3da80b0806f00446a5806d1aee12d40558036816302c461b40ab802201b43c48d76806f476441b890f106a22b401b87b10f5e1ed41548cfb048a267c19b80b32ef101ce01e8009015201b402580111aee0a2c0088d8f006226c4115806d30261e1c05b82cb00e602ac1718d851a4a0c0c4e540b78f621ed4b8140ab854e1ed43d787b100ce004411f840308524b8c5fe4073851600446c787870f5e00c44c98de50f6a1ec4033827b045608fc6b582ff0156100c7348d3d0f5e1ec467d867300220e043f887f32a862ff485f90b11162064c0f380f3206a01cc66b80fd283614dc29d91bf04b902ae0088d6b0f361e643cf87f30f5e1fbc1f283a91b0a2ff41e88d43255e202468d86310e81012e1158009015500f600480a900da1fcc3d787b51a16344c01e8d170f0e012c1158d0d0022396c047404b816e00f60548d1300da342c00487f30f5e1ecc3f787b505163434682801100b63e4468482f3059a00f468c8323050a00c400f802915f6032c02b403d8f5e1e04007c03116650026054806d0f621fcc3d787b30fde1ed401e80cf001e002468b8d130d8e1c441458d191a1a0bec682878100b60aa404784a50096032e1b5820f1a05002600782cb019e02a43da80090d9a1b1c388828b21ee03540658da51b120c1406c843917c5032e3d787b50976366c6c383050f0203645f18435011d002603680a93026003c16580cf007a368c0688dad0db2366422a86a90f6a363c06c806f105a20bc472883b2e8e25dc6cf8443001248d40658d2a81a31e6c3cc87b50ea60c143c086dd066603444548d57106226c403780d91b1d003e13c80cf007a02a43d887b501a6003c36686d91b4636b406897031aad03463c083050f621ecc04d84b508f62b542888f4d1a55026e01b87af0f6a1e0415483050f62267cb5b8245106e33ec48788111c15003e03680a901a6604c13c80cf007a1aa43d887b50136368c6cc950908aa14e43a997032402355c01b96b7105a20bc472887f2e8e367c91a80d11ae6003c02c84850491026e3638711051643dc06a809b1b3612ec6d240d59366354204dd0f70f621e6c3d987ef0f6a026c6ca8d890a8e0364abb847b105a20bc28888e310764d9c69392350e7636742c3844509de1c7c6b7409b8f621ebc3da84bb0f02026c6c340d3819e00f405487b10f5e1ed468b8d130d8e0a2c68c8d0d1a0a1e0404dc3d301363252067c03d015201b46c08d7d1a161b346bc84bb0e2243da01ec0d300da00f468580a91afa131c87b87af0f6a09f46bb80cf00b6023c24f821315ad034e036803d01521e0c6be40d18e6e161a067c0a90dd201b401e8d0b1afa131c6bc853901aa1aa43da8d7701b2442c0378443001211144178d7b107648d469180cb80da1ec43d987b504f20a94b8194b105961444046403d8dd21aa4054806d0f621ecc3da80cb302600f43bd87871b4a1b646ca84c104f20a946c4970301b20b2c6fc882d105e239441d97471b3a112c91a94b1278a349a01ec03d060a1aa406580a9019e12d40688d8901a636444ac895f0db2239441b8d872e7200244bb403d8d52032c05480cf096a034413c87b500da604c37487b11b120a94069895b12be22a441b83332e72370c16580350079034e25a86a900621c0a068c7b10f5e1ed406c83d31bf2026c1cd8834819f1ec43d990f70982131c6ca913f0db211ec56a80511b4a144469380cf1aa1032e05487b10f66344c3c380cb21ee12e4687847b15aa44fc36c85111a02014468c8d05019f0c147a640cb8152344c3c38d150dd202a43d787b32b5e412a05fc6eb068d02e603681f51a4634741668d20816f01b415240b580da0a6a058c24516ad02be0b88080815b023c40a820481531ebc05494a081571e641fe40a98f32505403687f301d2053a053c06d0fe60d02051c3b515f102766ca84bf1b4102060188a2880ff153c2ac951080db01b4bf84071870e575a036c7991805017e3cc87f323f1016e3da80d90f621ebc0668a2880ab1fc43d887f30f5e1ecc3f787b5027e015202bc7af0f6a2beca938b1080ab284c1bd4043814a27841de8992807f07ec8c281d28063009cb09401d803a009c01f401d8f8a1f343e787b71326015c018801d00aa016c1a5805f008601b48938677102a3324673858b08d2214462f8957159d01b6021805f00b600c400e805500ae1f1489387c50f9a264c37587cf0f6e1e6440a94a1199204042c58b0d1655017e3e28cb90062007403687c500be33c2036c0550f8a))) (q (q (ReplayFast.packedGroup 6 0x1ecc3da879d00ea006c4dd826d0882450c0c685e08037002c02d800100ea00d400b800b00b6000403687f30882029c8a18fef031a00946d38d331a7e156c00d85c71b2d00d63d787b50159005e005801700b5002e005800100f2362c01a8d8f00021ec43d787b30f6a1e7413885b501d65c9c07b911f022d00d600087990f5e1ecc3da879d09ae362c00b82710b6a178c07580f72e4d005e03c8000801700040058d8f006a005c32b8d86802f362400b90f6806b03944cd400ba1ee002c019c0010f621eccbf54017896e362a005cd87097a362a004c05b1b15000601e806d01520004c09803721ee00cc00487b10f321e7c3d987b505360a8c3748711002e016c6c4800b0f020c046c88035105a20bc41d804d1b1a200c1d38055037e012c95281d90a8a349416597588097016c3f887f30fde0dec028804b2505013629d804c80a3016c3d780af1a7900d60548009006600dc000803d00da0a6c15186e921ee1c4400b805b30261fc43f987ef0f6a370c0358d25006a0142026c05b00a61ecc80181031a8607bc09e8d3d2cb6012e2da80ea802f08fc036981300a61fc43d887f30f6a1e740b7806f105a20cc41a88c7115a012c21a84410426083c105804d1b12002c3c083011b220cbc40180170596363431985450a7606dc8018d42809b00c403687f30882083c109843502de43dc3d887af0f661e744c983cb07920d2c026805906e222e448c86b905b20dfc141404d869601b43f984410f361e643cf879d0ce649c44a283eb0036065c0ff91f9084a198c02e8ca2809720cc463816f047e1ec43d787b5102e012c0b1881924e2253c45d804d025e0f241a5837106961ed43d787b102c61ecc11e920f003501363da87af00622d5a025c7891b1100f63d787b5055201b40548001302600dc87b803300121ec414d82a3047e1ba4388804b011e002c180803d02de01bc41a88ad066a0ccc165881319f6264c05b867304420b24c32403d8fe21fcc3f7804d007a0dea026c7b10f661ed40268141027e15140ec82cb056a3492025c06d302643dc3f887f30fde1ed421a804b00160c0419a88a91062370c035806f1a4a00d40b7805190820dea025c7af0f6a0aa43d887b30022016c1e9817d0df6083c189834b28be0d4201ec031144d005e2ab805e800302a468980330fe21fbc02580010f0e345c00b8d0d00ae14ca000c033007a01440258d0100d2002468383010152344c06b80370f621ecc19988af121e01cc12580010a22144c89491e31a2100063f9806d0fde012c01b80a91a2600cc06b803d1a02014403480091a0e0c0419988a7107622bc487807305ee5b4c0468df30a6e000468c8d110d52507a039c7af0f6a1ec43d9970516661444408857680d31ec416582cf0ed6342202bc011006e43dc3888d010152344c019806d0fe61ebc3f787811a32507c17b8d09059e015c40a80991655005e01e8d0d00b602a468987b31dc2343c29c80371a2a012c68080330012341c180806d0f621fcc3d787ef0f6a4484894970523c60b2c17b8d110a260aecb6982130882082c3c09155002e34642ae8b3a8097012c03480a91a2648d46888537007a014401980091a0e0c0401b806d0fe61ebc3f787b51a1a01cc171808b2da6023c288807c811702a401987891a2501f6107846b088101ce00880b100ad01a601e80510152344c01987af0f6a0b2c0258d0d01621e24047404b80b6343201ec009016900de0198009015201b43d887af096a00dc6898d0700960a7c682871b0d52088c6808ad50079012e25a87b10f6600dc0548d132a26112401ecd0f096e345201bc0a9006e12d404e87b10f6611ec05480091ac200cc3f887ef08922b54a898af31a4e21cc6a84037896a00cc00487b10f6612ec26380371aca357c23d8ad51dc2195c2888d1f1a8a359c18287811e9900de25d84b5006602a43d887af006e26c438d86a90fe21ec43d987ef0f6a11ec252951300a23b84016844b00d2361c299809705c603640a18d6d1a62429c83990ac806f00cc26284b5001201b43d887af053e1c6c6a986a90976131425a9803110e20ec3d887b308f614449b38d9715aa34a2019c009015201b43d887af0f6635f46858d5b302600dc4169081006612d425d84c71af2360477086570e363524c02972a806701b46bb80332f92016a019c03d015201b46be8d0b0012356cc098033006e20b442d87b30f6a01cc14d804d2772511407b8d41232634ea01ec06d1a5a00f401897c92ffe01643d9804b0f6a1ebc0908a21015201b40048d5b21ee01cc00d838305360a8c2c5823f0e2228fc4c9407380da35da02cc7b10f5e1eccbfa8cb0809701b40088d76807b01b402d8d76806700dc417883b00da00cc696817f1afd00ce0b7806d0f621ecc3da949d027e06fc01e8d230066022c2888b38807b05bc3d987b503b204fa01bc06d0f6a00dc03780d91aed00de03684c51afd00260548009007a00dc02c806d054a3624008804a80b301b46be98130f621fcc3d787ef0e360a2c25a8d891aa2476400888351f2222b46b782f305fe0b34197843500ad00de039806d015200f4c0980090f621e643d782a50e3612d401b8f9100fa028c6bb8d4b1ad6026c8ec805905fe364441688350e3a0c8c85b88ad0eea5da411293f7018a4502051c06d0fe61fbc17987af00ae40fc04cc7af0f62) (ReplayFast.packedGroup 6 0x363f494a100ee1fa4006808100fe5bc42c8801b08ca1e94b398213140a3a6a03fc07700363c24344403781f2207454d8144801b01dc00d8f0902de003403f85910b624dcc01b813a80ff1fa400d847301a215f48248081009601dc7538f5d02f23fbc6ed4077805641e201bc0fb0d11006e236801b0056164401b872902624b4488f8c8b14de01dc233871117260b6c03f8378806f11b401b407981de035c071824500ae0dc440a834b0621015e07780d50552537404d403780361fa406d80ef021601dc2338036802b036c07786730d2a253c45d8371002a027201bd4a101ae038c3ab8245129e22ec00a88f505b9006e3f4807708ce00ac2c8846d133a03bc99c85ff011a036c33994a101ae03b40718153010e09143e780570036000c10380370f1203343e7807918060a6a046d24d017a1fa423680ef0b22267403b84670942447c537871104060232035c69500bf035c07680e302f60b72015c02b11da00ac23680a12942241402f81590d3201aa050d4a1014200aa08fc815019900ae2ff92f5023e00aa091c24501c500ae97a94a10056493409a8123078e053408587d7024e119c22e8f35050100ae926814f0055049e077801101c6035ca5082dd2796040c9518127000d053ebc2844914561dca0a6c051249a05340ea802a829b1f5c2c883c7006e0144926802b25da222c97593012805051ebdc8b8c8287004ca50414181a215f4722413d841e020209cc8050ee2471a097c7cd01b5046633b9477267d014e3e8917f00a50146a508051002903a62c8937308fd03962c694a881bf1634818959e8177162c2d54095816a01f640a80b880d74d8c95184230eea331455983a501760a8c0c695cc805f025c0744009805e02542be8475027201f4004858501ca552c3e985910dd2022403582a4805f01f404a858501ca15f423a851d08c2552c7f3813901de046c0049749281200bca0493e90c86037c9aa87cd00d201ac132409588ce01f4a03408d96c62e3433a80d703c203b40718153048a0464079860a805f02f42d980bd0dd2043c07c87cd27c600ba03ec6f50011019e05e808c808f064c0874009aa325284a8c813901de02fc053800708ce504455680db0ce611bc26d85ff00ce157c37481410c8a48bc10793dd013602041a181a100520d2c0978165012a01dc19f807d01720024075813d2e7e055472f8047012e043a0a0c0bf08ce322406d86e90156006c04a8f49027e2bda00dc01b0ead04fe19f94a0827b092c14f82f104ee3e4209cc46d151104de0858133812e02f42d9412f81164c7c3ab412d821200f40d8810f011a00a4b9d40018f9a20140468771000104ae02780fd002d04a624490f6824317c487b411b8df243da08cc6190371005e31a8016822f18dc00b410f8c72005a086c63b002d042627e8016820f199400b41058cc6005a063c641002d02f631e8016809f166400b4043841a010a015c04f005500d63a3803480bb02f4063805c80af015c1fe4103848a42fc45b88b112ca232c080c34d03bd02761a6834b013903fe40288090ea64bea07ec65f002d03d6085924c81e714442749009002d00c601897bc81df00c4819404580620112004c031001101260188048808700c4021401980620062076c0310e7d03ae018813681d300c411c40e78062059a071c0310209037e01885c081bb00c451040db8062264a04ac0310129035e018903e81ab00c464a40d38062517a068c0310351033e0189096819b00c419240cb80623f32062c03113f102e60188cd6816f00c45f940b580623322059c03116f502c60188c90815f00c464240ad80622ba2055c03115e902a60188b2a814f00c467840a380622ff204ec0311735026e0188be0813300c459040018002142204bc593002d023e4388016811b18cc00b408b848a0dca000c001075d01f600080fe80e70004589406f8002589a036c00114210186000806080d70004597406980024ec2032c00114ad017e000962e80b70004a59405980024d5a02bc001046901560008ff680a700043d6404d819a0132028c0011119013606c8a28809717fc06c404980922dea022c8790392066446b40418216030201ec63f002d00de0008318806b031c2434033800236c200bc0171f8e511ca9c4027803a272200bc0171f8e0c1c4078016804b1e442d5401ba68a364a00bcfc7004e338a005c1c70005002667885f519ad00063ce87ef0f661ebc3f987990fe200040058009002e01e401284df09aa542400d80170002009426f800b00da01e402d80090f5e1ecc1ff8d911aee1dec6c74025802e000403c800900161e6c3d787b3004a010401a80332b5209c2019c0170002002c03c805b1b221ecc00b8001004a010401a806d00f200243d887af06ae045c01940358002005c03c805b0012002c3cc87af0f661e7426b8711052236446c385e300ca17ba012c001002e01e43d787b3001200942da8270806736043c08da2804b000400b807900b603aa00dc5b50bc6056c0208d371a622904be2801a802f43dc004800b00021ec43d787b3004a011489f80172a12001c6cc84b71b45009600587991f8a2012004c00b0f621e6c3cc87af001200946d4800700661b72012c0090066005a004c00100f2002200dc6ad1325005e00580010f321ebc14881c28017005c005805b000201b43cc87f30f5e)) (q (ReplayFast.packedGroup 6 0x43a001c0e3000617fc000811f0bfe018c001808100960024a508001218603b4073881511724b1405e8097026621ec04d9373071e07149518053032624cc087400382a6191400080810bea0024031800310ce038c0738815012e006409988b71162240c46580210afa034428a84e300ce043c91f819b03263ae47b98fff029204a4201809b154a036a010c0010102002407380970c8a4dcc071802f102a528402585ff08da4f7403980eb0309000e03188b300060066040804b01c600bc8614003810200240738001814e52840018001023a018c2ff81fb069a050c5c683cd015e006406d87550cee00845e28023016a00fc274858d0c3e0464325934b062100fe00e804f00da2782011c11d0eaa19dc0108bc50bfe07ec1a6858b0f7e25ac4b180428043002471080bd016a1c8c056401980060294000c0190042000405a800901fa013ca78847a8003008400194a10bfe07ec03180ef07f243ec188833f069a00045e2847b2be602041078629047e008a000c143171a000ca5085ff03f6018c07783f921f60c440108a050f9a006419f834d079a02f404b800100da041c08280c90426013401f82f1047e327a01fc081012e02f40428093015a5c640239028804300640a18b8d000652842ff81fb00c603bc1fc90fb0622036c05f8021069a1f0418a8bc5012e02f43aa83cd269e12144a2894f09c6232c4a888bb021e13ec0c98fff070a0104099402182862e3406d875501de02fc00c85ff03f6018c05a80cb01fa013c40493a9090a100c4a284e311965ab4086401982862e3407780af0032036c05f8755220500660a18b8d000652842ff81fb00c603bc1fc90fb062202bc33a834d0f9a00641078081009a008405a8009178a044496e402189d2163c3e18acb13d6471200cc7cd02862e3400194a10bfe07ec03180ef07f243ec1888675015a0084b438019006202040048213016a04e42c787c313c9008603187cd000652842ff81fb07f20cfc1a6804d0882208c1098403016a40ec09c4003a94217fc01080d90102018c1e6801100d6050c5c681fb015e02a45cb8311055600fc03b820f015a021c00182d7113a226c45a88cb12c223d490f87270062064c0794003810e2e3415583cd047e0dac03a83292c2e027c16a8e310006226c1c389611c2a1c9c8f880f701e650a203ac31b2dda036c0e589670db500fe0578143171a018c201965d11a2227c4b286db01b61f3401f823f2dda1fdc1098b592336052ca41403f85560b5c043820f015900860358143171a018c2ff81fb01520d34155803f0042036c0ac831100ea01fc201898d2cba233c460813d022241040448bc480ff1f343908807020e08449944075828601ac5c68063015217fc0fd802101b6056418882ab018a02bc1e680ad010e01d4060898d116e22c42018409113e2594465807705ae0b5490f87270486090419684e709ca065203ac0a9015e02b404385ff03f600c423693390281008601f814300d62e3403180a90bfe07ec1a687550cee1b6c3c692fd12c6042c0c980210062025c05e8465002d00862ff81fb07f6031c917812b2b3a0c4405a80212bd2162400b403f828601ac5c68063015217fc0fd82ab069a02bc1e684e900ea258c4b488b511aa430c85f921f007e042c11f81930332100c05683fb245e0c4403b807f01b619dc08c8acb01ca022600480b480ff56e4b7640778ea61d54097880680eb2e34274806305560f3436d8f9d01b61d4c3e694830e16176ca5d87771e5901ae03185ff02862e34077806b03f607c4054406b81de050c5c68063002201ac06d80bf062203c4054406b8bfe01340a18b8d01de018c3e681fb015e02a41558aeb0202083c4b480ad1146537a011cbc50062008a005c01d0bfe19f499c800a80c7018c16e4039807a01a2015c22d27d1005e08795b5002d0096122802386e21e5445c89190049006ea508009004d00360818b8c80131fa400680ef0036008c08d802b01360224006801b0fd2008c00386e90b2201ac5c6823b0012190c230937322e606ca004c5ff0b220034044801b0fd2008c00387d305f203bc08d86e900ea049405880d5001e02ac04380091c4e00e4714406b81121fa400680ef0036008c08d800f0bfe1fa400680ef0036008c08d806b2766042c15c82a880d71fa400680ef0cea02242ff801b0046046c003807501aa07840354075801a006c3f48023000e00ac322904906ea01d2011c7e9003601dc011807f01a1008e3f4802280ef01dc2ff807f8c864934085800d0fd200ac044807981de01e407183c301ad01de03f80890fd200340778081009601dc04680d72796038a046c64501e901de3f4800d00ee03ba03fc7e9001a03bc824808900ef03b406b80e302a6091435e4075801a006c074400d8036003403b807f249a1fd423c80750d4e270c8354075811a01fc23280752846055c04886671bea177a048c00d00fe49343fc90490036164404881f907aa086a046c07f08ca2adca11407f8fd20204025801b001a11cc068857d1cea01fc6ed817f1eb901fe00d80e106f901de006924d0d4601dc3f4847302a501de03f80770fd2006c00685ff08e60284154808d0112003a046c0d10afa0232050c7e9003600342ff847301a215f440a81fb011202a4046c0870006389c1b5814080ff1fa432280ec80ef191423980892671) (ReplayFast.packedGroup 6 0xfc72942000c003800108e6078400080030c8601a40028b8d0bfe119c077800b019e046c00780d50012251495b400b81de002c09180030002190c03480d680170004001864300d2035c0028b8d01de4c4c4a282dd001325844658005171a001c3e6810101c5001600080030c8601a4003800917560012003c0030012001c040804b0002119c0a8800c800f001c1f7800b00060004441841d1392190c233806504c60cf43d187a51f723f542c3921d05860a8400f802d031e1d6a003c0030002083c239800b0002000c321806908ce03bc0038b8d00be4d3a005c0030016119c000400b80161d1c000400d88e64842005c0010006002400684af01b617fc23980ef000e1c6c0058011160e3d5409480b3017202dc1a690df1e920262005c003000211cc38d800701de190c00480db0bfe0ab480f805900d2038c04e8035002a025c084800b002604b408380290a8a1e8488883fd0539005606b800300120914855858f0129002e084800a802702f400c400d80061184000400b812e019a001c0e300065284b06801d045a0452001c01b0026008400e80ed178a00c4001858d03322b145d04003a942000c105821300262f1400e8001001600441a683cd0042003401c803d015200548cd91c70192201c07e8a050ede02d406d82ad171a162cab586da802b01740828014801752a400983cd00420d9c000801d01da00c4060825b116222e401e88cb1232002c00b80b480430084a50401b83a6004e40a800da942009c01180ab01460004a5394a10bfe0074154800d07f200e40cc8f99176e3ffa006c0a30bfe0aa41a6802301ba007405580a70002529c007800d171a0aac009926f0172006c0cc8f992f71006e01e80fd0256013c07f880907be19c402d4013801a2e34a538001014e028c01180ab0bfe007406e802501de003c154834d1222246c465891d003622ecb2e803d2d22100c0058011101202e4825809b0c96162c038400d8002529c05380a3004602ac2ff801d2942037401280ef001e0aa433e807b038e036c01589110036004c23480b92096578c006402b8bfe0aa4001802301ba029ca5394a124de07cc05c4025801e0aa406a88f5116e22c445c8965119621ec48c810124de41545c680130171008ea5085ff0552008610780028037232c2c6819905a6051a00bc113017500360948e7a80070204025801d0002000c02882dd294200cc4cc857b01ae003407740038042005c001801d0102012c2ff94a12c1a0784a1680db0a4e020c583801b0091008604094a90006007416e81110096000486188b11196025401181110096430c45c8919261a096c0564017810252a408880030096007400085ff002e02b405a802103a6030445888cb04b6008e01e800b81fa002c0954021802e000c00d80b4802f00043a5808129520444025801d002e0864aaf80590c9600f49868911123640d445d959f0326548c7cf4017810252a430081110006012c00082dd01da205450c80b9007a3c6c0c9812a802703f40474003a9520004001874b0b6a0204025801d27360b74a50960d29ea557c1f78059045a0d2476c93e90079000e040804b29524e6c00e82dd0222012c077930b123622ec04585b50002528406b960d03c200e4aaf80830056030c957400180022054001400b89fe2022001c00b0006528403185ff0552529c1a68013002e53d409e4017802617fc06c958b0101004e0a18b8d0016000ca53858b00c617fc154834d000216d4825801d294202ac0698e3524de5aec11f891112320044465809b2bee19d433b80ef01b609fcb76800f0fee2edcb2e400ba942004c00b80b90bfe0aa4a50800b07f2000c00e8063079a008406c971501020cfc201842704260f54527820f00760bbc02e80ab01a61fd48f08ba10255008603185ff002e0aa41a68003294e5284010820f01020d5c088930280432e340018017294e02e42ff82a900c60f34005801d294202ac069969104b622dc02780fd12ca01b48a8880913c21d4c20180ef248e574c0c984e30219005e40a8000802b478408b400b802a038c0008815004206fc031834d000602c4069800f294e021c00b8b8d0016009407740178162008400780870006529c0df80d300c60d342ff801d29420aac00b90c311ea004406c823f0136020401780570046036a017c7c10cee03fc32580fd0332037a011c8492dda1fdc1ea40178006007403183cd116222d44658045002e5972010c143171a000440a94a101da48bc04d80d7000652a4031801d0556562c04083570096044488a898d002f03f4aba401580fa0002001c001001201f400a958b000500560008063002a19342c7801701da00840cc935a802f038c00a94a100021934031834d01da0f5c2019714802b018c07194a1079a02f404b801507f209ac037805501de2e3433a801701a2054c076802f0a3624044a495310d2208fc01186e923ea0bac152402fa9420fe413580ef00de2e3433a8063010a008c0f19531129e233c45d971511ea100c0e08ffe804752841fc8063079a08fcb8a813f084a0bc4030944d1f720a7200bc097017a04cc22e8037002d005600a802182a603b404380d6802b025c05e933900c6038c1a68003294217fc06b813700424d1c039846d01de01e41228e870dd200545c682791bd10086000857d01a204847294019903a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45991 : (runProg 6 (evenMask 217) (s45991,get4 s45991 0) p45991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h80 h84 h92 h98 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s45991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3256 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z4687,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1546 126),Z5589,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2255,Z6892,Z2255,Z2255⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3491,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4872,Z958,Z958⟩,⟨(R u98 Z1762 98),Z5730,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 Z2542 121),(R Z7167 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3674,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),Z5216,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1909,Z5954,Z1909,Z1909⟩,⟨(R Z2690 u20 20),(R Z7594 u92 92),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z562,Z3840,Z562,Z562⟩,⟨Z1341,(R Z5398 u112 112),Z1341,Z1341⟩,⟨(R Z2079 u120 120),Z6526,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2888,(R Z7844 u108 108),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z4781 u120 120),Z811,Z811⟩,⟨Z1585,Z5623,Z1585,Z1585⟩,⟨(R (R Z2318 u46 46) u61 61),Z6927,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),Z3533,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4901 u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1799,Z5766,Z1799,Z1799⟩,⟨Z2599,(R Z7244 u108 108),Z2599,Z2599⟩⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z1955 98),Z6054,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2738,(R Z7645 u92 92),Z2738,Z2738⟩⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,⟨Z1386,Z5434,Z1386,Z1386⟩,⟨(R u121 Z2128 121),(R Z6674 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,(R Z4810 u120 120),Z869,Z869⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5650 u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u126 Z2384 126),(R Z6994 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3575,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u69 69),Z4983,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1828,(R Z5796 u112 112),Z1828,Z1828⟩,⟨Z2643,(R Z7310 u92 92),Z2643,Z2643⟩⟩,⟨⟨Z490,Z3757,Z490,Z490⟩,⟨(R u84 Z1220 84),Z5321,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),Z6250,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2770 u125 125),(R Z7723 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z657,Z4363,Z657,Z657⟩,⟨Z1410,(R Z5470 u120 120),Z1410,Z1410⟩,⟨Z2200,(R Z6744 u108 108),Z2200,Z2200⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4850,Z907,Z907⟩,⟨(R u98 Z1743 98),Z5693,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2440,(R Z7058 u92 92),Z2440,Z2440⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3613,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1107,Z5027,Z1107,Z1107⟩,⟨(R Z1869 u108 108),Z5833,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2662,Z7520,Z2662,Z2662⟩⟩,⟨⟨Z535,Z3801,Z535,Z535⟩,⟨(R u121 Z1279 121),(R Z5360 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨(R Z2849 u63 63),(R Z7762 u92 92),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u80 Z693 80),Z4554,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1487,(R Z5506 u120 120),Z1487,Z1487⟩,⟨(R Z2238 u108 108),(R Z6847 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z787 80),Z4715,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1564,(R Z5595 u120 120),Z1564,Z1564⟩,⟨Z2259,(R Z6897 u108 108),Z2259,Z2259⟩⟩,⟨⟨Z268,Z3501,Z268,Z268⟩,⟨(R u84 Z999 84),Z4881,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,(R Z5740 u120 120),Z1773,Z1773⟩,⟨(R u121 Z2550 121),Z7203,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z436,Z3690,Z436,Z436⟩,⟨(R u7 Z1143 7),(R Z5232 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1920 u69 69),Z5982,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2695,Z7603,Z2695,Z2695⟩⟩,⟨⟨(R u80 Z573 80),Z3859,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1349,(R Z5405 u120 120),Z1349,Z1349⟩,⟨Z2083,(R Z6550 u92 92),Z2083,Z2083⟩,(R u64 Z2898 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z4787,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u127 Z1592 127),Z5630,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2325,(R Z6955 u108 108),Z2325,Z2325⟩⟩,⟨⟨(R u7 Z308 7),Z3547,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1030,(R Z4934 u120 120),Z1030,Z1030⟩,⟨Z1808,(R (R Z5771 u112 112) u120 120),Z1808,Z1808⟩,⟨Z2613,(R (R Z7253 u92 92) u108 108),Z2613,Z2613⟩⟩,⟨⟨Z478,Z3729,Z478,Z478⟩,⟨Z1182,(R (R Z5295 u112 112) u120 120),Z1182,Z1182⟩,⟨(R u98 Z1962 98),(R Z6086 u108 108),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7651 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z632,Z4207,Z632,Z632⟩,⟨(R Z1390 u92 92),(R Z5440 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6694 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z4829,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5668,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2396 u112 112),(R Z6999 u92 92),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3586,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1075 u69 69),(R Z4995 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1838,(R Z5800 u112 112),Z1838,Z1838⟩,⟨Z2647,(R Z7357 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,⟨Z1235,Z5338,Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z6358,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2807 126),(R Z7735 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4422,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1419 u20 20),Z5479,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2209,(R Z6760 u108 108),Z2209,Z2209⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨Z163,Z3437,Z163,Z163⟩,⟨Z917,(R Z4856 u120 120),Z917,Z917⟩,⟨(R u98 Z1750 98),Z5698,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u127 Z2446 127),(R Z7114 u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3645,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1114,(R Z5040 u112 112),Z1114,Z1114⟩,⟨Z1879,(R (R Z5844 u112 112) u120 120),Z1879,Z1879⟩,⟨Z2666,(R Z7530 u92 92),Z2666,Z2666⟩⟩,⟨⟨Z543,Z3809,Z543,Z543⟩,⟨Z1290,(R Z5375 u112 112),Z1290,Z1290⟩,⟨Z2042,Z6450,Z2042,Z2042⟩,⟨Z2863,(R Z7766 u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z719 7),Z4615,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u125 125),(R Z5539 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2243,Z6867,Z2243,Z2243⟩,(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u62 Z3276 62) 64),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z798 80),Z4736,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1577 u63 63),Z5608,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2264,Z6903,Z2264,Z2264⟩⟩,⟨⟨Z285,Z3517,Z285,Z285⟩,⟨(R u84 Z1006 84),(R Z4887 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1789,(R Z5750 u120 120),Z1789,Z1789⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7217 u92 92),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩⟩,⟨⟨Z456,Z3707,Z456,Z456⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u84 Z2702 84),Z7625,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3866,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1363,(R Z5412 u120 120),Z1363,Z1363⟩,⟨(R u121 Z2112 121),(R Z6566 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨(R u65 Z847 65),Z4794,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1598 127),(R Z5636 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2336,Z6973,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z315 7),Z3563,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,Z4947,Z1049,Z1049⟩,⟨Z1816,Z5777,Z1816,Z1816⟩,⟨Z2623,(R Z7261 u108 108),Z2623,Z2623⟩⟩,⟨⟨Z482,Z3738,Z482,Z482⟩,⟨(R Z1204 u20 20),Z5308,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u98 Z1969 98),Z6142,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2755,Z7680,Z2755,Z2755⟩⟩,⟨⟨Z641,Z4254,Z641,Z641⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨(R u98 Z2180 98),Z6717,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3410,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z897,Z4836,Z897,Z897⟩,⟨(R u65 Z1698 65),Z5676,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2414,(R Z7023 u108 108),Z2414,Z2414⟩⟩,⟨⟨(R u7 Z338 7),Z3594,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5014 u112 112),Z1082,Z1082⟩,⟨(R u98 Z1848 98),(R Z5808 u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2652,Z7390,Z2652,Z2652⟩⟩,⟨⟨Z518,Z3784,Z518,Z518⟩,⟨(R u57 Z1248 57),(R Z5345 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z6382,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2821 u120 120),(R Z7749 u92 92),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u80 Z682 80),Z4471,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1461,(R (R Z5491 u112 112) u120 120),Z1461,Z1461⟩,⟨Z2228,(R Z6808 u92 92),Z2228,Z2228⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3446,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z942 u20 20),Z4862,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z1754 98),Z5703,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2507,(R Z7130 u92 92),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z3653,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,(R Z5048 u120 120),Z1123,Z1123⟩,⟨Z1895,(R (R Z5850 u112 112) u120 120),Z1895,Z1895⟩,⟨Z2671,(R Z7562 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z548,Z3823,Z548,Z548⟩,⟨(R (R Z1313 u30 30) u58 58),Z5380,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2053,(R Z6478 u108 108),Z2053,Z2053⟩,⟨(R u127 Z2868 127),(R Z7819 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4655 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),(R Z5556 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2247,(R Z6880 u108 108),Z2247,Z2247⟩,(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u62 Z3280 62) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u80 Z807 80) u112 112),Z4749,(R (R u80 Z807 80) u112 112),(R (R u80 Z807 80) u112 112)⟩,⟨Z1581,(R Z5614 u120 120),Z1581,Z1581⟩,⟨Z2295,(R Z6907 u92 92),Z2295,Z2295⟩⟩,⟨⟨(R Z294 u69 69),Z3524,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1015 84),(R Z4895 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1793,Z5757,Z1793,Z1793⟩,⟨(R u98 Z2589 98),Z7227,(R u98 Z2589 98),(R u98 Z2589 98)⟩⟩,⟨⟨Z464,Z3713,Z464,Z464⟩,⟨(R u71 Z1165 71),(R Z5270 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6026,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u84 Z2712 84),(R Z7633 u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z609,Z3990,Z609,Z609⟩,⟨Z1379,(R Z5428 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2121 121),Z6646,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2949 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4803,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1624 64),(R Z5644 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2346 u125 125),Z6987,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3569,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,Z4961,Z1058,Z1058⟩,⟨Z1824,(R Z5786 u120 120),Z1824,Z1824⟩,⟨Z2634,(R Z7283 u108 108),Z2634,Z2634⟩⟩,⟨⟨Z486,Z3752,Z486,Z486⟩,⟨(R u84 Z1209 84),Z5317,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1984 7),Z6178,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,(R (R Z7693 u92 92) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z649 u69 69),Z4307,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1401,Z5462,Z1401,Z1401⟩,⟨Z2194,Z6731,Z2194,Z2194⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3420,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R Z4842 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R Z5688 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2426 u63 63),Z7044,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z3608,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5019,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u98 Z1856 98),(R (R Z5820 u112 112) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2658,(R Z7508 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z525,Z3793,Z525,Z525⟩,⟨(R u121 Z1271 121),Z5353,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2021 71),Z6398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,(R (R Z7755 u92 92) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u80 Z689 80),Z4499,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5497,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2234,(R Z6841 u92 92),Z2234,Z2234⟩,Z3071⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3454,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z947 84),Z4866,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z1758 98),(R Z5714 u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u57 Z2522 57),(R Z7141 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3665,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1127,Z5202,Z1127,Z1127⟩,⟨Z1902,Z5858,Z1902,Z1902⟩,⟨Z2678,(R Z7590 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z555,Z3833,Z555,Z555⟩,⟨(R Z1337 u92 92),(R Z5387 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2057,Z6506,Z2057,Z2057⟩,⟨Z2884,(R Z7827 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4665 u112 112),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1541 126),(R Z5570 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2251,Z6888,Z2251,Z2251⟩,(R u126 Z3209 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3257 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z4699 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z5590,Z1553,Z1553⟩,⟨Z2256,Z6894,Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3495,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z4873 u120 120),Z961,Z961⟩,⟨(R u98 Z1763 98),(R (R Z5735 u112 112) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2544 121),(R Z7168 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3675,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R Z5219 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1911,Z5958,Z1911,Z1911⟩,⟨(R Z2691 u20 20),(R Z7595 u92 92),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z566,Z3841,Z566,Z566⟩,⟨Z1343,(R (R Z5400 u112 112) u120 120),Z1343,Z1343⟩,⟨(R (R Z2080 u112 112) u120 120),Z6530,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u64 Z2895 64),(R Z7845 u108 108),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4782,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1586 127),(R Z5625 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6928 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z3534,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4921,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1802,(R Z5768 u112 112),Z1802,Z1802⟩,⟨(R u98 Z2602 98),(R Z7250 u92 92),(R u98 Z2602 98),(R u98 Z2602 98)⟩⟩,⟨⟨Z473,Z3722,Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z5289 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z1956 98),Z6058,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7647 u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z628,Z4043,Z628,Z628⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨Z2131,Z6682,Z2131,Z2131⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,Z4811,Z881,Z881⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6995 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3581,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u69 69),(R Z4984 u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1835,(R Z5797 u112 112),Z1835,Z1835⟩,⟨Z2644,(R Z7322 u92 92),Z2644,Z2644⟩⟩,⟨⟨Z491,Z3763,Z491,Z491⟩,⟨Z1222,Z5322,Z1222,Z1222⟩,⟨(R u7 Z1993 7),(R Z6254 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2771 u125 125),Z7725,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4398,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1413,Z5471,Z1413,Z1413⟩,⟨Z2204,(R Z6754 u92 92),Z2204,Z2204⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨Z141,Z3428,Z141,Z141⟩,⟨Z908,(R Z4852 u112 112),Z908,Z908⟩,⟨(R u98 Z1744 98),Z5694,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u127 Z2441 127),(R Z7085 u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3620,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R Z5029 u112 112),Z1108,Z1108⟩,⟨Z1871,(R Z5835 u120 120),Z1871,Z1871⟩,⟨Z2663,(R Z7524 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z538,Z3805,Z538,Z538⟩,⟨(R u121 Z1280 121),Z5361,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2036,(R Z6434 u108 108),Z2036,Z2036⟩,⟨(R Z2850 u63 63),(R (R Z7763 u92 92) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z703,Z4583,Z703,Z703⟩,⟨Z1490,(R Z5518 u120 120),Z1490,Z1490⟩,⟨(R Z2239 u108 108),(R Z6852 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z790 80),(R Z4722 u120 120),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1565,Z5596,Z1565,Z1565⟩,⟨Z2260,Z6898,Z2260,Z2260⟩⟩,⟨⟨Z269,Z3503,Z269,Z269⟩,⟨(R u84 Z1000 84),(R Z4883 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1779,Z5741,Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z7204,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z440,Z3691,Z440,Z440⟩,⟨(R u7 Z1145 7),Z5233,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1921 u69 69),Z5986,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u84 Z2696 84),Z7613,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,⟨Z1352,Z5406,Z1352,Z1352⟩,⟨(R u57 Z2086 57),(R (R Z6554 u92 92) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4790,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1594 127),(R Z5632 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2330,Z6957,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z309 7),Z3548,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨Z1813,(R Z5772 u112 112),Z1813,Z1813⟩,⟨Z2616,(R Z7255 u92 92),Z2616,Z2616⟩⟩,⟨⟨Z479,Z3732,Z479,Z479⟩,⟨Z1197,(R Z5296 u112 112),Z1197,Z1197⟩,⟨(R u98 Z1963 98),Z6094,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2746,(R Z7674 u108 108),Z2746,Z2746⟩⟩,⟨⟨Z635,(R Z4227 u112 112),Z635,Z635⟩,⟨(R Z1391 u92 92),Z5441,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z6698 u108 108),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3386,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z891 84),(R Z4831 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5669 u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2401,(R Z7000 u92 92),Z2401,Z2401⟩⟩,⟨⟨Z334,Z3589,Z334,Z334⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨(R Z1839 u34 34),Z5802,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2648,(R (R Z7358 u92 92) u108 108),Z2648,Z2648⟩⟩,⟨⟨Z514,Z3780,Z514,Z514⟩,⟨(R u57 Z1239 57),Z5341,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),(R Z6362 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2815 126),(R Z7736 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4442 u112 112),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1420 u20 20),(R Z5485 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2210,Z6794,Z2210,Z2210⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3441,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z4857,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u98 Z1751 98),(R Z5699 u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2449 u112 112),(R Z7118 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z370 71),Z3647,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1118,Z5042,Z1118,Z1118⟩,⟨Z1885,(R Z5845 u112 112),Z1885,Z1885⟩,⟨Z2667,(R Z7548 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z544,Z3818,Z544,Z544⟩,⟨Z1302,Z5376,Z1302,Z1302⟩,⟨Z2044,(R Z6454 u92 92),Z2044,Z2044⟩,⟨Z2864,(R Z7768 u92 92),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z720 7),Z4642,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),Z5540,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2244,(R Z6874 u108 108),Z2244,Z2244⟩,(R (R Z3121 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u62 Z3277 62) 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z801 80),Z4745,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1578 u63 63),Z5609,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2266,Z6904,Z2266,Z2266⟩⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,⟨(R u84 Z1008 84),Z4889,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1790,(R Z5754 u112 112),Z1790,Z1790⟩,⟨(R (R Z2582 u54 54) u58 58),Z7221,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u71 Z1158 71),Z5249,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,Z6010,Z1928,Z1928⟩,⟨Z2706,Z7626,Z2706,Z2706⟩⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,⟨Z1364,Z5413,Z1364,Z1364⟩,⟨(R u121 Z2115 121),(R Z6586 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z4796 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,Z5638,Z1600,Z1600⟩,⟨(R Z2342 u125 125),(R Z6978 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R Z4949 u120 120),Z1051,Z1051⟩,⟨Z1817,(R Z5780 u120 120),Z1817,Z1817⟩,⟨Z2629,Z7263,Z2629,Z2629⟩⟩,⟨⟨Z483,Z3739,Z483,Z483⟩,⟨(R Z1205 u20 20),(R Z5310 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1974,(R Z6154 u108 108),Z1974,Z1974⟩,⟨Z2757,(R Z7683 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z644,Z4278,Z644,Z644⟩,⟨Z1397,(R Z5451 u120 120),Z1397,Z1397⟩,⟨(R Z2185 u108 108),Z6719,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z4838,Z899,Z899⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2422 u63 63),(R Z7027 u108 108),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z3595,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨Z1850,Z5809,Z1850,Z1850⟩,⟨Z2655,(R Z7393 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z519,Z3786,Z519,Z519⟩,⟨(R u121 Z1265 121),Z5347,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),(R Z6386 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,(R (R Z7750 u92 92) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z683,Z4478,Z683,Z683⟩,⟨Z1464,(R Z5492 u112 112),Z1464,Z1464⟩,⟨Z2230,Z6818,Z2230,Z2230⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3447,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z943,Z4863,Z943,Z943⟩,⟨(R u98 Z1755 98),(R Z5705 u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u57 Z2509 57),(R Z7131 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3658,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1124,Z5049,Z1124,Z1124⟩,⟨Z1897,(R Z5854 u120 120),Z1897,Z1897⟩,⟨Z2672,(R Z7568 u92 92),Z2672,Z2672⟩⟩,⟨⟨Z549,Z3824,Z549,Z549⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5383 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2054,Z6486,Z2054,Z2054⟩,⟨(R u127 Z2869 127),(R Z7823 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4659 u112 112),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1535 126),Z5557,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2248,Z6884,Z2248,Z2248⟩,(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u80 Z808 80) u112 112),Z4768,(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1582,Z5615,Z1582,Z1582⟩,⟨Z2310,(R Z6913 u108 108),Z2310,Z2310⟩⟩,⟨⟨(R Z295 u69 69),Z3527,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4896,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1794,(R Z5758 u120 120),Z1794,Z1794⟩,⟨(R u98 Z2592 98),(R Z7228 u92 92),(R u98 Z2592 98),(R u98 Z2592 98)⟩⟩,⟨⟨Z467,Z3715,Z467,Z467⟩,⟨(R u71 Z1167 71),(R Z5274 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z6030,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R Z2713 u120 120),(R Z7639 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z615,Z4002,Z615,Z615⟩,⟨Z1381,Z5429,Z1381,Z1381⟩,⟨(R u121 Z2123 121),Z6650,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2951 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4804,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1635 80),Z5645,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2347 u125 125),(R Z6988 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3570,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R Z4963 u120 120),Z1060,Z1060⟩,⟨Z1825,(R Z5789 u112 112),Z1825,Z1825⟩,⟨Z2635,Z7285,Z2635,Z2635⟩⟩,⟨⟨Z487,Z3753,Z487,Z487⟩,⟨Z1210,Z5318,Z1210,Z1210⟩,⟨(R u7 Z1986 7),Z6190,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2766 u125 125),(R Z7695 u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z650 u69 69),Z4318,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1404,Z5464,Z1404,Z1404⟩,⟨Z2196,(R Z6738 u92 92),Z2196,Z2196⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z4845,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u98 Z1739 98),(R Z5689 u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2427 u63 63),Z7046,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3609,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1103,(R Z5022 u112 112),Z1103,Z1103⟩,⟨(R u98 Z1857 98),(R Z5821 u112 112),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2659,Z7510,Z2659,Z2659⟩⟩,⟨⟨Z526,Z3795,Z526,Z526⟩,⟨(R u121 Z1274 121),Z5354,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z6406,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2846 u63 63),(R Z7757 u92 92),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4503 u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1475,(R Z5500 u120 120),Z1475,Z1475⟩,⟨Z2235,(R Z6843 u92 92),Z2235,Z2235⟩,(R u64 Z3076 64)⟩⟩,⟨⟨⟨Z189,Z3456,Z189,Z189⟩,⟨(R u84 Z948 84),(R Z4869 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u98 Z1759 98),Z5715,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u121 Z2535 121),(R Z7154 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1128,Z5206,Z1128,Z1128⟩,⟨Z1903,(R Z5860 u120 120),Z1903,Z1903⟩,⟨Z2680,(R Z7591 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z556,Z3835,Z556,Z556⟩,⟨(R Z1338 u92 92),Z5388,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2069,Z6510,Z2069,Z2069⟩,⟨Z2885,(R Z7828 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z742 71),(R Z4666 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1542 126),Z5575,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2252,Z6889,Z2252,Z2252⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4702,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,(R Z5591 u112 112),Z1554,Z1554⟩,⟨Z2257,Z6895,Z2257,Z2257⟩⟩,⟨⟨Z247,Z3498,Z247,Z247⟩,⟨Z969,Z4874,Z969,Z969⟩,⟨(R u98 Z1764 98),(R Z5736 u112 112),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2547 121),(R Z7178 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3677,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),Z5220,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1914,Z5974,Z1914,Z1914⟩,⟨(R Z2692 u20 20),(R Z7596 u92 92),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R Z569 u16 16),Z3854,(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1346,(R Z5401 u112 112),Z1346,Z1346⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6534 u92 92),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u64 Z2896 64),Z7848,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4784,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1588 127),Z5626,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6949 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z3545,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4927,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1803,(R Z5769 u112 112),Z1803,Z1803⟩,⟨(R u98 Z2605 98),(R Z7251 u92 92),(R u98 Z2605 98),(R u98 Z2605 98)⟩⟩,⟨⟨Z476,Z3725,Z476,Z476⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z1957 98),(R Z6062 u92 92),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7648 u92 92) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z629,Z4086,Z629,Z629⟩,⟨(R Z1388 u92 92),(R Z5436 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2136,Z6686,Z2136,Z2136⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3382,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z882,Z4824,Z882,Z882⟩,⟨(R u1 Z1672 1),Z5663,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6996 u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z331 71),Z3583,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1073 u69 69),(R Z4988 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1836,(R Z5798 u112 112),Z1836,Z1836⟩,⟨Z2645,(R Z7333 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z492,Z3775,Z492,Z492⟩,⟨(R u84 Z1225 84),(R Z5324 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),Z6350,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2803 126),(R Z7728 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4414,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1415 u20 20),(R Z5474 u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2206,Z6755,Z2206,Z2206⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨Z156,Z3430,Z156,Z156⟩,⟨Z910,Z4853,Z910,Z910⟩,⟨(R u98 Z1746 98),(R Z5695 u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u127 Z2443 127),(R Z7097 u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3642,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1109,Z5034,Z1109,Z1109⟩,⟨Z1874,(R (R Z5840 u112 112) u120 120),Z1874,Z1874⟩,⟨Z2664,(R (R Z7527 u92 92) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z540,Z3806,Z540,Z540⟩,⟨Z1282,Z5371,Z1282,Z1282⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R Z2851 u63 63),(R (R Z7764 u92 92) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z705,(R Z4594 u112 112),Z705,Z705⟩,⟨(R Z1495 u125 125),Z5519,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2240 u108 108),Z6864,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z795 80),(R Z4723 u120 120),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1574,(R Z5605 u120 120),Z1574,Z1574⟩,⟨Z2261,Z6899,Z2261,Z2261⟩⟩,⟨⟨Z270,Z3505,Z270,Z270⟩,⟨(R u84 Z1002 84),(R Z4884 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1787,(R Z5744 u120 120),Z1787,Z1787⟩,⟨Z2556,(R Z7205 u92 92),Z2556,Z2556⟩⟩,⟨⟨Z452,Z3694,Z452,Z452⟩,⟨(R u7 Z1146 7),(R Z5240 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1922 u69 69),(R Z5990 u92 92),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2700,(R Z7619 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u80 Z577 80),Z3862,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1358,(R Z5409 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2089 57),(R Z6558 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4792 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1595 127),(R Z5633 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2332,(R Z6961 u92 92),Z2332,Z2332⟩⟩,⟨⟨(R u7 Z312 7),Z3550,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1044,Z4937,Z1044,Z1044⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,⟨Z2619,(R Z7256 u92 92),Z2619,Z2619⟩⟩,⟨⟨Z480,Z3733,Z480,Z480⟩,⟨Z1198,Z5301,Z1198,Z1198⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨Z2749,Z7676,Z2749,Z2749⟩⟩,⟨⟨Z637,(R Z4243 u120 120),Z637,Z637⟩,⟨(R Z1392 u92 92),Z5444,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z6710,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z4833,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5670,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2402,Z7017,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z335 7),Z3591,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5010,Z1077,Z1077⟩,⟨(R u98 Z1845 98),(R Z5804 u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2649,(R Z7360 u92 92),Z2649,Z2649⟩⟩,⟨⟨Z515,Z3782,Z515,Z515⟩,⟨(R u57 Z1242 57),Z5342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),Z6374,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2816 126),(R Z7739 u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4462,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3443,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z4859,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1752 98),Z5700,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2459,(R Z7124 u108 108),Z2459,Z2459⟩⟩,⟨⟨Z387,Z3649,Z387,Z387⟩,⟨Z1119,(R Z5044 u120 120),Z1119,Z1119⟩,⟨Z1893,(R (R Z5847 u112 112) u120 120),Z1893,Z1893⟩,⟨Z2668,(R Z7557 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z545,Z3821,Z545,Z545⟩,⟨(R (R Z1310 u30 30) u58 58),Z5377,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2047,Z6466,Z2047,Z2047⟩,⟨(R u127 Z2865 127),Z7789,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R Z5548 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2245,Z6876,Z2245,Z2245⟩,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R u62 Z3278 62) 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z805 80),Z4746,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1579 u63 63),(R Z5610 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2267,Z6905,Z2267,Z2267⟩⟩,⟨⟨Z289,Z3521,Z289,Z289⟩,⟨(R u84 Z1009 84),(R Z4891 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1791,Z5755,Z1791,Z1791⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7223 u108 108),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩⟩,⟨⟨Z461,Z3710,Z461,Z461⟩,⟨(R u71 Z1161 71),(R Z5251 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z6014 u108 108),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u84 Z2707 84),(R Z7628 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z602,Z3875,Z602,Z602⟩,⟨Z1365,(R Z5415 u120 120),Z1365,Z1365⟩,⟨(R u121 Z2117 121),Z6634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4797,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,(R Z5640 u120 120),Z1606,Z1606⟩,⟨(R Z2344 u125 125),Z6980,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3566,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4950,Z1054,Z1054⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨Z2632,(R Z7274 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z484,Z3741,Z484,Z484⟩,⟨(R Z1207 u20 20),Z5314,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨Z2758,(R Z7690 u92 92),Z2758,Z2758⟩⟩,⟨⟨(R Z646 u69 69),(R Z4303 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1398,Z5452,Z1398,Z1398⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z4839,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),(R Z5680 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R Z7032 u108 108),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z341 7),Z3596,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5016,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1851,Z5812,Z1851,Z1851⟩,⟨Z2656,(R Z7491 u92 92),Z2656,Z2656⟩⟩,⟨⟨Z522,Z3787,Z522,Z522⟩,⟨(R u121 Z1268 121),(R Z5349 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2018 71),Z6390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2826,(R Z7752 u92 92),Z2826,Z2826⟩⟩,⟨⟨Z685,(R Z4486 u112 112),Z685,Z685⟩,⟨(R (R Z1469 u30 30) u61 61),Z5494,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2232,(R Z6835 u108 108),Z2232,Z2232⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3451,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z944 84),Z4864,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u98 Z1756 98),Z5708,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u57 Z2512 57),(R Z7132 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z410,Z3661,Z410,Z410⟩,⟨Z1125,(R Z5054 u120 120),Z1125,Z1125⟩,⟨Z1899,Z5855,Z1899,Z1899⟩,⟨Z2674,(R Z7578 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z550,Z3825,Z550,Z550⟩,⟨Z1322,Z5384,Z1322,Z1322⟩,⟨Z2055,Z6490,Z2055,Z2055⟩,⟨(R Z2874 u120 120),Z7825,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4662 u112 112) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1536 126),Z5564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2249,Z6885,Z2249,Z2249⟩,(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u80 Z809 80) u112 112),Z4774,(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨(R u127 Z1583 127),(R Z5618 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2313,(R Z6922 u92 92),Z2313,Z2313⟩⟩,⟨⟨(R Z296 u69 69),Z3530,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4898 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1796,Z5759,Z1796,Z1796⟩,⟨(R u98 Z2596 98),(R Z7234 u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z1951 98),Z6046,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2719,Z7641,Z2719,Z2719⟩⟩,⟨⟨Z620,Z4014,Z620,Z620⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2952 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z4806 u112 112),Z859,Z859⟩,⟨(R u80 Z1640 80),(R Z5647 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2380 126),Z6990,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3572,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,Z4964,Z1064,Z1064⟩,⟨Z1826,Z5791,Z1826,Z1826⟩,⟨Z2640,(R Z7288 u108 108),Z2640,Z2640⟩⟩,⟨⟨Z488,Z3754,Z488,Z488⟩,⟨(R u84 Z1213 84),Z5319,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),(R Z6194 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2767 u125 125),(R Z7696 u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z651 u69 69),Z4330,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1406,(R Z5466 u112 112),Z1406,Z1406⟩,⟨Z2197,Z6739,Z2197,Z2197⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R Z4846 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u98 Z1740 98),(R (R Z5690 u112 112) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2438,Z7048,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z363 71),Z3610,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1104,Z5023,Z1104,Z1104⟩,⟨(R u98 Z1860 98),Z5826,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2660,(R Z7512 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z529,Z3799,Z529,Z529⟩,⟨(R u121 Z1276 121),(R Z5356 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),(R Z6410 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2847 u63 63),(R (R Z7759 u92 92) u108 108),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4543 u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1484,Z5501,Z1484,Z1484⟩,⟨(R Z2236 u108 108),(R (R Z6844 u92 92) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 Z3088 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3458,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4870,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u98 Z1760 98),(R Z5718 u112 112),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2538 121),(R Z7163 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3671,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨Z1905,(R Z5866 u120 120),Z1905,Z1905⟩,⟨Z2683,(R Z7592 u92 92),Z2683,Z2683⟩⟩,⟨⟨Z560,Z3837,Z560,Z560⟩,⟨Z1339,Z5393,Z1339,Z1339⟩,⟨(R (R Z2077 u112 112) u120 120),Z6514,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u64 Z2886 64),(R Z7833 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4667 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1544 126),(R Z5584 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2253,Z6890,Z2253,Z2253⟩,(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z785 80),(R Z4711 u120 120),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1556,Z5593,Z1556,Z1556⟩,⟨Z2258,Z6896,Z2258,Z2258⟩⟩,⟨⟨Z267,Z3500,Z267,Z267⟩,⟨(R u84 Z997 84),(R Z4876 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z7202,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3689,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R Z5228 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1919 u69 69),Z5978,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2694,Z7599,Z2694,Z2694⟩⟩,⟨⟨Z570,Z3858,Z570,Z570⟩,⟨Z1347,Z5403,Z1347,Z1347⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6542 u92 92),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z2897⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4786,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1589 127),Z5627,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2323,Z6954,Z2323,Z2323⟩⟩,⟨⟨(R u7 Z306 7),Z3546,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R Z4930 u112 112),Z1023,Z1023⟩,⟨Z1805,(R Z5770 u112 112),Z1805,Z1805⟩,⟨Z2608,(R Z7252 u92 92),Z2608,Z2608⟩⟩,⟨⟨Z477,Z3727,Z477,Z477⟩,⟨Z1177,(R Z5293 u112 112),Z1177,Z1177⟩,⟨(R u98 Z1961 98),Z6082,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7650 u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z631,Z4115,Z631,Z631⟩,⟨(R Z1389 u92 92),Z5438,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z6690 u108 108),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z4828,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1674 1),(R Z5665 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2394 126),(R (R Z6997 u92 92) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z332 71),Z3585,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),Z4989,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1837,(R (R Z5799 u112 112) u120 120),Z1837,Z1837⟩,⟨Z2646,(R Z7356 u92 92),Z2646,Z2646⟩⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,⟨(R Z1232 u120 120),Z5325,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1996 7),Z6354,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2806 126),(R Z7734 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4415,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1418 u20 20),Z5476,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3433,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,Z4854,Z915,Z915⟩,⟨(R u98 Z1749 98),Z5696,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u127 Z2444 127),(R Z7108 u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3644,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1112,(R (R Z5039 u112 112) u120 120),Z1112,Z1112⟩,⟨Z1877,(R Z5841 u112 112),Z1877,Z1877⟩,⟨Z2665,(R Z7529 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z541,Z3808,Z541,Z541⟩,⟨Z1288,Z5373,Z1288,Z1288⟩,⟨Z2041,Z6446,Z2041,Z2041⟩,⟨(R u127 Z2862 127),(R (R Z7765 u92 92) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4614,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u125 125),Z5530,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2241,(R Z6865 u108 108),Z2241,Z2241⟩,(R (R Z3118 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u62 Z3275 62) 64),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z796 80),Z4734,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1575 u63 63),Z5606,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2262,Z6900,Z2262,Z2262⟩⟩,⟨⟨Z272,Z3506,Z272,Z272⟩,⟨(R u84 Z1003 84),(R (R Z4886 u112 112) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1788,Z5745,Z1788,Z1788⟩,⟨Z2560,Z7208,Z2560,Z2560⟩⟩,⟨⟨Z453,Z3696,Z453,Z453⟩,⟨(R u7 Z1148 7),(R Z5244 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1923 u69 69),Z6002,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u84 Z2701 84),(R Z7623 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u80 Z583 80),Z3864,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1359,Z5410,Z1359,Z1359⟩,⟨(R u57 Z2095 57),(R Z6562 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3352,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z4793,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1597 127),(R (R Z5635 u112 112) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2334,(R Z6972 u92 92),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z314 7),Z3551,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,Z4946,Z1046,Z1046⟩,⟨Z1815,(R Z5776 u120 120),Z1815,Z1815⟩,⟨Z2620,Z7259,Z2620,Z2620⟩⟩,⟨⟨Z481,Z3737,Z481,Z481⟩,⟨(R Z1203 u20 20),Z5305,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u98 Z1968 98),(R Z6130 u92 92),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2751,(R Z7678 u108 108),Z2751,Z2751⟩⟩,⟨⟨Z638,Z4247,Z638,Z638⟩,⟨Z1393,(R Z5447 u112 112),Z1393,Z1393⟩,⟨(R u98 Z2171 98),Z6713,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3390,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z894 84),(R Z4835 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5673 u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2412,(R Z7018 u108 108),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z337 7),Z3593,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5012,Z1079,Z1079⟩,⟨(R u98 Z1847 98),Z5805,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2651,(R Z7384 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z517,Z3783,Z517,Z517⟩,⟨(R u57 Z1244 57),Z5344,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),Z6378,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2818 126),(R Z7740 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4463,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1458,(R Z5489 u112 112),Z1458,Z1458⟩,⟨Z2226,(R Z6802 u108 108),Z2226,Z2226⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3445,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z941 u20 20),(R Z4861 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u98 Z1753 98),(R Z5702 u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u64 Z2462 64),(R Z7128 u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3651,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,Z5045,Z1121,Z1121⟩,⟨Z1894,(R Z5848 u112 112),Z1894,Z1894⟩,⟨Z2669,Z7559,Z2669,Z2669⟩⟩,⟨⟨Z546,Z3822,Z546,Z546⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5379 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2052,Z6474,Z2052,Z2052⟩,⟨(R u127 Z2866 127),(R Z7792 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4651 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),Z5549,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2246,(R Z6879 u108 108),Z2246,Z2246⟩,(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 (R u62 Z3279 62) 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u80 Z806 80) u112 112),(R Z4748 u120 120),(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨Z1580,Z5611,Z1580,Z1580⟩,⟨Z2268,Z6906,Z2268,Z2268⟩⟩,⟨⟨Z293,Z3522,Z293,Z293⟩,⟨(R u84 Z1012 84),Z4892,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1792,Z5756,Z1792,Z1792⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7225,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩⟩,⟨⟨Z462,Z3712,Z462,Z462⟩,⟨(R u71 Z1163 71),(R Z5255 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6022,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u84 Z2708 84),Z7630,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z605,Z3881,Z605,Z605⟩,⟨Z1378,(R Z5424 u112 112),Z1378,Z1378⟩,⟨(R u121 Z2119 121),(R Z6638 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4800,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1611,Z5641,Z1611,Z1611⟩,⟨(R Z2345 u125 125),(R Z6982 u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3568,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,Z4957,Z1056,Z1056⟩,⟨Z1823,Z5784,Z1823,Z1823⟩,⟨Z2633,(R Z7279 u108 108),Z2633,Z2633⟩⟩,⟨⟨Z485,Z3750,Z485,Z485⟩,⟨(R Z1208 u20 20),Z5316,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1981 7),Z6166,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,(R Z7692 u92 92),Z2761,Z2761⟩⟩,⟨⟨(R Z647 u69 69),Z4306,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1400,(R Z5461 u120 120),Z1400,Z1400⟩,⟨Z2191,(R Z6727 u108 108),Z2191,Z2191⟩,Z3018⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z4840,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R Z5687 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),(R Z7043 u92 92),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),Z3606,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5018 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1854,(R Z5814 u120 120),Z1854,Z1854⟩,⟨Z2657,(R Z7502 u92 92),Z2657,Z2657⟩⟩,⟨⟨Z523,Z3789,Z523,Z523⟩,⟨(R u121 Z1270 121),Z5350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),Z6394,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2828,(R Z7753 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z687,(R Z4487 u112 112),Z687,Z687⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5496 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2233,(R Z6839 u92 92),Z2233,Z2233⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3452,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),(R Z4865 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u98 Z1757 98),(R Z5710 u112 112),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2518 57),(R (R Z7133 u92 92) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1126,Z5198,Z1126,Z1126⟩,⟨Z1900,(R Z5857 u120 120),Z1900,Z1900⟩,⟨Z2677,(R Z7588 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z554,Z3830,Z554,Z554⟩,⟨(R Z1336 u92 92),Z5385,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2056,(R Z6494 u92 92),Z2056,Z2056⟩,⟨(R u64 Z2883 64),Z7826,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4663 u112 112) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1539 126),(R (R Z5569 u112 112) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u80 Z810 80) u112 112),(R Z4777 u112 112),(R (R u80 Z810 80) u112 112),(R (R u80 Z810 80) u112 112)⟩,⟨Z1584,(R Z5622 u120 120),Z1584,Z1584⟩,⟨(R (R Z2316 u46 46) u61 61),Z6925,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R Z297 u69 69),Z3531,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1019 84),Z4899,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1797,(R Z5761 u112 112),Z1797,Z1797⟩,⟨(R u98 Z2598 98),(R Z7238 u92 92),(R u98 Z2598 98),(R u98 Z2598 98)⟩⟩,⟨⟨Z470,Z3718,Z470,Z470⟩,⟨(R u71 Z1171 71),(R Z5278 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1954,Z6050,Z1954,Z1954⟩,⟨Z2735,Z7642,Z2735,Z2735⟩⟩,⟨⟨Z621,(R Z4022 u112 112),Z621,Z621⟩,⟨Z1385,Z5433,Z1385,Z1385⟩,⟨(R u121 Z2126 121),Z6666,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2953 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z4807,Z864,Z864⟩,⟨(R u80 Z1646 80),Z5648,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2382 126),(R Z6992 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z328 71),Z3574,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,Z4977,Z1067,Z1067⟩,⟨Z1827,Z5794,Z1827,Z1827⟩,⟨Z2642,(R Z7289 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z489,Z3756,Z489,Z489⟩,⟨(R u84 Z1219 84),(R Z5320 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),(R Z6218 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2769 u125 125),(R Z7714 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z652,Z4350,Z652,Z652⟩,⟨Z1407,Z5468,Z1407,Z1407⟩,⟨Z2198,Z6743,Z2198,Z2198⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4847,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u98 Z1741 98),(R Z5691 u112 112),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u127 Z2439 127),(R Z7049 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3611,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,Z5024,Z1105,Z1105⟩,⟨Z1863,Z5830,Z1863,Z1863⟩,⟨Z2661,(R Z7518 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z532,Z3800,Z532,Z532⟩,⟨(R u121 Z1277 121),Z5358,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨Z2848,(R Z7761 u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u80 Z692 80),Z4547,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1485,Z5504,Z1485,Z1485⟩,⟨(R Z2237 u108 108),(R Z6846 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 Z3089 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3489,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z4871,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u98 Z1761 98),Z5723,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2541 121),Z7165,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3672,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),(R Z5215 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,(R Z5869 u120 120),Z1908,Z1908⟩,⟨(R Z2689 u20 20),(R (R Z7593 u92 92) u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z561,Z3839,Z561,Z561⟩,⟨(R Z1340 u92 92),Z5395,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2078 u112 112),(R Z6518 u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u64 Z2887 64),Z7836,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4683 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1545 126),Z5588,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2254,(R Z6891 u92 92),Z2254,Z2254⟩,(R u127 Z3255 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45991 ok45991)
