import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s20205 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7231844337501482516506) (lf 155653) (lf 155653)) (lf 1433647) (lf 15101272273) (lf 3506557)) (node (lf 9731940489) (lf 172627486720042) (lf 7315742797) (lf 1671244)) (node (lf 119307817394325) (lf 129206375243971) (lf 16712122584) (lf 128658162139236)) (node (lf 125905424130211) (lf 14295916691) (lf 3195205) (lf 6494019600652427411464))) (node (node (node (lf 10000343173) (lf 8560081975002093977638) (lf 10000343173) (lf 10000343173)) (lf 12819226795) (lf 107598678076773038304280644) (lf 116558433779736)) (node (lf 10403094675) (lf 12819243169) (lf 132507192090799) (lf 125358553464916)) (node (lf 2214813717) (lf 114912724082885) (lf 3252619) (lf 8855491114249139077204)) (node (lf 100067236438178) (lf 118761551593620) (lf 3359063) (lf 7969660049559096819724))) (node (node (lf 92919001391241) (lf 1080961229026295952) (lf 7449665575) (lf 8855392002071987912728)) (node (lf 116558232961156) (lf 8338874188302428700867) (lf 13577312605488510992464) (lf 139654083887216)) (node (lf 1319071) (lf 1712335) (lf 3227927) (lf 792723702222815268)) (node (lf 3288670217) (lf 136904298930329) (lf 3457381) (lf 8560036924712169029644))) (node (node (lf 647215) (lf 135801968320663) (lf 136355549880488) (lf 119858042454056)) (node (lf 2214797335) (lf 1630279) (lf 1859795) (lf 139651667968076)) (node (lf 15100813457) (lf 132506252353743) (lf 3309873) (lf 6124994647185017716744)) (node (lf 8560081976655523119240) (lf 17114603739) (lf 3424627) (lf 6493992585651732906004)))) (node (node (node (node (lf 1204357) (lf 7305658340891777351716) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 123709555343520) (lf 3408255)) (node (lf 10805715081) (lf 8523341879) (lf 925805) (lf 1867876)) (node (lf 972865490711134356) (lf 981897982156300482) (lf 25636626542) (lf 131957099724906)) (node (lf 125355399856260) (lf 1744981) (lf 3342667) (lf 5534689831825006821388))) (node (node (node (lf 11074117765) (lf 7969930296323065118788) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 128108474425509) (lf 136349643374616)) (node (lf 12013723795) (lf 4765294659) (lf 140203773485231) (lf 139652204838996)) (node (lf 156132396138508) (lf 114362968260748) (lf 3227913) (lf 8855464099248444571744)) (node (lf 22542605918217) (lf 1777753) (lf 3440987) (lf 6051225687487578062860))) (node (node (lf 92369178402948) (lf 1499191) (lf 8121032805) (lf 100066832859176)) (node (lf 3691192343) (lf 117111747289283) (lf 132507192074417) (lf 119858981978166)) (node (lf 12819095703) (lf 16040714443) (lf 3522845) (lf 6051162634893771505672)) (node (lf 97318121824421) (lf 136354476007576) (lf 3424615) (lf 7969669061156398088212))) (node (node (lf 1695889) (lf 1107986125593821334) (lf 13355938164705535475754) (lf 136350717116456)) (node (lf 2214797333) (lf 1630402) (lf 991349) (lf 128657088397396)) (node (lf 2886000675) (lf 132506252353681) (lf 3277113) (lf 7969714090555602108424)) (node (lf 876587) (lf 17114554575) (lf 3375481) (lf 7674611227969055965204)))) (node (node (node (node (lf 1597587) (lf 7969759141945038684196) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 15772459235) (lf 92369177608216)) (node (lf 14027071633) (lf 17114325175) (lf 1957999) (lf 2080894)) (node (lf 1269787) (lf 1053962173398212802) (lf 210015244632126) (lf 139654083887216)) (node (lf 3691323431) (lf 119311307530437) (lf 3244369) (lf 6124985642184786214924))) (node (node (lf 13221798021) (lf 11216124826914795094032) (lf 127558718603428) (lf 119856968712216)) (node (lf 7748434236364146507923) (lf 13624713411) (lf 9372026984762365821102) (lf 128658162139236)) (node (lf 2214846487) (lf 5436465227) (lf 3162383) (lf 9150666049822886068324)) (node (lf 2751782921) (lf 8120967257) (lf 3375457) (lf 7969687071156861091852))) (node (node (lf 9664831620) (lf 3691307031) (lf 8121032745) (lf 125355600674856)) (node (lf 100615985488019) (lf 117111747289221) (lf 132507124957360) (lf 136351656640566)) (node (lf 6509830169) (lf 1712209) (lf 3162407) (lf 5682263782215928414216)) (node (lf 128104984289447) (lf 190221619183642) (lf 3457387) (lf 7231817312605183361044))) (node (node (lf 113261375897744) (lf 8120623145) (lf 131407411962027) (lf 9371900844932887904296)) (node (lf 5972959257) (lf 58829979623499) (lf 16712130743) (lf 125358956118106)) (node (lf 15235063971) (lf 1080987069898670224) (lf 3506491) (lf 6493992579054663139336)) (node (lf 15704899755) (lf 139653010899102) (lf 3473785) (lf 8560262109091584475156)))) (node (node (node (node (lf 2483101701) (lf 8560081973902582349860) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 15772442787) (lf 8855193843688383250456)) (node (lf 1543675923) (lf 140200551833759) (lf 69826572574799) (lf 131955086458956)) (node (lf 10604470418) (lf 42336231399437) (lf 17114718399) (lf 8855464088253328293964)) (node (lf 819750800968704162) (lf 118761551708356) (lf 3391829) (lf 7231790286609372577804))) (node (node (lf 1188963496839159812) (lf 11879653521) (lf 7047241799) (lf 131951596797976)) (node (lf 117108257235077) (lf 14161600707) (lf 62129856913489) (lf 131957099724906)) (node (lf 4228112407) (lf 7449731147) (lf 3293455) (lf 9372026982006338224234)) (node (lf 26940786647049) (lf 66526426865689) (lf 3514795) (lf 7231844329804901122060))) (node (node (lf 385041) (lf 100617327796375) (lf 136904835899561) (lf 100066832859176)) (node (lf 100066162565266) (lf 954875284410613892) (lf 1666395640378834994) (lf 123158993305676)) (node (lf 15100813471) (lf 12396716465226540220432) (lf 3309863) (lf 6493920521460625080328)) (node (lf 128104447385737) (lf 14698569883) (lf 3457393) (lf 7010483405318030360596))) (node (node (lf 5435957257) (lf 171531867439144) (lf 130857655943338) (lf 125356540198966)) (node (lf 88520954929289) (lf 113813212455107) (lf 8121032793) (lf 139652607492186)) (node (lf 12013887651) (lf 6107603027) (lf 3277119) (lf 6494001586253917896712)) (node (lf 7315267627) (lf 1843297) (lf 3391869) (lf 6494001593950499291158))))) (node (node (node (node (node (lf 286725) (lf 7969714100451206758426) (lf 286725) (lf 286725)) (lf 3288719403) (lf 15101272225) (lf 3539325)) (node (lf 10805715085) (lf 172627486720026) (lf 893035) (lf 1736788)) (node (lf 119307280490633) (lf 129207314784459) (lf 16712007896) (lf 131956697071716)) (node (lf 125905424130181) (lf 14698569923) (lf 3162443) (lf 7305703361494888349704))) (node (node (node (lf 11074084997) (lf 8560262118987189125158) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 107598678076773038304280612) (lf 119856968712216)) (node (lf 12013707411) (lf 1450145) (lf 140203907735759) (lf 128657088397396)) (node (lf 2214813709) (lf 112713566560397) (lf 3318163) (lf 9371999948313946046548)) (node (lf 1384489) (lf 5973270551) (lf 3424599) (lf 8559955859918876213260))) (node (node (lf 756688309946753156) (lf 450611) (lf 1612349146718289958) (lf 9371900836136794882072)) (node (lf 116558434312324) (lf 1613893) (lf 13577312605488510992432) (lf 139654620758136)) (node (lf 10671579287) (lf 16040730831) (lf 3277079) (lf 5460866824533992112136)) (node (lf 7046832169) (lf 136354476007636) (lf 3506533) (lf 7969759128750899150860))) (node (node (lf 1216014783430770704) (lf 855784546461073558) (lf 1925227) (lf 125355600674856)) (node (lf 1677910025) (lf 581699) (lf 1859763) (lf 119860995244116)) (node (lf 1008894837821472912) (lf 132506252353741) (lf 3326257) (lf 6493929528659879837704)) (node (lf 1044931881915957384) (lf 15101288607) (lf 3506547) (lf 8781388850795878055956)))) (node (node (node (node (lf 1335429) (lf 7969741127546529169444) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 827491) (lf 3441023)) (node (lf 11879456905) (lf 11732696719070564040734) (lf 7315693645) (lf 1917034)) (node (lf 972861642219094152) (lf 1053955576194228418) (lf 210015244632126) (lf 136355146301546)) (node (lf 125355601207428) (lf 12544308436063486623812) (lf 3457357) (lf 5682263784414951669772))) (node (node (node (lf 13221601413) (lf 8560262136579375169606) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715651750) (lf 125909316706469) (lf 139648178307096)) (node (lf 14161207443) (lf 5033730115) (lf 1144046262788374734) (lf 131956025983066)) (node (lf 156132798791692) (lf 112713499443340) (lf 3260681) (lf 9371972933313251541088)) (node (lf 3288670247) (lf 6510288981) (lf 3473755) (lf 6125012663782550487052))) (node (node (lf 92369178460297) (lf 3691405335) (lf 7047258153) (lf 1376296)) (node (lf 10256632915856673923090) (lf 125907840311491) (lf 132507191877809) (lf 123157516910646)) (node (lf 1302679) (lf 1695943) (lf 3178785) (lf 6272523563778688778248)) (node (lf 92919941079177) (lf 1117015867454554264) (lf 3359083) (lf 6051225691885624573972))) (node (node (lf 1433759) (lf 1107989974220062870) (lf 13355938164705535279146) (lf 139649252048936)) (node (lf 1677893641) (lf 1687751) (lf 958565) (lf 131955623329876)) (node (lf 11208532131) (lf 1080987069898670284) (lf 3309881) (lf 8781370829800298774536)) (node (lf 129204361715875) (lf 17114554527) (lf 3408249) (lf 8781415872393642328084)))) (node (node (node (node (lf 1597603) (lf 7231916400593078714404) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 15369789635) (lf 92369177608216)) (node (lf 14027202705) (lf 17114325167) (lf 7584211051) (lf 116561923440716)) (node (lf 745499) (lf 1679437) (lf 17114783983) (lf 139654620758136)) (node (lf 10846928735012546469922) (lf 119311307530389) (lf 3293521) (lf 6272559594774731063308))) (node (node (lf 1122313) (lf 11879702697) (lf 1044961022799544484) (lf 123155503644696)) (node (lf 1220629) (lf 14161584323) (lf 1144046262788145326) (lf 131956697071716)) (node (lf 4228128799) (lf 5436465223) (lf 3211535) (lf 9372026978707803340900)) (node (lf 7046766631) (lf 6510288921) (lf 3408225) (lf 6051252709085342334988))) (node (node (lf 112159850864772) (lf 34638307581975) (lf 66528037642341) (lf 131952670539816)) (node (lf 819742003801809042) (lf 125907840311429) (lf 132507124760752) (lf 139650191573046)) (node (lf 10625756950164884619280) (lf 62128917192783) (lf 3211559) (lf 5903624711100845686792)) (node (lf 128104447402121) (lf 190221619118106) (lf 3285391) (lf 7969687075554907602964))) (node (node (lf 1187857) (lf 8120623129) (lf 131407411765419) (lf 8855491090059883266088)) (node (lf 5972893705) (lf 12175256455500821782594) (lf 17114783927) (lf 128657491050586)) (node (lf 11476983971) (lf 1080987069898653840) (lf 3522875) (lf 7305649318299359805448)) (node (lf 15704875170) (lf 1144037465285836958) (lf 3187075) (lf 7969714098252183502870)))) (node (node (node (node (lf 4630585349) (lf 8560262117887677497380) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 1053967672365564066) (lf 100065759117336)) (node (lf 1812127763) (lf 1144019320927797406) (lf 8523735147) (lf 136353133035596)) (node (lf 119857371898002) (lf 44535388872717) (lf 140204243271870) (lf 9150611993433217990732)) (node (lf 95668787273890) (lf 118761551708308) (lf 3424597) (lf 7305577262904345001996))) (node (node (lf 1188972292932182020) (lf 16174686377) (lf 7449944135) (lf 136349643374616)) (node (lf 83572884127876) (lf 15235342531) (lf 62129856913457) (lf 136355146301546)) (node (lf 10805829787) (lf 7449731143) (lf 3326223) (lf 9372063010803357253738)) (node (lf 2751766537) (lf 136904298930389) (lf 3375461) (lf 7969714092754625363980))) (node (node (lf 647185) (lf 105015642742935) (lf 136905372803241) (lf 9150404808059149271080)) (node (lf 1253401) (lf 1026932878448541828) (lf 2023651) (lf 125358016593996)) (node (lf 10805780625) (lf 12396716473473078771728) (lf 3457325) (lf 7969660047360073564168)) (node (lf 128104984289417) (lf 14698504347) (lf 3482023) (lf 7231844334202947633172))) (node (node (lf 3288604689) (lf 1405189058061467672) (lf 129207784521898) (lf 131953610063926)) (node (lf 119307817394327) (lf 120410416455883) (lf 1693419988130267224) (lf 125359358771296)) (node (lf 15235113123) (lf 745555) (lf 3309887) (lf 7305658325498614562824)) (node (lf 2885984269) (lf 53332287299617) (lf 3416479) (lf 6051252716781923729434))))) (node (node (node (node (node (lf 286739) (lf 8560036935707285307424) (lf 286739) (lf 286739)) (lf 3288719399) (lf 15101206689) (lf 3359103)) (node (lf 11879456909) (lf 172626681348122) (lf 7584194661) (lf 1785946)) (node (lf 119307817394313) (lf 129207314800843) (lf 25502318700) (lf 136354743648356)) (node (lf 92370051022980) (lf 14698569875) (lf 3195211) (lf 7969786148149640167432))) (node (node (node (lf 13221568645) (lf 7969786166841337839658) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 107598678076773038304034852) (lf 125354526933016)) (node (lf 14161191059) (lf 12752126112) (lf 140203907735727) (lf 131955623329876)) (node (lf 1812111373) (lf 114362968260804) (lf 3482023) (lf 9372026969911710318676)) (node (lf 26940786663461) (lf 5570617367) (lf 3490135) (lf 8781316788803793485836))) (node (node (lf 83572548509828) (lf 12282388643) (lf 1908841) (lf 8412697165899917639704)) (node (lf 1237015) (lf 55531042086981) (lf 13577312604388730732592) (lf 112162400469046)) (node (lf 12819095707) (lf 13893198023) (lf 3293463) (lf 5682227753418909384712)) (node (lf 57727649128457) (lf 123159866671256) (lf 3359079) (lf 7969786150348663422988))) (node (node (lf 1302673) (lf 1107989974220161190) (lf 61030076604459) (lf 128654135607336)) (node (lf 48929945346057) (lf 13826056386) (lf 1728691) (lf 123159530176596)) (node (lf 1335331) (lf 123709085556881) (lf 3178809) (lf 7969669054559328321544)) (node (lf 1044931881915941000) (lf 17114603727) (lf 3539315) (lf 8560036929110215540756)))) (node (node (node (node (lf 1597573) (lf 8560036937906308562980) (lf 1597573) (lf 1597573)) (lf 4228243499) (lf 7181475939) (lf 3473791)) (node (lf 14026940553) (lf 12819292335) (lf 893029) (lf 1966192)) (node (lf 972865490711134344) (lf 1053962173398221003) (lf 25636626494) (lf 139653681234026)) (node (lf 1368103) (lf 12544308436063486623764) (lf 3178833) (lf 5903624713299868942348))) (node (node (lf 11074183301) (lf 1450033) (lf 128108474179749) (lf 112160387203096)) (node (lf 12013756563) (lf 5033746499) (lf 1144046262788374702) (lf 136354072559706)) (node (lf 1302559) (lf 114362968211596) (lf 3293449) (lf 9372063005305799114848)) (node (lf 26940786663433) (lf 8120901717) (lf 3490139) (lf 7010456379322219577356))) (node (node (lf 630797) (lf 4228309031) (lf 8121098345) (lf 112161460944936)) (node (lf 100615582834835) (lf 125908377182403) (lf 132506789224625) (lf 125356540198966)) (node (lf 1564831) (lf 16040714439) (lf 3244321) (lf 6493884492663606050824)) (node (lf 128104447402149) (lf 1794139) (lf 3391851) (lf 6125012668180596998164))) (node (node (lf 1695903) (lf 9076653868811560468630) (lf 13355929156955920744490) (lf 8855355982071061905448)) (node (lf 5972893717) (lf 13826056386) (lf 958549) (lf 136353669906516)) (node (lf 11476967587) (lf 1008921229322190992) (lf 3359035) (lf 6125057697579801018376)) (node (lf 11678343330) (lf 139653010899150) (lf 3424633) (lf 7674638249566820237332)))) (node (node (node (node (lf 106663500726404) (lf 7305703376888051138596) (lf 106663500726404) (lf 106663500726404)) (lf 7449600047) (lf 15369789603) (lf 8412471985918548705304)) (node (lf 7674638256168252833928) (lf 17114325151) (lf 69826572574827) (lf 125358016593996)) (node (lf 6107160603) (lf 44535388921925) (lf 140204310388927) (lf 8855392030659290234956)) (node (lf 100616656707747) (lf 117112149942421) (lf 3342673) (lf 6493920523659648335884))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 125909249589412) (lf 125354526933016)) (node (lf 5704458261) (lf 15235326147) (lf 1144045712696787118) (lf 136354743648356)) (node (lf 2080595991) (lf 7449747535) (lf 3244303) (lf 9372063007504822370404)) (node (lf 57727112241161) (lf 8120901657) (lf 3440993) (lf 6125039685380314759180))) (node (node (lf 13691388045) (lf 105015642841255) (lf 136905372803301) (lf 136350717116456)) (node (lf 86871620378770) (lf 125908377182341) (lf 132506722107568) (lf 116561923440716)) (node (lf 10805829785) (lf 62128917192781) (lf 3227943) (lf 6051198663690790535176)) (node (lf 97318121808009) (lf 1558295504352788506) (lf 3375473) (lf 6051252713483388846100))) (node (node (lf 2214731785) (lf 8120508441) (lf 130857656139978) (lf 9372026945722454507560)) (node (lf 88520954929301) (lf 12175328513094859710530) (lf 139654621749430) (lf 131956025983066)) (node (lf 12013854883) (lf 1728595) (lf 3162431) (lf 7969732104954111623176)) (node (lf 3288686629) (lf 139653010800798) (lf 3219847) (lf 6125057705276382412822)))) (node (node (node (node (lf 4630814725) (lf 7305703377987562766374) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 1876069) (lf 1245208)) (node (lf 3422740499) (lf 1564849) (lf 140203907735787) (lf 139651667968076)) (node (lf 14631026843) (lf 12249124497688531386380) (lf 3187075) (lf 8855491109851092566092)) (node (lf 100066833784994) (lf 972894631594852500) (lf 3473749) (lf 7453151215494289850380))) (node (node (lf 1188972293469052932) (lf 132503030800529) (lf 7449944103) (lf 139648178307096)) (node (lf 116558434312338) (lf 14161633475) (lf 62129856716849) (lf 139653681234026)) (node (lf 10805829783) (lf 14027448523) (lf 3162391) (lf 9372063014101892137072)) (node (lf 7046766629) (lf 123709622493337) (lf 3391845) (lf 7231862344203410636812))) (node (node (lf 385055) (lf 135802505322663) (lf 131957033566376) (lf 112161460944936)) (node (lf 1677910037) (lf 1026937276495052932) (lf 2023635) (lf 131955086458956)) (node (lf 123705863905425) (lf 123709085573325) (lf 3178801) (lf 5903633718300100444168)) (node (lf 792726454291169416) (lf 120410617757850) (lf 3359091) (lf 7969714097152671875092))) (node (node (lf 5436088337) (lf 171531867324440) (lf 7584194667) (lf 136351656640566)) (node (lf 119307280507017) (lf 129206509478091) (lf 136905708339416) (lf 136354475212896)) (node (lf 1351717) (lf 14698586323) (lf 3350935) (lf 7969741112153366380552)) (node (lf 3288637453) (lf 193520556769360) (lf 3441021) (lf 6125039693076896153626))))) (node (node (node (node (node (lf 1161964990027153412) (lf 6494001601647080685604) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4228259887) (lf 123709622460577) (lf 3383707)) (node (lf 14026940557) (lf 1564735) (lf 7584194637) (lf 1835104)) (node (lf 720660063086346376) (lf 129207314768067) (lf 2089087) (lf 139653278580836)) (node (lf 125355601207458) (lf 981901281160872082) (lf 3244363) (lf 8560081958509419560968))) (node (node (node (lf 10000375941) (lf 8781541988576371720240) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 128108474425541) (lf 131951596797976)) (node (lf 10403111059) (lf 1597507) (lf 140203773485263) (lf 136353669906516)) (node (lf 2214764557) (lf 936861435992506508) (lf 3178761) (lf 9372026973210245202010)) (node (lf 2751782949) (lf 188022394601494) (lf 3359067) (lf 8559964867118130970636))) (node (node (lf 92368641532036) (lf 12282388627) (lf 7584161893) (lf 9372062965723380514840)) (node (lf 2080579607) (lf 11953940561512599404548) (lf 132507192074449) (lf 116560447045686)) (node (lf 1302683) (lf 1695947) (lf 3440925) (lf 5903588682303826657288)) (node (lf 7046766601) (lf 136354006204568) (lf 3408231) (lf 5903633724897170210836))) (node (node (lf 1433745) (lf 1107989974220161174) (lf 13355938164705535475786) (lf 131952670539816)) (node (lf 5972893719) (lf 13826056386) (lf 135255098540210) (lf 125358553464916)) (node (lf 2617548835) (lf 132505178579089) (lf 3227961) (lf 5903651732698609958920)) (node (lf 1400875) (lf 17114603679) (lf 3252619) (lf 6494019607249497178132)))) (node (node (node (node (lf 1335443) (lf 7231889378995314442276) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 876643) (lf 3506559)) (node (lf 11879587985) (lf 12819292319) (lf 893005) (lf 2031736)) (node (lf 972865490711117960) (lf 1053962173263995074) (lf 210015244632126) (lf 136355548954736)) (node (lf 2751782947) (lf 12544308436063486509076) (lf 3211601) (lf 6051198665889813790732))) (node (node (lf 13221666949) (lf 7583703081) (lf 127558718603460) (lf 116558433779736)) (node (lf 14161240211) (lf 13356277955) (lf 1080995317913600174) (lf 136354475212896)) (node (lf 2214846491) (lf 1695823) (lf 3326217) (lf 9150639028225121796196)) (node (lf 57727649128487) (lf 5973385241) (lf 3318163) (lf 7231817308207136849932))) (node (node (lf 112709673787525) (lf 4228309015) (lf 7584161833) (lf 116559507521576)) (node (lf 100615985504407) (lf 125908377247941) (lf 132507124957392) (lf 128655075131446)) (node (lf 1318945) (lf 1958095) (lf 3277089) (lf 5534689829625983565832)) (node (lf 97318121824393) (lf 190221619183690) (lf 3441003) (lf 7010456383720266088468))) (node (node (lf 1695919) (lf 3691323417) (lf 131407411962059) (lf 9150503887250951602216)) (node (lf 2214797321) (lf 1663051) (lf 17114800375) (lf 139652204838996)) (node (lf 12013838499) (lf 1080978823360118928) (lf 3391803) (lf 6272631650169745866760)) (node (lf 128654538793122) (lf 123159933730974) (lf 3449251) (lf 7674755343157132083220)))) (node (node (node (node (lf 1089541) (lf 7969786163542802956324) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 15772442819) (lf 8633832914803465977880)) (node (lf 1204243) (lf 140200551833775) (lf 8523751535) (lf 128656551526476)) (node (lf 120407194820755) (lf 44535388921869) (lf 17114783935) (lf 9371900864724097204300)) (node (lf 100617059377319) (lf 119311307415701) (lf 3375445) (lf 7010429357724455305228))) (node (node (lf 9740061028098951421956) (lf 16174686383) (lf 127558718357668) (lf 128653061865496)) (node (lf 117108257235091) (lf 13624729795) (lf 1974385) (lf 139653278580836)) (node (lf 4228112411) (lf 5302214727) (lf 3260687) (lf 9150666053121420951658)) (node (lf 3288670245) (lf 66526963769429) (lf 3490145) (lf 7010483400919983849484))) (node (node (lf 13691363460) (lf 105015642841239) (lf 132506789388457) (lf 139649252048936)) (node (lf 100066162573463) (lf 1026937276964839618) (lf 811091) (lf 119860458373196)) (node (lf 123705863954585) (lf 12396644407632502292496) (lf 3260711) (lf 6272559592575707807752)) (node (lf 128104984289445) (lf 14698569931) (lf 3408241) (lf 6125039689778361270292))) (node (node (lf 3288473609) (lf 171527438139416) (lf 130857656139946) (lf 1490998)) (node (lf 119307280507029) (lf 12175328519692063694914) (lf 2039929) (lf 136354072559706)) (node (lf 15235080355) (lf 696403) (lf 3244351) (lf 8560027915313891016712)) (node (lf 3288686605) (lf 139652608147614) (lf 3375485) (lf 6493992586751244533782)))) (node (node (node (node (lf 9463472261) (lf 7969786164642314584102) (lf 9463472261) (lf 9463472261)) (lf 11745452199) (lf 57731139018789) (lf 112160387203096)) (node (lf 10134659219) (lf 1564833) (lf 132507192090831) (lf 119860995244116)) (node (lf 119857371898002) (lf 12249124497688531337228) (lf 3195139) (lf 9371954912317672259668)) (node (lf 100067236446375) (lf 117112082825364) (lf 3490133) (lf 7674512144379207122956))) (node (node (lf 1188972293469110281) (lf 16174686353) (lf 7047012391) (lf 8412634115505134338072)) (node (lf 954846693886673028) (lf 15235375299) (lf 62129454063665) (lf 136355548954736)) (node (lf 12819112095) (lf 14027448519) (lf 3211543) (lf 666609718516678668)) (node (lf 57727112224777) (lf 136903762026649) (lf 3424613) (lf 7969732107153134878732))) (node (node (lf 647199) (lf 135802505322647) (lf 136355080077480) (lf 116559507521576)) (node (lf 18143619768329) (lf 1026937276964839556) (lf 2023603) (lf 136353133035596)) (node (lf 15100813465) (lf 132505178595533) (lf 3244337) (lf 6051207670890045292552)) (node (lf 1044931881915957412) (lf 15101288655) (lf 3391859) (lf 6272631656766815633428))) (node (node (lf 5436219409) (lf 4228210715) (lf 7315742821) (lf 139650191573046)) (node (lf 88520954912905) (lf 120410282221763) (lf 16712122600) (lf 139653010145376)) (node (lf 6778331173) (lf 14295916739) (lf 3547567) (lf 8560036922513145774088)) (node (lf 1351139265060569100) (lf 193520556769312) (lf 3473789) (lf 7010483408616565243930))))))
set_option maxRecDepth 524288 in
private def p20205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258624e847892bf0874264824092bb01bc1b6495b8436053448b4949829a25224acc49f00e1255e04f80d892ab00c416c492f829224ba173c2e701a9254e011804692a3052406a494f8012011249ec93d050125061a78940929b0d2c1f8494b84be095c2734949845221724a3c34b05d52516208847a928715a42ab49418a3224e249fc251118524f62b685f69277004c16d4937926e14b22c6c5830b1924e611484b2926f148c118491584920362481c34d00e123f612888af0a86230a040c081008d234e2d383ce917b0ad415984e68c0f00dc45e88c28c07234c28446018bfa17fe2db83fc8bf702441b645f9813e03522fac023008917ce06f88c28bdf021c028426b805224aa131c26309be09aa2f3c4f904f5178601080448bb701d448a45d3840a240a2e8c207046115660988558871f13b41c7438d89da0e321c5c4ed071510962758424884313ac210442389d6108a2e5c5ef0bc117262f785c88b4717bc2d145bf8bde16fa2dcc5fb0bf1159e2f385668b0717cc47e457f8be6160a2b9c57f0ae515262bf85488b6f16e42db45ad8b7216b22cfc5b90b3d17162ed85d08b17176c2c545c18bb617022d7c6070b95165630385c48afb15f42ca456b8b5e15aa2b4c5d30ad1153e2e9854e800f17d400345818bea1602282c6030a0917f630085048bf317e428245f78bee14122f2c5ff0a09178e2fe850489b3179426c451f8bc61362003c51f000d230e04d88c2926b0cfc1754873805a21ca429c09110a50b9615b82e4926702344264859804a2162498c01f01020112497c22911b124b620b80149257020c0284929827a03e4069492783b20612476c13704a623b2173c01105cd24960a0840302c5248e0a083f68af716bc2bd400584a200122c4c57d0b1124861a18328909f008c427491f827a01c248ec34f1219246e01288428a6f022402240638a6e018a48cc093067e01c248bc0930a830d04038453583b6011a298c0630a6214d42f985e70a4e150401b80cb034609240cc454d8a9a054a47fc2ad11fd245607781b1006e244e0018192915f082c45745858bea1612488c21700e1243e042890c8ceb19cc24d8674921b0864038490b87f20d6a484c34107ed241e1298004920b124c3864903835a08c443788ae8b1b16341ac48b7916e018a480c529007514ee29d806291ff119417b48fd8a62018a41ec0630a6217cc41e45df8bf6177c26c48fb8352006401b455981be01d40d68205000b231c2d785590326001400188be918f14b42a288c68af3174c2bc48f9899a090247bc21d096923d60a580d491e705b40c245338a66018a478c21d099d23be0b5818491db026c06548eb86f60f42474c6090adf17ec2b7454d91761532467c085119d239e0af840891cb08640cc48e38a0a17ac2fd85f89147086445148e186e60ffa2f6c5ef0bd914e629c80628b4b16942dc860e8b3317ec2cc48df832e099246ec083114d181630386050a19236e07c804891b30d0c03848d780420122466c081119921d601188748aab179c2aa45298bce14a241ec55d046115b6303856c8bbb1364282883d0bb9235628688d38a0a20f430248d1884622e626c88b90b75233e0148050919b007c02848cb8a6a018a464c34707ed148607188a881ff008407f451d80ee070407180630a6214d428e85210a4e1504463c0370002032a426c0231099231619e80708ac3158403148bb8bce15022b0c53710d6032a291c5230ac114f62f9853c915300dc03188a90a4d154645d8550918704d406548c18be6154245bc8b70a71150e2a185d30aad22fe0658037117b14f445dc5f30a4d22e630385dc916f064c45ac5230ab122ce30485cd8bf61732458c55900c6148c29c418b844207c20c3c1870016062a457c169032522b6053811e9157018c2ae88a98be614c2453c02700a1229603280670535228e0b581989143089444fc16b0335227630685d98986149629285d88a17142c41bc83709f5226e006801303092266012884682ef0d44192417582ea05dc27348978082043244ac15107fd224e278850090cf219c00a45e18bc21362448c36709a5166e2f7859a911f13bc28d45a78c0e169a446c3d109b216a42f785e09117165c2d0c6070b41222620d84e6910f08fc11b80708837003c008841a910b03241d34883844207b2440c21f03dd21fe167832490fb0c0c192487b8a12130430286070ba916d627d83fd06e717b42f785b486d70dac034837290f3002400882d890ef05b40f6487583b20122439c0a3017521c607a809f017521be2a885f30ab915d62f9857490db01a4036816281ff022407f804490d7174c2a148698a0a16fc2f785fc90cf05bc0b884e685cb0d141724865868e0c42431c4ef07d9215e048885690c3133c26a885f843a21761a7807090b705041f748598112215e082804490ab13bc2804853880a21461a08370909f022c0ea8046909b0764023484b843a12ca420c2b11081212619f83f1855e0b9a1f6c3f100da0fb2423c08d008d21160a0840506820fca421c08d00892106190833d061120fe19f82e4907b181c2fb483b844607c241cc17303d911ae24082f108d516f62fd85bc8ab714142ad85db0bfd20de2f488358c0e1812419c3c10a01046e057811a90630dfc1c08014905f120c35c482d82e6087c0d046cb87621b2a27dc4e909f5) (ReplayFast.packedGroup 6 0x167c2e143d58b560f5254cc4f304c92a5e15f82b1085d22ce34f88b30d452a5622684fa915b050c4564a9388a6130a459c8b30d512a462058447090a1ffa547c4970a1122ce45986a48e43125c3904a8d86be2a2e1a484d294cb29940864a8988aa10c2543c16d08692a161a8832c8e13125c3844a83818a0e9a2e7c5cb0b9d2a0624b851094ff10fc41b45738ae60a1253ec47d0e610ede1db87048c3709c430d48e984461342397c8e90a211ae639b84850e5d1ac635c86b108fa1aca35cc48508fe1ae2515c079145525ce018897294f7052c06c4a2f840e28ba002c1b10009274e03f89d292db08444b64a79811a17822e9c0770ba522ce24a88b293cf024c4f349f1828227c24bbc09312ed25d609c89748ba301ec2e848ff866e23fa477c1cb11dd28fe1988a3e94a704145294a51828e2942521c147148503d609e80f4943311f450c49cf8116273a040c2270341007e00f80808237051c08d4839843e20e253bc02903110c36186830b06fa29d6158839e94e70d3c538c22300e129be1488a2494db112c0bf848d139129ae10c819e833b05ac0ce4a6981be1d42533c4e504d123be01188ee914707244514a6581ae255c0874a63810e0152530c349044611cc2574a5f82ce069c0c94a5d869e053428c83f2900700b406047bb89121c823d8c7b10f76200a3a7c0ed0e9d241624b8904889f1134227866894b70b1432e4a5993c61c1252bc1670422064a52ac147018520de41b8508947f0aac18a82f2910305cc4404809901206b451f4a538112012a163c0ef00ea00da00ec01d083e0b1a528c34707b60fca527c417060211d2256c16b034112ae255806f0959293626d84e103a205d4525c21903351f2601580508eb71d6c07187c8949300940224a31811628c2523c48b084129161bc838a94870f6c08f4a41870e139a3d8c12702421ec251fc1a9102928f6217890789c20e7a47dc2530ab11d9e0d488fa89fb13bc27e4753881610823a8c211120d1d1e18184748e8b1d143a9874302461d423a2c7450e8e04943b34745824e04843a24a3b89de13fa51cc48513b920761bb838a8feb0e8c3fa4809901206e440e4785834a06a43c2475d81ce1d7251bc0e10e9d28d63ae80dd0ea51f1e07780eb01c61f1a2ffc50d0bfe183a519c4f109fd28c60ed804a945f06ac118400581c60012516c0fd01a928ae1ab890192021642514c0250091289e1588308944b13cc28d40998272026406e897481eb03d406a4a23805e0b6a510c2d5005a10d22d6c34908de0afc18545718ae216b41e845ab8b8a16aa50fc97b0651287631280b50d41223612181131119273609f89da916711f44e684d708ce22cc28449cd939a0f3a4dfc411128a26fc23a4a1b86060caa4dec431085e00c44de431f891e01342f2858b063d2866249840f08cd285e1de89b6942b00ac02b4a13877e1402508c5a1074d222e1bb888a93fb02d44fe446d890211b2507c40b09d61772506c3550c0127764ee83fe941720d4288451f8a3e167c1c54a09822623aa503c2db073d2816248851094071f54091878e9403111421849fd86ee0ebc1c6488b81920ebc05a83a711160e32236c40d03d20bc423649918bca149426045d98bb217923ffc5e50b8210823ecc5c508d11ede4c884688f5b1eb44fe87d9024a1eda3d6c7ad0ffd27fe29285e4934326841c548e3893a134a3e7c4e911c51eb63e781270f5927f609081230f2d1eee09287ba93f7087c0b9819a93f308640b581c9033527de2dc86090a2124f624181e9127927d60bc817b09cd27ce0b581cd033527c620183f493df04fc03849ed811e27ae0a0807093d30d3417549e7899a0cfc1b749e5842e21da3c3c9e50f0e06c441049e5838606ac0e0877e93c71134224870293c318142f44317862e0c543cc40e58f4203943c449df8122020c3cf40bf805a02fa4eec5b70bf9276e11080708137026404d878a93b300c400a44b180d2019c28c84b093af01bc03489d58336002c02349d3897a08c24e8c143014e03624e7c219039e09024e6c5ad0c1e272e24a85089393102c21149c786ee0eac1c645958b2a16ea468c40b11a127162cd860a931b13c44c640c38142046205ec0c3001202f24e1c4e1085d27061be8398937f088c43b42df884216fc2e742d785ae003416f44c58bca149426249bd85620b624ddc455130d26e622a8502936f0df41cd49b586fa0e7a4d9c37d059e0e7a4d8c1df0822089c25a49af847613424d6c4e1086210bc01882b305b126ae11d84d493530c0c1ee49a7859e10d24d2c3630811268e1c689a18b3e17f24cfc41108e9267603281189337105400a4999890611b22c0c5810b1d265e20a8413002926560a281189327129403849918b8a17924c7c0ad0231263622a84fe9317088443b498988ae261e208843091c7238c27d49858bda173a4c1c34113030da4038497f810601c24bec0090309014e015805292f70c3418882b1065925e60a080910a81132e10e84cb068612ba1ecc143014e046208dc3d9023525de0eb88f892eb093c06545358116009429a4973885a0b6a4b8c13b023125be120806f06dd24b61088137116d0aee20c892c85730aec15c84e692db094c4768543032525ae0d888ae92d322f416c45a98b9616a41e748fb82ce23ec2a8819292cf0d341764965810a229a4b1c411085d)) (q (ReplayFast.packedGroup 6 0x2f763cb878b17b709fc3c9454d826203842a680ca97b302340254bd78012236a5eac173043e06620a1c0a702852f4e52689f908692f465e383dd08662f3e1588b12979b089c0cf435986620d625e5c03103112f2622984850f9d2f1e27083dd057e2c4a4a1c347061109e61268b99128609e25e2c42f168a0c843e24bc390620e625e0c4910a152efe545849f08e92ef624f8476977705544c2c28f054905de0bb8984977308ec22b84d0936308ec22b84d509a210c41a189b0976f00c45b047d989d61f625dac6650926199a00ec315003925ae128896a976702345d8c14d0a8107c610f807082f707c40f6817b08e92ebe0538a42975b104423b4bab893a13425d4c2a1020d2e9e24e8476974b0efc42a4ba380ee00ea53fc44114fd2e8627184db04d12e7e24e899e973b166440e4b9b920e10d24e9c20913a503d604f80f4906713c44194a3989d628e25ccc24d14ad2e5e00d8038972b008c4334ad589d62b525c9c3b509f52e4644384d2971f00bc16c4b8d89de20ca5c5c09111b12e2622b8430970f0ef41cd49938946264a4bdc44d12f52e1610e89ec97070a541498070970308cc15249e193c213ea310c62104ea193a5bfc0cd04d12df611384d096f7137426f80b096f30b3c2174b7785a62c3a5bac413059a10ba5b9cb6107b92dc621b843108260b625b7c263039210c45b6c4e309b6099a3e2c411137a1f125adc04103c52ab620a8aac953b2744085482589422da42694811859a0dfc1cf47c596a22d6a3e1ca9d03d91efe3df88250f8a07ec40b47bf8f7e07d40fe87c28f7f1efc0fb881093330d041fa46bd8d7a103c0f4899896d72abc1854b69842e087423b4b67842e07b258bc065162d2d9659e8b3a8287050c06a4b43882210c45a18b63806210ba58ec16d03e505be271816f16391d6e137867c81bb1d6c07580dd0ec925f6007897c96c30ac400a4b5f85622a2c1844b5d861e104c158843496b7267c2088b45155b002c0098aac857b0af41844b59815603625abc39f07421374272838110620ef40b5895184d225441324a9f80ca2a7a5aac22503352c2658483dc96a708a425a4b518822267c23d816d16892cee26a8b3b09a12d3e228866a969b29ec0834b4b83e62d144cf4b4984d22d1e05584e68d7707a435d4b4588f612840f64b43882211ec47984309673091459c4b41967a134a59fc14b02192cf6033806909692cee1a1836c9673091c00a4b3786820db259ac22703352cce272826495d713d42734a5d94ba2baa3c3c787038e070c0d98778814b13c459840a3814602942734b31848e099233fc67f04e2195a597c14112fd2bae0a5826292f7121c3e746d795d61b5a43dc49510f519061da86408c771bb41d7863a85f30ca44bd82f910c918de37483b90c6d2cb61d686e896570de41e84b2983c617d40ef4a058bd6182450284fa910b0dec4424ad1858a1b7a1e8c3d10bed16962d28508953f01a41fb4a0b858a1b5a470c447092611a21b2c36506ba01c233ccad10cf116ae0a788e088cf09cc30e43d388ce16ac1e9486985920e7a2d2c5a5074d16be54f865688d3123427585b90bee21a42eb85af098607d423448d391a616ea2eaca0b0ba913f622284fc91d723ac3934469881a11a23ecc5e5081a1f62593c19108852c961a7888e964716ac233438780260e1a590c5a70b752c7e15c82ec884b0b145228a9b08492c762178b1b8062061258cc06907e92c5e036836c916701bc1f7417785de05da351c22f09851a4e349869f0d460bc445943d18b4e0f4258ac3550dd528661788a18958b2b141ee4b13868e0c2a34bc4830d2d2c46005801305b12c3e22b8183086d1eee24187ba961b12243e74b0b882a060421a4b09868e0fd2583c37713412c1658283ab07621bb2582c6e5075a1bf2581c36706512c0606a826295ff0d543404afd881e124c2344afb8766187257cc287054918ce1d886328d2f123c34b4633876a18ca57bc06907dd2bd6108876694eb29d41954af38656021c1b84af1842e07ba577c2b106152bb61df85028e73120c39c471d89061c72575c3550de92ba61d88836863b0d54026831c95cf0afc217473989121ce2572c45914751c76244848f0e392b8e0a889dc91ef23dc2674ab3810a134a16fc40d1566112416f4ae187521f3a08fc06d023d2b7e466832c94470df45114add88ae10da56dc415030210c2511c399136e0ac45114ad986fa00c456bc02d073d2a1e54381ee95ab12342dc4ad3888a28ea568c2730c492a1e20a8a86959f126c2844acd86f22682554c65104e219e2315c0b50c552a8e4788aa28b872aa42e148e580162392565c4f104c913f61d484fc959323dc55b499b886e10c4169899a91e323c426a4ac788ae135247bc8f709a92b1626e84fe934313b44d04ac38476134a560c4f115692afe1b184ce957b08f411a8070957700a402b4ab98bca17145594ab788aa133a55ac45b09fd2abe009800d155d2ace207849b08cd28162228a05099d2ac6116835109a92abe15f82b1086a10bc22b8184955b0b6421a4aab889213ea554c59f071d2a2e19e8a8a954f0cf41854aa5858a2072551c349096921a6206847f084721a42114aa186420cf41cc837f06fa0c424c2ca19130a2a5253ac311067a0cb21ffc015017629d21b9c3ff06e613ea54fc2750c552a76007811e9537) (q (ReplayFast.packedGroup 6 0x22c0ed884d008e19743c7800b034e292c3c8416595de15545998133026204bc3cb87890f162744124825b0f22297c0d581930f1e0594011892696672bbc19882ad00fa160c299854b0aba1614599878f10ea2134571806700ca01a41fc82a907de1e441e681ab05e60d541184b3395de0cc403e85830aba08b40a781b707aa08c43d282a5096e2502577c201040608143c9879102e6074c0cd4ae381b6054a522c791088224b61a787a492031e543b489fb17bd18f6034863c9087011c04586ef83ea1e52154c16b0396066a021c2a900861e22154c3a305521e840828a3106821e54480879e8087022409e80f901aa002442180430f3e1bbc0ed87948b0304f407c8bd701a9035e1a782a90f1204f406b42a987461e8408288590806216c4da83c481af022407c80d50286035c03880090f16092410e82290446089c42180430f2a1e5c3c987910f3e068c03f8169125900761548a35148a1e5403f84bf087e1e441138ae306921e741ac858100392b8e04489ea958b01e401d4a45946a27143d08105011210fc3c881cf0086002c59a4a3787461e2251ac43b0f490d6e03f84bf06b5271621d87a5069e10ec4e287a4940710fc3c849c581120e8c3c4843f027a24de03882270f21240621d87a30dde294a37cc7a110b21e62377c6ef0df21d0a472c1cf11ca011a445c0cf04cd221607088c290c70c84577480d811a25223fdc33317661e7a3f9c2e50f351fbe172879c8fab2ebc3c547cb8f2e0a7c3c6477f83ea20e43c947698f2a1be43aec43b0f451be6104807f034611043c884bd039a1e3c00c893700751bbe0e986e188821e4236cc1a70f1d0c6e11e84d5011a079218cc3190ed2038c3f9431981e61d7218ac3150fde0c643cf431586360c543ce46d380f224041ac466b88be133a31ec01305d918d619983fb06b5163e18a835908ca163c2c282f4818300bc0604359862a0d62318c1450161182e01280468b7b16f440681c70ed916f60dd81bd0efd0f060b78186871f13fc1c78b330f660f022d1cb69094213421e0c4dd0682218c1fa8b17028e26a21c7c503099e127c24884d511e20ea41c789630c6a0eec1e0863d14661874284860b0b4618242de866b0dce1b1c44286e307c601c411e86308cd70ddc2d280c90ced18f659986ef0c7a28cc44586d28c6b0e3c4b183a9099e124426a8b3307da21f433583bf166618d437f863d0dc21c1c24584eb15c518d628486090c1e16dc36c8ad5112a18d236cc6d90df6122c27585b88cd70ea4599866b0a12182456a86888cd71bbc370870706ee0b14205838b0b3a1704523844b047619aa318ca6d0cbd0e3e267849f16660e3c0a383f5071e051c267849f16661fec1fb438f9406133c24f88f109aa27b416183a909222ccc61187d507761f2c3fd83f7029605341c7862f0c7a2714318438f87522ccc1c786ef0df20de452285970b420e9c06482630da50e3e1d48a350f8e02cc28486090b320e3a51ac6e306f6169406482630d8d1f563ea886309fd271628489c514891f566118a03099e127c47884d513da2ccc56287d5072e30840a5861d0f8f1f1c51b8a349847133c59989bd077e1f545624a0389aa2ccc045802510c201140a38a03137930861dd83f496470c0c54f4a03909e261c27f850309ba0efc4d482d6937b0f041f647fb899e13541dd83e310c202143fd87d5860616b43ea47fb86520b5c4df89868fab26f416b47cb93f2261c51981a10016004c16e47b58776140a3d9c4010a0507860d081e08f63057c152438d86ee0eb41c641238f62048a3c0c2a309a90f3e178848116460f3a0fdc1fb03ee1f823a6ca030f9504963d987fb024a1f523a5c1250f691d263a587810e9207d43a6478183ee07ec3b8476f8f1e107c3cc474b8e961dbc0fe8780920f0b3c48389a6983f00441c18c1d97ca0f7260dc3a910a930664fd8a4d08ed2a4e2428a9292730d2449c4c1781d606ec3084c1587b6216a609c3b90c39304645c84208fff102c3ff446b86d211aa607c00f034122ae25284d089af08d40cb81e288d7057420443d580fe22aa1e9c3d305e211ac26b83d487a7120417883d2970b2e145374b33893a2ccc2674c0d88aa2adc599cb3309a129ae5e68a6b09a1302e1318b3111e93026132826902922d2406a4c0786fa0e6c602ca5507b9300e2488a6e9277002c49d4c01804e015a5ffc2cf07312e161a78b84904f0ccc19a882697032eec1488a25054a056c4c94b3392b6223a469c379081a0b1452382f111a52086017839890330a24121828090030d8c19247ab824e04843d547dd89ba2cca337c3a9088a13e4281866e8fb70d3c25747d7844607ba0e1c7d7038606f40d988068faf1f5c0d381b710411f5e40c81ab10191ee622d85028f5f1ebc09281210f711ebe3d7812710011f363e687908fa7023441f800d00e2011c1468b8082471e843e981230fb91f463e881230fb51f363e681230fad2ff63c88bfb88821e6a5fcc17f0d692fae00c8bea838b071401f4bf7803200e23b2c0e101de03c43b24bf5801e220a5f9c41116d2245a5f8c0db01a92fbe4fa81ec85b70d1c51342b5856a0b6a5f6c9f511052fae0dc803697d3288c1ee4be7877a043a577c33d15dd0a0e121828297cb051c08c4a3781d2053c3e38a3697c7096c1524be188562f2a455c2091156274a5efc1f50f25) (ReplayFast.packedGroup 6 0x2742ab40c580861e5c0628791101a059e22087a4818b08945d94043803a1e3409880430f3e0ccc03e80c50f22035c0d181b70f2a022c10c89d48253002c0cd40d7803a1e3409880e1066601f40628791049e027406b85450ad609da06bc01d0f1a04c4065809b00c6051c10382150f2a1e94045891c813b00743c680e102621cfc43580cb11860e9404b809d0136290c094879d0a8e05942e584390f4503161278167034e084445b4043849e00743c680e10262010c3c88167034e08440c9896d0aae1e2c2bc828b0a0e051c20089988087007414380430f3201fc44c4043811a007414380c500862db406b82a5099a273a06bc2c3003a0a1c0be87a3086606f420f866300ff073c1524043803a2394152401d80861e8c03f86f90f2e035c3cd81f103961e3c00e879f064e14dc3b785750f42215c004843712521b3412787888aeb035c3cd832701120e8c4a7453781ae1e6c42c85370d961e82193c0d70f36010c3d1807f03e2072c3c7801d0f3e065c4bc41f180861e8c52987a101ae1e6c03f83a30f12236c0058b351469035e06b81a300861e8c04481bd12a61e3a06bc07f00861e8c04480d7027a03e429b879903e21e540e78219121a294c48c83450f420c9c18a866e83e3035c1a5857500fe072c3c7813d011207c45ef45758b02035e03f86f90f2e010c3d187890b0e0d2c3d08575049e035a2bac07f0112050403882270f4a24343ca82010df21e5c2b3855f0aca15d40a08139049e0a2c4e985070f3e10141fa42e785ce20fa06bc0e70bcd01fe32d8a3700fe1e7c06b8793044625e206bc79111fa1e6c51b807f0f3e035c114821d0f2e1e5436c83a30f12050c13f878a81af079c06b8b8a80ff28dc02187a3011227143cd834d18421e4c03f807101af04fc09d8bdc80ff28dc06b81a30f22010c3d18229043a1e5c3ca807f097e0934517886f115d23f651b834d01ae010c04488fd0f1203e448f85f5043a077a47eca37011223f44e6804491fb1e4451b8c210f260d3406b81a301b61b643ca88fd043a1e2c09d88848a6f009429b4a3780861e8c3c88853887a1e92377c4f70791196e2c387a081af1e4406b87a5008610f43d140d78f22022406b879514a61e8432d879b18421e4c02586d982d2081402187a3035e036c07c878904a2064c2ab85690bcd1b2e07c8a368cb7010c21f87a281af022406b81050095035e3c880d705421b2a06bc0430f421e8c28182a10f2e09340d984f90cb5010e06b80430f351b2e2c0826281af022406b879103a612664eb82e7801a011a06bc089109a1e3c06b81db0f2a0b9c3d28c2117bd0b9e044884d0f1e035c0d186ef0f2e2e642aa855f0aae15a40ed8795049a06344e9879f05ce1e2424c86cb0f410b9e044884d0f1e035c0d186ef0f2e2e642aa855f03b61e544e9879f067e04f407c82e68d970314073826304f6101436540d78dde1e5c0c680890096011c07c86d90f12098c12986588087010c3d280d706661e7c263885281af010c06b87a4984f297c3c746f9811230a40238225027e02240e581d30f1e1e8c61380710f3628d41a1879f003b00744e286f89853089409f8023004a1e3c3cc8c2903a61e8c613879b003a1e7c5c58a349853002c5aa4c27811204fc1128c25869601c2377c34b0ddd231e17682af0f31126609c82070b0e1d0c03b800501c607043c888c70af6148c14582310a0e12dc28e832f09321e9411384b29847259c3d24c21869a022411189ea97ef21dc3c749cd801a259a377c089139a1e4c426878f17ee076c3774bf7811204fc0c68047001a01c411487a505da2ff24a7c789125203e44a74b47826204cc58fc78904b61e5a51fc0a9168d14be049879f166614ba485c25504ba2c7a297c08f0f1a022c3a180df0262024c3cf807300d201945fb85270a5e14a42c1857d041a083c3cb87a51282146425b890b07e91b6601186d893af275c1764937887e12cc26487a2910b022c03847fb8492096c442878886af024c3cf807300d201943cc8317172e149c297857f0afa28fc1ab83cd07f20fba2edc9350f3515de13f855182321e2a15cc4c70129083610688ca8067033c06d8249065e095c3a1803318420ae43cd833b0aa224dc3d242b9865e0baa019cbd704ae1d0c19780cf126a1e6c19b833b0f3a1e94200803307ea0fbc3c884f307ae096411384e700e216b423783670fb5095e07e8256806700cc02f8061065e0d4406780db04920ae43cb87fb0f1a043c20083f50a0e0a2c2bb85290aaa176a3fdc9df0aa11f4e1a1851908020fd215cc0cf065e0cec3d2851912920fd42008c2084af03e4599879f0fa61e5c12b825f05721e6c19d87fb04521e9215cc2b9107d30865d7810f011a2f5e599879e975f277c599c333066227663f7879a8fa71f4c046810e8fa71f4c087455180b60184197833b0f4a01c4111821d0f261e540b481ad0326154401f47d3819a033c19787d30f360cdc19d879d0f4a01c4111879304fe290c3c549d181f623d2493c8bd13b124965f580370f1e005c0b5801b002a22f43cc4587820a022449244b1825a04c409787890f1603f405380d482cb01f41568331124e1e5457781650b0e16444658133026204bc3cb87890f16029c2588635115b1e8407e88f489630cc425b84bd0f4a2524258846305ee0f34456492786a20bbc29a8327062e)))) (q (q (ReplayFast.packedGroup 6 0xc5c1a7866e836b00f40d781b50f2a22143a1466f862e029c3c5800f0d961e7433786d88d97004418b89670f360c9c053878b00b204dc05480ab007a01c4303853b0b12003c15686cb0db307bc5ed46cb807a118c17b83cd0d96139c2388bda8d97144c1fb453f88c60bdc156853e8cdf11cc5ed4607807a259c3cd83330f3e181c19b879c8c0f181c1b38369162612741fa4607895e12cc23785798a26139a29fc9670f350c9e01e807300ee01c41a1879e862f1e9409d82e98f2200441748bfa847b01cc03b807106821e7a09dc0a70f16303c12d8797001e09fc09d420f813a1d0c1938768841700441744059801e080410580590341032e00e81cf011a01043c687950f3e038425f8638818b00f406583a307ea1e8420181f080bb1e7c4ef8093011a1e343ca874301be071202cc2470492181c3d2820f0f3608f4231820b00c2017402c8201012e0044004800f0336068c2a187950406081c3c9879708e211cc12d825d09ce1e743c48831015e0ab43c585790e8600740e981cb0f1a1e3c4c387fb074614fc3d08585018a0b7417a83170f3d15e607185788c0f083c3cd820b0402003c104879503360c9e0e8875c841f082c02e80590402025c0078607049219bc3cb825b0f121b2c3d2820f04121e4c3ca89e50f1e066c19381a30e86038c00c88be8d9700444b3466f80220854611460784160804607423d841608f43d2820f11021e4a11ec34f04160804007803d00e207bc3c982030f2a12bc11e819a84171e44108879704162fd43c945e780260ba22c3c03d01b115163c680730f2a037c0988249007a07042a28579819615d6435852b007d151e4f987a28a8b025c08c809a8a8700f40e887a30a8608e44864543869a06f60de879a84ef14ac2b480df04ed12ee19a8215119512de0d68ba289630d3401e841f843a2212163c20d0f25093e127879104320744120424f807a110442f87a4825b00f400e878d02ca1e741a3890d025a22120a2c21d02cd020600e878d02ca1e741a3803d028a1e54045890d099202020a2c14502e705cc0db878e82e7213403389f303561e420a2caef096e00743c684b1066601dc41e4079811a0d044a3879b007a01e43ca8071121a04b610e808182ce1e4203cc22d011a0d044a3801d007a01c403c87a517fa08941524079803a08b440682a480ef01e403e8144807b00f43cd806d05d500f603b803d0f3e0ccc0408791025a05043c6807d029a051c3cb809b0422094c46585610aaa036c06f874301021e4403285f500961e3c0d18a56807b00f43d180810f2201b421f8546827707b43c9403d807a1d0c040879102e61e54102813a82e7019403581db11f104ee01e8743003a1e3409d80e100ed04ee03b81470f1605343cb80810f22094c476854301021e4401e87431266309a01ec03d049d01d603a879c807b00f403bc14b0f1101d615b8966807b1b2c040879104a60844096803d0af21e3403a8004807b02043c88545116a06c4040879104a600f43d1812d00d61d4452b80770f1e25dc3ca403d81021e440da817300ea1e3409e813b027e1e243c5879704a61b2c2bc896d10d6000c295803c849f05343cb417381021e440da80810f2204b40a5814d02821e243cb8a690f19020604081730f1a007409e866f0e8505ce0408173029e093c3a181cf01c21e240a482a4849f03bc040c17301021e540e881cf0db21e8a040c081038f01ec03b81458f1a00743a140818102157c294824f0e860074116814d054902060a28173038e15d40b581cd01021e8c3d282090975093e0b9824f0f4607440e687950f1e01dc5f5424f82e6071c127879503921e3c00c803c849f01dc0e2414582e6161c3a18145039207343ca87a300ee093c29381c4849f05cc0a281c9049214f42bc8984828b161c3a18249038e1e3c00c803d0a4e14f40a2858702e61e3c3bf879503a21e8c3a180190492071c096853d0af21e3403a824f058e1e2429580cf0a9e15a40a985e704f60fe420f4579827a04ec3c488c30f15051609f8149028a1e342bc87888b0f05cc00e81cf1309151e175879a883f13dc1e487a082e7052c0b986f883e303843c6417380ca002c023817303e21e220b9c6f90f1a04fc3cb813b0f1605cc5ed41f18e86037c0f887a50df205ac0b9878f0f26107c12781f50a8d07c63a180df00ea04b432d858703e2000400c85610f1e0824107879513ca1e4a0f8c6cb038e04b403a85870c0e22a43c58215028a1e5a0e3c1c70346019403589d4838f01ac3a181c70f4627cc0f841c7838e1d0a37cc06b03351b660a5814d02821e24127878c8a8f1e8c2a387948d9703bc3c6813d0cdf038c3c4465b86760ce44ec45cb83a20a922c3c24900d6067a2a3c06512bd14de4fd8792849f1d0c0e38797049e1d0c03a85370f1e006430385468b0327a43cd45798be61e2a21cc4390aeb1e3c0fa856b905a1e4a2a3c1470f1514de0a789f9054912ee25d82308873053c45182a4886709240d0441f82e61e4c0b5878f0026259c3cd83a30f420d3c4a48519029a14bc4f887d301290e96101852f0f290c9e0e78a4a83e306ec3c741bd869e28d204ec1d30eb9010e0218797013a1e4411281bd03e21e9421d87a303a627520f8c949037b02743c8801d0f1a0384045879503ea1e4c4fd80410c39027622087a51292022c3ca820514be) (q (ReplayFast.packedGroup 6 0xcd4427804700961e3c006810900861e6c4eb879104a2084c4588a5e808701e43cf82e100862ff2077c0790f3e00743c6803d096203bc3cd81650f3904b604682e68253071c0a940ef8692107a04ec0790f3e00744a3879b0f1a05943ce80ef013a1e54045812c81df1e3409787d4813b0274072c9470f35034e00e878d000e0fec456409d800e00f4516801d0f1a0ccc57780770f420fec07881530b06152a021c2e1013a03f43c480430f2a05cc06940438116213c472878f0492010a04ec09d0191034e3cd86e1003a1e34104833300ee02744e98523019203f43c481310a710326025804900ce04a2063ca450f3501664fc878f003202bc1a683450f4a1e7402c87a3037e12e436980c5929a1e62057c03d01022432056c007007a15da053c5270a7a230c01d4081811e1e3407789f90f1e001c040882d0f2614bc53d8788810327e43c78019011e1e34049879f00e62d1c04081bb0f4600dc0e8852913f62ccc3c9820d0a5e2c7a040c0930f3e023c3c68b4713f21e3c0398007037e00fc29480810f12096c3cb84bb11ea1e940198543041a14da040c07313f21e3c0df803f011e1e34124827680c7001c01e83a30f12096c06c4061835a08140e38007007a14a42aa803f022a036c072824901a5017e208843480bb01743ca87a306a2017c03389df011a1e343a180610f2202043c98063040a03bc0e382490ece2fda031c7950f1a1d0c3c880630f12001c2c3408180ba1e541a887a300be277c3c6808d0e8601843c880630f12001c01e891500ba1e5424883510e7e174c0fc899080c709442ac40618f2a019c4f9877f0f1d017e3ca8343007a017c3d08071038e08a411182270f2e1e4c3c8824d035622bc460852703ea1e3c499874301e600fa02fc4c7068610041b8405d807a00d202dc007007a035202cc1d10bce066a01dc9950f15001601e8005006b087448b40058f1a1d0c3ca8035065e00f403880050f2200ec2a2843880771e343a1832f007a00d428c83f5007a260c4a0400580b6017c0308004806b089c114879111f61e5a003c03d0022029c3c4820b0f3602043c580ad015e001c197833b066e0ccc3d2879d0f3e0f6c188830908de139c289884514a21e341b28227043a08a43c887950f2e01e447d8742800f01743c8820b0f36001c0e3823d028a1e52003c20b0f36029c3c483a30f4201743c88007026204e43c6879705e6059a003c0a70f1201743c88251000e1e5c105879b014e1e241d187a100b2025c06287a505e607c42b0400784161e6c053878900ba1e4402c809704a6232c29985610a52155406d843f05c61e8c0038a570076031c3c7400781b601743c880970012068c0c78007006a018a063c8750e85031602e82e880c701243a1405d80ba087c3c982270f4a016410c8795038e029c3c482250f2e04e429d8589018a160c2a585390af601bc01e80630f1a04e41f783f707f2141c0a980c905150316040878b04161e6c1e683db11fe1e72031c05d043e1e4c02c82190f2a071c0538789044a1e5c09c853b0b12089c3d2806f01021e2c105879b07461e8420182ad10b61e741e688fe80bb0174105879b001e018c3d2820f0335018e053878904fe031c064823d01021e2c056820b0f36016404b800f069e0684031886b018a1464279826684ff029c3c4823d00b2025c007827f026204e43e542f3869e14644f842ad868e305213fc4330ac1017611e80810f16082c3cd80a70f12016404b8011001e00f43cf897906821e340388131011a1d0c06f83a30f4210041f783cd07b61e7415685330b0614c42c2852700360064179805d0f321e3c18989730f4506d623987d68103020425b87a5036a1e440538789026a016401e821d064e09fc44280050e8509fe25b892c8103029c3c481b50f2209443ca827f0f2e12dc3d280a70f12082c3cd803d07461e841a78949128214643e989f10f3e025404084d484ff0c5c0e384b70f4a06d43c880a70f1204d4105879b00b2003c01e85150a6614e413f85850af61e4c1a781ef00e2118c239879d055a0bdc1e68a9f0a0e0a2a28ac20b0f36029c3c4803d065e0ccc038879f011a277c3a188fb0f190c5e25b83170f4912de0da82e8847b00f411e41b5807a06d403b81c70f3e1e5410c8916836b06d425b87a5014e1e24088820b0f36003c01e81a10336091c10780b10f3e0e8c1c287a1068210041f744b7814e1e2409a8059022212dc031886b16f6082c3cd8097001e089c0d08249048e0d3c062851904cd12de105879b014e1e24007803d065e0cec19987a50f3e089c5c58917034201c404685450e850cfe19f879e827706c43c8403b922600ea08ac1ad122612da053c11502761e94053878b062f08a43cb822317b504ee053878b022a04ec3c881b5844a1e5c10f8bda82770454037801105da2fea08ac0110cde1b6408a87a502761b8208ac1b5007a19bc0388073062e1e5c09d8791014e1e2c05580a900b2004437c87510eba1e7428a860709ce11c414d8793049222bc2a985550b0a232c08a853e8a2b00f418b85150f2d1d76237851509cd1d4637c866f062e2d4c3cb46f9862e14643cb41b58cde00440da86d985da1e6a0dac13b0f22059c337813b0f2206d43d183170f2e146425984c903561e5228ac51504be0a6a365c1b10e8519be09d8791069e1e941a58bfa862f) (ReplayFast.packedGroup 6 0x16c01c403d8a7a006c3c48007127e00ea01cc00300e6007401f87428067000c039801d0e86160c293803e8003006c3c4800300e600743a18797027200cc3ca808f0f1a037c01c879104a6000201cc03300b21e52019c033003a1d0c01e81b9035a00e43c7816b0f2100f60018073003a1d0c00d87890f2e04e446585550b06149c01e879104a6045201ec033003a1d0c01e80190f1e05ac0018067034100f600d87890f2e04e400e8743000601cc29040398006019c00e8743034606b40cc879080671e5c00d8789027200743a18249006614743ca4033800601cc00e874300361e2409c88cb11760924003803d011e1e342f985508003160c2b08527000200e200dc00300e6019c00e8743000e00f406c80d50492036c03a879500361e4412d826104b21e5c10381c1124a14ac29685690a4609ec118877f0f1e11342a3401b80ea1e5400d879b000e00f406c80d50066000c0398069003a1d0c102844100f21e9404a815d015a01841fa851911961e5c09b855080eb006c3cd8007007a036403a879704b61e44001806900ce11043d28519126d01d6001808f0f1a006c3cd8007007a036406a803301b60924039801d0e8604cc02c879104221d9c3c78441087e1e943d184c903ae01d43cc8357172e1e742948a61058d01d6216845c80b3000c00e80810e85006e003803d01b2035401980db000601a400e8743003602b41f88935012a0d5c3f7401b800e00f406a8003003a006c4ef810e8037001c01e80d50006007402c801b0f29016600e8351000e00f406a8003045a056c04a401b811e043a001c0770f360d2c00e874300ea1e4404e80030f1204e43cb803d13b61e4c00d8527118225aa001c0c50f3e02bc03b879b00b201d43c88205003a1d0c0d68007007a0364124801b0a4e230445781930f26000c17283f100e21e743cc822301361e9200dc0c50f3e01dc3cd801d0e86016403a8791035a006c463409d818a1e7c05780770f36016403a8791040a00743a181ad038e232c294801b0f320abc4b3809c8037006c56240c580ee176a057c65b0f4a01dc2c040ad81f6035203bc0750f2201dc3cf8079888210fc02e87a480ef0b8403a8791007a110406387a500ee29c43c9407780ea1e4422087a505c2031c03b8797045200f4038407780ea1e440b48333003a1d0c02c8205035a071c003803d00f2160c46585270aaa00fc0c980db04a601da03cc01d0e86016403a8791040a06b40e38007007a04e43c48079032623042938bf1007d01e603a824d0f2101d603a821f0f260894056879680eb01d43cf803d0a8101d601e80750f4601c41a581bc80eb251c3cd8059045a00743a1803d13e61e3c480892d00e1016602c879480b70074365405980b201e43cd405980b21e8c02d879f13ce2124172832a80b700743a180590f4601d40eb878f0032068c02d832f068a0d343ce87a5018a026e1a883150da60aac56284930a4e15fc17a405b803a1d0c02c87a300ea075c3c7801900b61e440d1803d158a149c4608b990f2e086c038407980b201d411d824f0f4501de06a878880eb016c3c880590f4601d426482370f4a11043cd803d184901d602d879100b21e8c4af82410f4a01bc10d821708821e4c3cd83f10f32118422e82ed05ca223c4a282a70f3a01d43cf832b13cd01d619c8077120a163a02dc0590f4607444fd8793007a016c3d2821900e229341a3847b0f3a119400e874313f21e3c0e881bb0cc9016e0e8895e80b300743a1805b0f2202bc0de8219003a1d0c02c833e80b700f421e843f0f4a1e6c10e8902808705d40cd401d803a1e6c02187a3140601e43d2805b044e27ec59a82a90f26002c421878e803b01e43d2805b003a01d43c8863d166901d602187a300f21e942588795003a02343cf84bf040a06bc03a85930a46026a03ac0430f4601e43d284b10f2a0074046879f097e071c1a682ed055e0adc3cc83590f39007603c87a5069a00f4038801d0f1a01e43d282290f2e04cc258879500861e8c1138791035e08040e3805b025a1e7c25f85d10aba160c198807480f3010c3d1843b0f3610f43c8805b00f2019c31e819a80f3010c3d1805b08761e6c21e84990f21016e01e805b0f2a01e4442892d00861e8c02d8795039e10f43c8407980b61e540e7879100861e8c10e885280b7251c02d879f0f36023402187a3007a10fc21d87910f4a089c46c405b928e1e6c03c879100b61e240e5878f0346010c3d1843b01ae1e943cb89490636032a02dc05b003a1e3402187a3097e071c0d180db01fa1e8427c89470f3618d42c8856704f902761ea87a480f3010c3d184bf0346001c01e820500f21e24069809b0ac615f41ad80d904ae035204dc1c7046101e602187a300f210fc3cd4079803a1e34098820500861e8c25f81c7034620f419887ee808700743c6809d0f1204c403c879f00ee010c0d181db03a607643ca87910f1e0384577825114be155c2aa88b50a9e157c094823106a614e2021c0e5003a1e3404e878901c203bc3ca80430c26032443a8791034a1e3a021c0ef0f2a2bbc04e8789003a1e3409880790f3e01dc19988cb1176160c2a580430f4a05943ce8349007a2b8c1fc83ef07ea0f6c28c809b12ea1e5a021c09d0f12251c3cd804307461e82021c0430f3503be00e878d00f21e7c03b809d0f1204c404580ef0f4a))) (q (ReplayFast.packedGroup 6 0x224c5378445075213240568b8100f1093e11a82c509161b241bb824e846b0b1424584ef156a0fc433283cf0d9e28cc4498445075205fc11a43cf86f2093a1c2c6f10e020de4178840f070a0f3c60186cc870b103c20f422189de12740638385044205ec15e8bec883f090c2d4424f8816090c12784fd18210e164b08385174d074e0e9868088332eac1fd84ce83a70c5c344848b08321b8c37b8a0b03a510663448173083e106421cc6e9087229bc363824306f6103421d44398dd21034248837b079d10661bc84190e16103421c849114de1b44121843b8b9e11b221cc40d079d10ce12186d0883f05cc20f8682884b057c24e823b15860c341b0842197060a9220fc115093a122c162837908321b442058243182211144d7833a88330b1424581d287f7256c51243f195a6234a1eac3a915490c5e34083d5062d0e1e0078386862f001418b86df0dba1b541f886da862f1a0c00283d102e60c5c16287fe87e312141d687ce87ab0f54344868307a20b1460d8acc862f1b9c38283170e050f5637886e30dea282c19f43d1890e122c38143cd85aa28841cf43af80ae2854014805e874b0c0c4a08478873b1bb45688704870b105c4a14383893a2ee20dec1bd10f90dc6164839886b728fc06a435981760e6a101c37704050d5e225875286a70ebc40e434d83521fe20d5c1ab0ee10d2e23e849309810d160dc877c867f13ac548433b8cd2112c382433988ea11ec1118bee866f0b3c51e4125882a05ac21841218e9a049409381210f510cce0268000857b0f5c1a382bc80f701ec2a6433190620e7a197c27707390cae2738327870a0e0c00a432582821022060c803018210d218cc4f114250c5e1d6897a862b1164519430d86d2134a17fc3ad0c810bde1d686a88103020431342f58fce1fac25e87e883f707ec00042f38e7a111c39a41af81260dc20ccc1af03310bb61b184d50652021417440ad858a170c056411b823629541cd42e986521f2419242e7891a123c38d42e5811e0c32171c4c917590b865ff84e1134d0b7e230898685bb02244a942c78c561aa20cec19d04550ade0898379056b15c414142af90f2030203cc0790c450ab64c7888902310aae276864e855324c45148bd906590a9e21a805f178d0a2e1b184d484ff20b40d08227175909f604681dc84ef02dc05c8014800f0244003426185fe307a12bc15f17cd094e03588b284a305c45f0424f89da147a11ec247169108d62458424846311fc16f422582a618ea10fc02d10cd086e10c89ec842f02ec05e802f1381084e0aa82a4817f00b400a80bf031208461668bc2841f1374533420d844a067a0e9c40b08920eb40e9420b833627e420a8430841316ac27d4165892e05920e9c1d31039081e1ba8a8300c508162438a0c80eb050403a40d3890e034a101c4ed1345080606a883301b107fe0cb84ae83f3044c1e841f78912178a003c343000d07c6015892a83b30a8c26941d3953610820e5c37f011e21a20e3c08505f107161f383e5110e14644c98161054906fe272824502322dca0dec2dd00560ca20d9c1130e4d06be24b849b0e6d066639e84930e7504ce09989e083270fa41f58070831f01342ad81fe82e713ac0b4c4ed0dcd059e23d8475044612ca0b2c5d50981054e1da83ad0c5d05164be880282770a44133413984ce09a41128042826f125c09b40e7807613844d440e581ce039209bc89d0a1d00e6208803b00be286c0b68029007104d600780131622266c16e41318d020b14341412d825a198a097c1fd03ee203a096ca5b0cbd04a60418054822b127453740f981f2098a081c7570eb207d43aa405983d2016203fc07f04c503ce0ad889681df10bc4b1841314e9039e0d985bc81cb16f40d881a70eed038e00981ed03e6088c52740e189de117a06fc419007503760818a7881af008c02440d386aa1302065c455137600c44b140c988fe1f62063c49d0a35031611a88aa815f12844ac40ad858a291a053c2d1073d027601680230215026e27485d8811f004400680ba810302d43524079816a1a7a03bc34713d501d643683f480c71374272826680c3267c15a847480bb0f94235807080b71d9418c405988fa2bf201fc98717a100f60f4881880770c0c23d403980a2019c043887d03dd00ce2768b2a803b138c26d82648037037407380f30e9d001e11489ee800b296422484470e1d000e25584b3069211ea000c005049200cc3c8801b0f120004001800711461e3c1d2879304722f52003c005049200cc3c880010f2a080c2b5400580361e2400e8743000a1e3406f8001000601cc00380390f2a025410482070f4a1e5c02e80a7038900e601980590f2100ce000800704221e5c01d801b0f12000c019801d0e8600143c680df00e615d449f4033803a1d0c09d801d00661d0a002c0010006023c3ca82070f2e08243d282050f2200143cd806305e61e82002c001040e1e5c1018793040a1e440018069121620b2000c00300022ebc000801d007a000c04a80050f3a00e43f9400580361e2400e8339000900f6000800301262f5a01cc01b0f12000c00e833306761e7c4ef8005800a1e92000c01d0e8600e43c880010067068c0e081bb0f2a1e3c0b58a4a8003006c3c4801d0e86038c019801b0f1204d43c58001000e265201cc01d0e86006c3c480e3000200e401e85268073) (q (ReplayFast.packedGroup 6 0x14ec143828d04b6147c0728a050cbe184c2cc83528a77099429cc19b166a08dc2684537886e10bc20a8527003a0a3c4be80d48a670b3c4e18bfe824702743198109024613f2298c125030909b621b842f09c6136c20a852704d9048e22280bd0a5e0b2c1698b39027e136c218897d030a0494131828d051e147c08c84d5119e0a84091452f886e10bc0b7852d89b604fa294c015132e148e165842e89b3111421b82cb13350b760b7843082131bbc04ec4f709fa148c1e1809d088a08ec26c8bb8813b13f404e82cb05a62ce408484450862266c27084db0a51042604e84450212226442784d4821313dc27e809d05a60b2c29183c3028a04241ec8445030a049459c810f05ba13743c0832106be0f7449142dd853e0992084c10b05ba042209fc26904ce04945aa409d89ee13f429183c3088a10dc21784e309b602745878997084a03340cb88ef021a099c08588dd027e147c196409d89fa111421784db09c6138404e89970a53033409c409d89fa13dc29183c3088a10dc011802d085e105404e810f019e149c00e828d0542147c26a4527966a27e42684523888a2dd41678337085e148620a82768a3f0d9c1af80708a3b2af428ac36909a91206026863e85e312041788ab88a1f2afc1b18aa305d91066222849d0831141e10b89b68a0308ec22284d5135e0d0c4c04091888a08ec26884d5054a1ec41a1809102b201c41138b2889fb112434444f992f20a9207ac7dd04c603d41cd44d989b213541468bbb088a0d0c03880f3011a096c0f144d984762eec22282a509b2135c11380f889b3111426a8b8b054913061a384b0897f1124228866288f305ec23c44bd82120434010884689770db42fd8093054912e61de88e6896f221c26a44b186fa3012250c88709a11266032806907e5122e0328b1888fb189413a865088e70df4273446f973a1822236c0cf04c511ae1d686e688d3120c34541c7838e0a2a233c15702191196410839a88c711141b187811349087e10f839e88a70eb41da864288830d3c537443f852229bc152843b10bd063e247818e887b0a3411987b0887708e41524425848e2dfa206cb3909cd0f3e34782e580f213a433b86910d120b9424685f686d7057c4d24355860e11d2172c2890c09046e1be815f077a046c20483dd14460c0c55041c580f21a42073c48d09121c0a03cc07901ce07142778ba5156a0dac1aa8115052229bc5198b25094a132426382a50282216c4bf837d055a0f741728261065a0b4459c804315950b961728b1286ab039c0e2807909de2ad45d283ce867f08fc44841c58d1e1a2424681c50d1211241aa41c5838a0f8434241c581ce07143448677081a0dec089824309d20cfc345440d8cee039c233842507ce0f9422f888717550cfe20681e9067d07160e28a6e88730fa41f5888717010eae1e489b6867f15cc26c40e78d1a01e40738ba50c3a01e40738ba5067e1a243438afb02a10cfe03c836b01cd0a0e11c8281846601c201ac29114de00d415240e78d1a1a3c03c84390d12123427585e50a4a17dc2b6845308761f3c1d480e7050e0a0428d84dd07320b0c19f428188a60eaa088c4a9094e056c03840e784860a0c140893d0222044c0f3868b0d0a0df40738be888771a24246843909d6179429284530cee0a4453783ab89220d3c549822d08d2084c152868b02b60eaa21cc68d0d12122434784eb0b7217ac2298b930c3910ce3ed851a883f0d6c13143fd93f611ea1e8c17f0d110f3e325861d076f09bc33b43ab895201c21cec68f06f30ed430e436b877621521aac68f062f1f3c162c3b10d0d08d652481dc82a3054451c422187ca221a0e9c16100e102d60428054815b02d430e40798d061a2405681d309de2ad403c817307c208841bb864b081619dc5368243117108865198893087229ba0e9c07907c205cc344868f160a0f3a064ca6315660152056c07903a602b437586e707c2032447086e881931bac19f82c307d208d2056c68d00f203240e983e102e6122442a8a3b0752111434485e30b360b141bb82210d1602b453742c587d208d4161881c846b0c0c579887c83a703240b9831703a61bac37386d50dca121458a8855075218020e9c3170192074c0b987030db61bec1aa83d1075618020e9c4ef0a020ea451d84450d020f441628aa50b3a17043a940c980f205cc11a836b06f21bb4387848507c21bf458283770b7226842d982c307fa0d4443e870b03d203242488a6f0866074a1b5c2d7062e0dac1bc86df0e1e0e7437e835507862c144144379862e08d43468b0517910c5e1f08078846b01e40b986e70e060f8418b84890e0a1c0c2f185ed152901e60b98079046a0edc21d83790dc61b9c363837b083d0de603c8235076e10ec0b983790d1110ee08a8a33052229bc59284a5098e13241528b2f143d0de6342843b06f2107a21dc4ef156a19645048b2114d910e62648b810789107e205888c876f1a0c03c8235076e2c141d4836307e310240af8224876f05cc1db86f10dee0f3e24685e30bda2aaa1dbc17306f21a2424681f8870b0f1c2044317876e1bea127c00d10c908d6341868d02e61a142448234844319dc1218220846b0de40fc42218d16074e20684850bb902b6248846880f31a040e98317044205cc03c86e308721b9a03cc1d3062e08840b98385046a1bcc206824f1466) (ReplayFast.packedGroup 6 0x432084c7cd0f561d2c3fe40d1847607940f18b7d095902c644c84368157001c172845109d21a2c297840f090607a43db84911771027632482730c2101764a482a480b70ef41b5401b891220ba003c44509fa006c279800700b6104420c896316ea0b5459c84e705da2b6c418405b80360a4400d805d013a016c2798424813b017402d801b013a095202ec12300b713f402d8007003611140558b750306060441884f30a5a2ce402e40ab89fa001c00d844508620964084405d84ee03342738267016210ac14c89b50239016e176801b000e016c29883e7077a017202dc4fd003613cc003805b12fa11140b780ab01a2128c279813f019e0fba055c4730856087a02dc00709fa111428082d5024a10c2003c01b09e613f4222805b000e10444c3896315b60acc12384e7015604ea159c4110565001e00d82910636006c279800700b60274212c4450a3610cc10e8067032e2ca218dc01b00b6001c12ac4f3088a0a4412a84330476096e27c84d484ab019c0358163087d001e00d80070522006c02d809d09e610f4219409d87ce111429883e50a3a01c2003c05b003613cc27e84f7088a0f0c003831b0306027421289970a5a148c148813504b613cc4b48441037e0fba04ec4fd00b6060c00d809d04b2265a04ec05b09fa060c00d84f70786001c2798445013a14b4291842f00b6065c00d84f312d20954219431b89fa13dc1e18a0108260c6c02d801b09fa111421b8b71171e00940878b8503c90c6e27e801b1402136412cc0cd0a7d001e279844501a20c6c0c18259132e03342128b6d13f223bc26a80070219096618d818301a2128c2228adb09e610bc299809d0a6e249c12c8a5d08d90276123809c8a670c6c0c180d10946111456d84f30656091c29b825907d611b6251844513262af45ad425993f223bc12c84d50bf6043218dc0d1094614c4279844508620c6c271807107f70a64445426d975a2514253830884b711144b184f314de10cc113846c80b7016c17640d1888a133c1fd84d080b7006c29d84fd0a6213cc222829101a2096c44d805a81a31114136803105962ce4068426d888a09b40a585328a7713f400d84450862105427184f3052214ea228c4510c95150627181388a7f0a445b64533888a147c26a88cf065914c614b84a51449006e00d852f889a1a321c0c3810a590ace2968bb705660ce2296c18303020052016c8310059149e14682628a03111421b4337885e052419b449f80d60194120414989b6138c2708139013e0354035814904b5113e241867285db13dc22784510ccd024613a864c805b09dc5c3401b89fa006c048801b09fa127c1768445099e12e4016834f088a135411f88f116ea23dc0388b4307c60c22016c445059e00b4297449f89fa006c048801b06c613f41a8844505da127c161843712fa087a24fc4e9063e114432e421f888a2dd421784e109b6087a176c4fd00360244176446d803a10ba231c4d700e102465dc809104520a3c280435382ae041a176c4fd088a0bb423684fd00360bb4222805b09c6136c20a853906a6118c26a84d106d224bc132446389fa0bb4222805b082a14e414e801c85db13f400d84f7088a2afc231828b0a1e0bb41e3821d130e127c181820b109e14b40a285268a5b033c1fb45279752098a236c01308d9048e09182750c9511b6006818516e10cbe13182f193f62cd423b40d181a214ea134c49f144d096e20a819b003904d6147846c824b11141a980cd132d03460928264813b033413488ef0146042a016c445005a0cda00dc4fd013a006c222823b177226c426a8b3b068617ec046843b167a078c2088963137e1f1412a825d08e6289a02dc42f12aa10c2016c09f017600b4084401b89fa027406881230a5a006c02d8445026a138412d809f0735096e27e841509b6138c2708109124e0cba09ac42f08620b544be80bb136e0354036825b144e2d0a02dc445026a016c43685fb0f01096e0368b1711ed006e04e852716222c6c04e85271622111427e80d1024614b400d8135169e13a4218898709c6136c29d825b01ca0f645e382f08a4f111427e809d01a2048c296801b026a10bc4b1843709c6136c20a853b0a4e0f645a784e9088a2f1c14e878705e1006e09a80bd003514b606886ee865f13f42228b75043e0422068c32f01a213f404e852d0a6226dc1f6432f89fa0274068852d019a14c4084832f006210ac067839510e214ca197c44516ea10bc2708415065d14c60668445135a14fc44d814502de14c44aa842e8a63111426d8415172a14c229fc43708622dc455682af09c6136c01285318a76043c0ad82a1167514b62228353085e10c4018853104c60a7c14e84bd09a90d4e271852c81a3111427e809d09ee0f0c06880cd019e03ec0848353072210ac299c94b088a0a9411f8b3710c10bc632e866505e219821a9c4f7088a13f41e180d101ee28f2084c445086e10c416a899681a303440b7813f09b610bc1cb80310a62098c14f829d020e226426a40d1886e10c41c884e309b604e204ec4fd088a034404e81090a660d4a29bc4450a510d4e5bb844515b608ec5dc84d506860d9c02284d7096a10445e2413581ae28a421b412388a2184a068c44509fa0274084853302462d3c068897d11e9034627e84450a6e0b2c1698b3914520b0c29986330862266c09a84db01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x76c1e1810e83b717ec0ad82de83a7104402f898701520ae41d481db03a6262416d837d07c20f7c2b880ff07c610245f9827d06dd129e1da862c88a3304c31042b98822017c05481db059a0b5459c82b913120b6c1be847309e615c407f84a713121044054805f05aa0b3459c847309e61674152828713c21a744bd871085b7262402f841105b615c4228857309f201b4007829d16020ef45f988e685b70a4416d44f98ae211440ee806914920ef41a088e6894f2da411c83df087b0f8c03842b983b6017c4c380a903a713dc23083af082210f42d4882503a613242ae41d3977e0ae40ac81d2887b10f426484cd08ea0f8c1a38b90887b2efc15c8159080a058416fc0af09a50ae64c282a5051a01c41b484b9145202520edc41100be02a415c898903b50ae605484f705be0ebc208805f130e2ab4178887909fa0b8c0308a8b004a09b4146829f11060a3c5d682b900e109b6152826302be056406a41db83b62c442b8826d0ae51086244848f0d3102a60548676872f09c432540a984e202a43254325891e1a02179c49d17590a4e57f868683f3022c025860b008e0ef40fc427f87ce08820fcc0b907410786152814d07ed077e0ac843c8343134c2048325018b058405740a98152068456e845717122ab44d8823b018a104c0f0802505b106860ef82ed015302a422b89b10476031456d81a081531a3434081df075202a438e827f136e270416681f884ff1a2c27485e50b8a286434241df8152167438e87ce811f0ef404781f882bb263c58440a98152262402f841102ba2c4413f81df04db14041798233004a07720efc05f02ba2c440548989082215ca0aec4f7015213d44c4805f082205741be8339060a077c07f81e7175a24e442582a483cf27d45f68b670549077e0ba827e82bb0b342088451069e250c4cf40a989ee02a40ae8b0503b70f842b0415d81520b1402f83e104da20b41494107876a18e2054c98900be02a4161859d09f617ac2cc87cf103a15fa054c1e7130e017c27b82d506fa057418283e101522eb4416828501fe076c0ef8397084103fe151810703ba03fc1cd4285875602ec00781ed110613e2054c15d060a0df416a8411050a02a4088c155022110860078b4c820f0a8c42c81dc8153076c1cb8107169a02a42bc4397872e14ec08641db83b601042104285875602ec28980a283cf017c4c4859d04da079c27d87cf0bd615bc244828502261aaa149c05f059a09b420882db05260a7414f81dd176610241c8855917dd0b6e13682db133e129c2d582a504720f9c48845ab82b205842c042f390f22c4417982d882bb0df420883eb0b560f744c7847282af055c0ae80ae8a6f123c32640d9821e042c09e80d882cf0c0c3a381670a6e0d0c174456180be104458888790b2612a42b081ed087d16ae289899e850b0a14121867a80c32c4403040c980aa2cf406440598c2e016430c45a9898e21044cf459d888a261c05542e396ce0b8a2c9cbad133e07b40378a268b23175c351458f966a0e1c0ba458989e601ac14c84328b0f015c02a8009133916160328af68b0720243bd81a50f05160625484a700e115fe244848f0e290f4e08983d2810f26cc043457d8912123c336457b80d607b22a8c48d0aa115de1e2889288ff1ae423f8a7c87f713cc1fd45758ab610d2224c44909f915ce280806f08a115c60ca81970a01077e41681de8adb138420b8a068ad713cc47a826684db09b415889448acf1ebc3e880008ac70ecc44a4561801a002c25484a703da0c2423d455f83f61f7a2aec2db08e9156e45e8a408ab3144c4a184748aaf0f9c4c9455580a202142a54355815e11da15dc0fb04c507260e481cd09a1005615d835500290a5e279829711bd05de0bb834a8887102c2214553869e059a2a8c4890e51153e24787ce8a9b288c603454b967a0c322a3c4eb0ffd151615d84728a870d3c1fb45158bea213c28a453f967e299229dc14b12ad14ce04a807083bf2d9c0ee41a18342077a26cc53309361c82071c41701c6136229bc06700d212ca299c72509261c8a297c48f0db50bce1838327183904fe09f82f28a47102c211451d944612c2211c4eb084513f65a2847480c32d845a280608023004427e413f889a04fa280c1ed000513f61838c1c89f308cc20744d9860211ea260c489091a123c38c44bf80061ac2251c489091a1cc2241c42d08bd06be1af81ae83631d140d8810886cf0d041b7435f80de01a412041a983521d12114c4d509a20d9c1af8229125e18c4038446d9292134a228ca2702cd06a609081a9021111265de8308881f10ac152436b881e0daa21fc05f16c22512001c00308ed088e11181ec868b0d143c28775035a205a1a2c81f068a202a21ec16113250b064f482c08857019c0358162884b07040dd81b1100d103e482840e8833024c4b7440f89361c421cac21d095d0dae384870c810f241c167881114ea00a40288069010e0c4443f433b84c22ce218ec3b10f9d02de48389a7016e02e44cb431b85122a02185c40f09362c9a176c3ad0d05071e0e38860856712fc19d427986c60cb2123c0790e0d078622b81e0837f091c0df420b8432082a12cc1d1183109560d38278843f123c18e41f98962130418541e989ce22f41ca8b8e82df13dc1d4839b044904fe224873282770dec0fc412582be043a091c10f013e) (ReplayFast.packedGroup 6 0x3c409185530752041e14088e70682041a2aec28105ed049600387b1050e2782091c41d01e2046c0af85530752239c1ef83e305061ec414683651766095c09181248237057c25c83bd0682046c08383e70069041e0af81e107ee04d40678106887310e41fdc2910882216c1f7855d14de11041fd8b8107de1614122895f0a7204d21fdc44107f60fba150c24509e605d415040f1891a03c2120cbbb03b5024e049807106c209022bcc2fd08f115be46482e88ac3126c34542758c4e09d432940918122187a2a9c0070f9d0c06035806d09690b26067835285830b245278301058106560078245032a254223ac55308e9157624f82a48ab311a43e7454f8606301a0c9c303032515061de84b91542301a29dc3bd0811148624883511585147611d836309a6068424880c507522be4285445386c60e6c4738491075220da21ec3c713490e76561866a86b30f241ac41bd860606f21cdc36307c60cfc26982e905f6221a1bfc41d05c903160ac80c4862f24ec5e541238246200a12bc257002a0e6c1bf8695091e03c60038316808303c400a89e301e2001c12b801506fe010433c40f181e200541bf869481e3095c00a837f0a9e0ec437d40ed81e203b4095437f86fe095c162437f86fe001c1cd4041847611140208b3a84af005403c845304ae0e740af8015087a12e41a0851d03c2127c1fb451d877a147450b4453873a0e6c229822185220f9c11087b088a7095c1ce839b002a10f40af84b9077a0d8425e80cf03a6288c1fb443d8736001c00a843d0d2a1a841d6854e887b0e6c003845284af0e741cd825705030a441f384410f6210ec1404257802a0e6c1ce843d0a42057c25c83bd06820dbc0868257019e14741fb4521802a10f4260839b09f3001c24ac2ed0f9d10f61ce839b000e005411d8bbb0f620a4421e868908a70bb41bf41f78bda07da21fc13900e110ee0b0843a883f04ec322439d8736001c00a839d0a5e18941da87ce873b123427b839d0f9d04e614884f314de12a40cb8139083d10f625c83bd06c215341fb4239847208cc21e4041808208e40f2436f811a0dba0f9c00f03e50fc628c82a48797069c096409d813a09d430d437186e20eae152840509a50e6e00a82e486ff12343e74371861a134c1b08b8280230df4008436786fe0dc219bc4c717890bfe167833685430a4454c4297891a2872142ca15180201544da8a9e84d3139c290839a843727044da82770791077e208847b04d22eb20d9c1b311d5073e270854081eb10cc1ca840e81531c742dc40158152026c53782850752005427b80f5039e2c140ef84f90882127c07983ee83bf13dc0548015050a026c148844101ea2c141d482a501e6216a0e7c0a9013629bc148801503be03d4142863301522e0404d40f581520054142809b039e29bc14883a909ee086c27c80f508320fc210dc4f70f620e720e7c3e714de14c40e741df89f20f2a0e7c3a903be260c2044107839e0432079c297180d026e14282c505fe03cc1168285002a02a42ce83ab01ea08ec38e810706d6026a07ac285075202a41b3841906be102410d82a101e90d9e0548285075210fa17fc0f3045a0a1400a859d0d2e0d9c31b8453092a0bfc11d845086cf0a1427b8b05050a03cc1d4853b047608e41b388e68a77005434b828501e60bdc00a8b2d045a167429d868d092b125404d453b850a02a41d480f302be2ab411f8237033604d447384cd097a0d8446289ad019a30741fb40f3850a03cc1bc42af82b22612079c2850152005407982af058914de1d886fe89fb0df40ae847281e70054142869709ee13f458289b101520a141d4801509d203cc31b845305fe125430140f382be10241a0836f011a03cc5f181dc89fb13dc1428b050152005414283a908a2057c20484bd06820f6406681e1178e03041538899024913e610e823b0fb5028e05180c0899704843d6874515ea04221e5c4c9079510fe14e82a3081213341e5c431041600721d5c4b90126132c1a08a6f06de2dac11d84cd03a6082c09a42df886a10dc5e9801c827b04f413142db979e0f7215cc263048a066a0a4c43502922e6a157cbbb02be0ef425c834103a6078414bcbcf13810a1600a859d09d213ec2f586970b71076e1fa8999069e134a0e9c3bd0972301c48441938792301a09cc4db09c60a4414b843281f30f6409c401583a60b1400a40a181f20a9200ac59d002a2624030c4210f9d00560e980a9130e13dc230811507da13dc054898700be10440e9801505aa0b3459c8061131211cc279837d03262da40e88003014204d4142419389e615c40ee80a100ca2eec52440a196120f6408c8263001e0a340ed4061815210444c384f708c2018414e84c908ea096418282630296221a030c4f700be005416680a905aa2ce41be841108e613cc0e98061075602ec0508b0900ea2612030c411130e13dc02f8015059a02a416a8b3908c22efc23984f303a62eec1fa401583a613dc582805f00c210445888989055e00545b48239032610445b48500855f262402f8b11082215842b9401580be21e458882af004a10fc1118014855f0ebc27b806103a60f0c0ee88390f7d09f64a5810c80c313dc0e98b0500c1076e19584f30a01018602f82af03a621e45888411130e02a42ce84f708c20bc403082e3004a2efc0ed83cb068a14dc3e741db826a)) (q (ReplayFast.packedGroup 6 0x109c0d5811903662c241ba81e70e7207f44d085b90ce213642c8872483cf0b0c0fe81e70f760e2c302859683fb13b434141e7934213644fb41b39466224c22e8427058613c450983a9088a156c0e08230815305fc05481b302bb13940ae41b3912605fc278826704ca03ec5f181af86be0fd2054c1d11466224c22e817f09e2284c1d48445047a0a9411682df06be06bc16182450e3a07f40f380a90bee175c2d381b30406131456686d70dfd09160e08a1f121e099211ec4f11426224c0e88a3308ba0ea422280fb039e099c21a81c1058608c638e81fd03ce02a42fb85d70b4e06cc583820389b21c5c069871e83fb13b434941e78bfa167c40e84d90c050746519845d09e2284c02f841103a20a3428081ab048a2c440b3857483a328cc449845d082213c40e880fb02760cba0a4c1bf029204ba0edc489089d070616582d31671052644983c50292224c51984270381074651984f1054a0d7c425825901321f740f341c189e20b541c882cd081905460a88892837f0c540dec0050d1106ee4de88928107020c50f41b787261f1c312417f893e2eea07cc0af099d01de0bf848d0a4500ee01d89a909c6136c07c400580ee0014347412384c206f208ac4f110660f9c2988291022a03fc0cc40d592a2228444f826700d60352002c005036e12340918a32836f05fc32541ab89e2003c0cd823c833313c40cc41a7829603fa0ccc2b904cd064e0258bd9168104be22e8a32825b0b5c0968813025e1ef20bac0bd01c600040fd81fd0fcd04a63f081c10ea9020e49581290106003418882e882c706dc0dd875882a726140ed415188560a7c09e401382ea004a09ec4f10276066c09e80a48277003c122851e827304e421281ab0ed904e60db81a703761de2089c46703cd042616b856707960422071cc170e91030e00782450ad5026614e847704b20072009c19b16aa103a002c00500ee004a03ac1130d5900160a9800511260eec5198445013210fc03b84eb083a01d41638081052e2b5424b85e30b8e27dc2df80c280eb224c1dd83a9083a038c358820300e9038e44983a9083a04e407180f10405038e2788195146610fc2b280e28273224c1dd868281c710fc15788930776038c1ae81bd07ed030e4e48255088501d634588e10d49004e560868e800b001404c857702a5001620e800509e2004c03a8291051e030c03a829107d903fe1ad841b01a9030e1be82ad01fd01d6009800509e22b0404c81390132001451983ed074e098c03a85ca8027107403c8012804f11041488a6f10b615bc1f74013800a2b04009823107d9004e002809900260a3c20e84f107da13f407f80c3023200242b6401394662b04013819703a20a9443684330025009e56080a504c60e9c20b4005800a026403b841d004e08ec09d815109e60a442208531054a05044bc816312fe0cb45818a1f05a206fc1eb8359083611ca0a8c23b02a20a34147831882a301d4152413f84762d944d7413b883a0f2409d4027800a026403b802709e60a4409c4027883a11fc27585b90c12009a07aca6f0522110407a4027833214243614005813201dc21d8005004e08ec0a08984804f00141478193083a0fb427980e30946052c031826716720b440538465004e0ea4196835109d6180435740058326001411d8115027e0a3424c857e827f0454152886d07e500160028287052213ac20e84a30b721824286872d0c8e1cf41d98150800b064c2a68005083a128c09f4005883a128c1618004882f01b40358013896611e41848013082e14022bfc071015e2a2c23c443b80ee10ec09dc41d01e204ea2a6c44107dd04fe09f85710fba098c2fc839e827f13ac2dc8609083a13845b685f9073e0b0c2a3813f151e1afa21dc099083a0f22219c3a70866098a1e4c3c90a9910ce5b68570814b0294580423588760f7c0388283032e0a94136800f001201440c48405046a0cb209cc4330b1204e22b7c5cb14b90d7603482fd06ba0ba22b2c233053a074400e8500837b10040de454f8776224a29ec2a5130a0a341b283a5953e15ba0a1c37d1352059c2a784030286136c5b681e707490c5e0c48317001e02ec4da451f93a2099a233c4f109c2139460443a78286052c07f4099813220cc0a9421785020fda04cc077042e0e9c560823b17021a9c58280db0346092413d85650a7a123427585f70bc620d42d0859b01310e9e233868c81331bf4389850d138e0ddc04c83a688df11bc2844467883a01e424284eb08ce1a42245c49713210ce6181833888cf125c301439d819e119a002c0050a8d0c6628f82e7167a0e72173c51f00e22a3417442318606122c42882e8842f0c640a9c0770d1d04ee275813b0ded048e222852280771d1c01d89a90916051c53940ff86fa2c22078c4c115820b9a03bc48d00ee154c091815280ef048c2a983a900ee03c41da80fe81e303c420e818704ae048c1f089c1180e153c2d782c305de08c434540778aa60ed409180f10aa60ea420e807701ff13ac2ab407786fa27044db8c0708ca085c007818904ae0c84204816100ee065c07f45578276188a27cc4eb11a110fe537829108820f9c21d8557087d082614182090549048e24680f1024615fc2c284f88997066c265458582be12e41de8341097a033c01a83f68aff03c420e8123030e095c27c8541877a153c2a04123891a) (q (ReplayFast.packedGroup 6 0x62c00c8081058e125c54086090b9a016407480eb0ed5006608180fd01fe00640fa80c881ff2ed43f140fd85ea19d43f540c98fda209c51540b5912613c4203829f016a04ec0c2803104d60cb205ac893080e0564519883309e20a7c05a80a5027a04ec19689fb166a01bc16981c1084e2eb41958a1e816b07c44958435001227440e740998552044a025c0030136001402586b5022a04ba025c09b029e001409186b50006153c519883309e2061c0028a1d017a058c04c80c90002120405a80650096052c3e340b5816a28c407f87c6816b064c07f81688133000c4198163016a026415740b5800620cc2a78005017a058c5198109046e221c2648a3104b202d4090811d01f90426001854f1066001450e80bd02c613c40c382a5051a15fc186812d023208040e781690092007c00581fb05e2220c08487de82d31f1c0898614825b061c0078009166a220c0248057027205d409641238136053c00286b5000628cc1b1812302c6059c54f82f905d2093c2aa416787360f7c2648b530549058e20188928247153c419889302460d740a98099055e0fda0a9c363018a07620a7c00508ba28cc35a413f8d5a1a6c34586bb07a504461b08462820f02ec2fc800f02d503d6140841106ba059c2b88135042d039e0af83bd0972033c08383df06fa018c11c836f09b609f43d8409b837a0c543474027859e2c2c21f841100be14040b5818300d617e45ab401b89121afa001c00502e213a400386890d0e0ec400d84fb0bd6000c0b4813e8007000c0b88687000e0ec43488ae90922006c0028689063a009c2da835109a6133c11b80e7175a01f443b809a81cf1a1c2b08ae880fb08dc12c8579026a221a01dc9e51759009e00383b109f617a42d088350b5e11a4574850d0b6a1044248828706a22eb4103882510ee0fb401d8014803705c4001807d0522001c1d884fb0bd2168410384f3000a1a2418e8373003610840a78153054a127c2a6401189121b02001c6870022000c08880e6800700440b8800301ce001c148844101ea009c58281628023039c03e8003002101f603e8170826713ec2f8852502ed01f6003807d0a6e2c34388407d800e0ec418e89e1106e0dcc2da8489091e0854099807d066a1632073c171000e001412380e7076216d4290883681cf05c400380e7063905c6001868e82d715c4293850080230444008416989e6127406382f3133e0a645f6834707ae0fba0b1c3eb041104fe23485b881f7115c56d8b770a5103be1818c1c8023115c56d823b17722b1c1a18011029212d459e8b53032e135c0508b28802326c40c1823b158e17bc008845716ea2ee456d812901de04fc2088448802303ec00840378822226c5a88037061204d4037806902bb21dc1aa415388220ce20a4c411066d04a641d8471036a2d2a008c45704762ee409f8ac716760d0c00884bb011a09740f1411188ae14c411d829104b503be16780ee81eb03d401340b788220b3c05b8b0b030620c419882c104ed03d62798a6f052211041f58011050603ec07981ff022203d2013c29108821534013885b02962dbc4c240fb859e2c2c130821a81e310440b340cf86ce0b841c08bfe815310443a34073891227fc351406386fa270423282cd167209a201bc16b05e100461be841108e600441e68b38802f12240404013853a127c05240038026000c560898d030d000e00984f109ee092409480db142602a444d897d02fe018c0018a6f0522046440182a510be27e442788cf00e62b2c59c8017036209ec2b4852b006e1d12001c013025228cc0548187085213c450980cf051a21dc001801b03fa0a1c1b589f70d21033e03180a902fe06bc15240638152224c27880fb00c629bc148813b166a098a031c893015225f44b880fb02fe0a7c0318b09137902a644984f114260ea451984f7000a0c540e681d702d202a4152898b050e0a4414680cf097e091c0b488d4819f05c41288a77048e033c2a880f1150a17fa054c89309e20ea4002814f01f62e84131820f050e0a441468bed097e02a2094c1491466004c0948187085a10a444983c509e205444508c0908ce21cc1cf4151854a127c4fc80a482930544094ca3300260c540e6857709e20654233818917962b5a090c30508f103f60d8866281ef2c4428040a98bee20d44ee80a8819f05a446a86b681531cac5408728802728cc0548ac1002629bc148843909920544152401389e202a44c68ac11126001400980fd05460a7411f82370332033c07b83d903760574132819b0016014433183d10241010e021819a81fb02a4120801280870e1c0214013815203f4009411382c604a2009c4f1131a2b04449800502a20f14089828f053a03fc0c98651027206dc009411389e2263456082a5046e069c0cc40fd81522b040a88153013328cc27884c904b2044c04c40a9912602a45378291088205240d580fd095e0e54113811185760a9207eca33112606ac22e83fb02fe036c1488a6f049212a4088858108220664152807301ee0f6407e808503660a8426541b38fba0f5c1fe41ab852229bc27880f50952066447a800f03362cc20a4c0a9062a01e2054c893146613c40df8149142611740e880a9050e0a740d58435082a073c5aa80fd02720aac0ed88d50cad06ae0df814901520a340e882871466224c22e817f09e2284c1d484450586) (ReplayFast.packedGroup 6 0xeac25d4039805a104424e803708ae0bcc1a38435002a289c1f58887018e13bc279882d00b100de22b8037086a226429a84d2806f24cc42784d2805b2c4c15882bf086a10bc22b889b1625009e000837e803304a42c9401792ce20fc26740118022005c00c81a50b060e8c3b040198ee60e8c3af4017901206e40d687f4802300441d187f7069a1d8a009c06712b900462c18814800f08345e6888e800b0ef4108802c80070ef40674001800a00040098003037a004400b802700320bb40028013002a000c0008027028a001c3e78039109e0b2444383df006e1a5a01cc0070f62012c1438bc10619009e25c8369009608dc03e4017800606f4009801100020884002800700b60d8c02b82ed119a00642298125002e0e9200ec50f0aaa0034169880102ce219200cc003000200441108690802f25941644011800200140bf81bd0006057c00984f7002213cc1f08a6f052200d400e87b08023000c00081bd000a004c02a82ed037a001400984f708c2005c0088013000a000c000812506be212c244882f0076261a00bc553002500160018001000a005c11d8ac706d2012a00bc00300020a04009800501ce057c2748017002a00641d482f70d1a1224013836b0c05009e0c0841102d614042b880cd051a08cc0508803021d00660038060802f000c0008013000a039c0af800701ea005c1d4855d0d1a2cb4204848906a221ea00bc0030002001407a82810026001c27d85e9106a154c39c8a8f105d001600180010502004c0038005023611ac00b823b0f620a1c025830d0922142c35b40178026001400180010d66001408d8007091211ac3e740018006000421f8a6f0522022a000c0190026000400b825712fa001c01380388033004c00b801880731f3c24780908033001c2748019094e123c02685050a9203b42ab4019864a1f3a00bc0050026000423e80170b5e001c001804107360f8c24883df110e006422888368033006401c4041800a004c000847d002e000c27b8363008210f40ac83a48083006454f804f0a79009e1d4850708a1005e0008013002e09d424480070f9e122427485050a92129c02680ed0c39005e0028013000211f413a8489000e13dc02484510f9d00060018013002e08ec157807b0082000422b8ac70a2a0da4088400180822aec00380050a5e0004002852f000e009a03dc003002e08ec1578013000e13dc0028363158e1adc28e831900de0a3411a80830549010e05e87f11056208c53f82c6802f004c00b807b0006004c00b8043010e0104003809301e61c74570409383060604193841107be11d42b8850102d608e41ff8067013e2ca42168b56810f010455d8007000a1304000c0870d4202f450e80010f9e0ee4240408795b20c5a021c013002e010c03dc00709ee089403040438006004c00b8041008606040c18abb02fa001c27483f9049220c4043871d0f9e0ea40b784a70732141405980bf031e01342168549012e027c3d3807b0255021e20884170ae6041c1cf4043800e1304013c7cf09d200141da841e802f000c00984f7002e06f401383e307be0a0c07884ab00860a9414683650709010e1418161053e01c40cb826d03e608aa013c0030026005c0de8007019e0b3c0a189b509620bbc34683a909f617ac2e686bd09f617a441a89cb0d15005e01380130712001c1d684fb0f9e17ac00b85990719009e0de80030086009c3524043800606f4009800709ee009c1128b0c804f0b3c01381cb14ea021c4b288dd0a79007610e84b90086118400e82dd04c9022e27980c3166a302a040c08b0c1501f625c83bd03f20e74049404b855e1ec4146804a80b304e4334405786c60ca41a3805700b2221c09a83e30416287c031c4c900f9016615787b1051a0b9a02bc23f1646152a02ac17f02be12e41de834107ee15040318419097a097c3d8404f86c60b3c19688cf114e241a01cc2af054a0a3401c828500960da404a8a9f11ae28a44da404b80e20d842364039854a0a3415782cf05ce14f401c854a8093118417f401982c20d8c167832d02a6229c04340138d1e000c04d80130a9e20cc27883e707c229bc148858f0149004e00188330a9e02f4025898d0136004c0278055003205444be80d715760a3c450811903610066419854f131a0164419854f146611144c682af054a012409c801916aa002c02b4049906613c45148049086a002410081ce80ab013c00188330a9e02f4025898d013601540a8897d01ae0a3c10087c70c21015600980031066153c025898d0136015402cc49f053a0b7c0528b1114950156009809b009626342be804f000620cc2a780bd1466111415782a5050e0a3402a835117b2298c02c818b02ea157c0408165058d016620880f700bd0156143857d017a250404c805500b2007c51481fb00be2a1c07e405580aa01c40fd8347133e05ec07e4099855623541634059812a2a7c50a8587054d013e0b18002803302f409c811313f6020400b82c701c608bc24b87410bb1004e00188330a9e02f4519844500962634278809b016a004c15782a505520a1c1468365074a0f7c0388095009e0cec02c80190132020400b82c7045e04da02cc97d01a9004e24f8a33106613c414e8013043229341ad81988033000c04d804b016a0c4c419854f017a26341fc82af054a0aa4143828d06ca251c1d2894101e2)))) (q (q (ReplayFast.packedGroup 6 0x1458e801d07ca0f9c13f802307e20c32011c993170601c4537819c803b001400e802300330c042a140118922004422a87b3156d004600284910022009413f8018804b08dc0068015109e002c00e84cf122e10040a5810d00b500760068015099a25f4427800b0002027429d814516990046248800d000a134c1868361003a005458e80110047134c1b0800b03c10076002800b09220c34268845509a60d8400e401187ce00445c1819d130500761528b8300331a2c24d86c280230f9c2988982801b0d8c00683e707ca2e44005800d002213241f8401186c600341f083e7000a071a006c005001600740058363000a0be4194834707c6221c269854b00b9002e008845702be0034005401182be016a006c455001a101c281400d88aa1e02005c07d00dd0016002836300160034151800b801608ec0058411000a00444678085086a0b4c0284011801600141b184090822209413c82cf00c200441e3819f00c6082a008c00500b210441b18825002201c40a5814d07ce09e4167800b010210240308263078e13d40518352802308fc005c00506c6134c005801106520c0c20889a7051611544718409177e2a7c1fb894904260f1a008c0050822002c4d3828b08aa0d8c21a8323081211ec2698223001e0f1c563801f018200045a6400b800a0a2c1b188e3085a21f413c8029153e0142002c41100322efc002800b0052008c0088025005620941f185328057009400c8411000a002c018842f098e2eb44c582a4804b10140124011800a002c00c81830021009600c800d818a134a005c0050196002c00c84111712005421a82f1004a0b5402584d3001a055c11283c700a9003600c8411000a032c5c4801500160bc421a8025009600ac017800d012a015c024404b800a104421a802b005e0094065801500162e2417884310012131c5d6804b009215ec08c404b882210d40028025019600640058b8905e2057c09c807a809306a43344005800a00640248457008e022442388e300ca104441282a500020a6a008c411177e0242002c019000a10042698403075e025402e4005800a006420281a0800b012400c8409098e00140a6804a800b006402484570812131c5d689fb133e0da422a8411177e0bac016806b060e0f8c03881eb012610b416c8015000a26dc33485f900220d12049c41111e610d2035c4c7175a10442d483f7086a01ac43b404b88222efc5d6830d13b501264c389bf003213541b484110b462ec402540198032024c14e804a8033024c2648259053a00641a380488127267c20884c9130e279423d409196a2226c184404180822eb2045c2cf08bd021e0b681ef15e223a203ec0db00f9011627f84db00b6000411d80d109aa2efc046804506d9020e343805b80b6187203ec001013a1d6c03dc001013a195202dc00100b619da039c0010cf9016e02d82730d1d016e3da8073017a0004001805b076e196411d80d1051624c419986c480e71ed405e800104de000c02d864b04760344145893106661a02037c001013a18a2022cab50f72116c06884dd078a01142f080a680cf2264033406d895a089c0e44057828e015c057899e80d30d3c28c8b5280cf1354427843080c3115455b838f14760d3c564405f80020dfc554405b815a1a0a02cc2fd1242267a02bc3db128501561a2866880a72fe432a404f929205341b483f4807f00041e74003807e1a3c346844d000219dc139861d04e2192c17284e900061a0412b8487030606044bd85b90bca175c2c5804f000a0bb2027c6810d0e0a4c10f80d306960bbc248899f0d15000e01f868f0d1a1134000867704e61874138864b05ca000c05b82cf019e1a2c1d4813280071a3401f868f00020b9433b82710c9609cc30e800309d22c140fb8a94800711340018489092900fe0008057088a1a3401f864b076e18740298687171a013a029c0010d1a015c01f864b076e187433b845d088a014c5d281fd0d0621541d480730922124c447868b050e0adc102868501521a02029c68d009f1a4424b8a8f0c1a1494027403f888a1164344803f00a6121424b800100aa19da02bc0571476000434686770d22016441a831a80b318742d885970ac627f434387b50d05015e27f84db0a060ea451d80010d1a2bb40fe86770d221a0c24b8377151e11bc2d286090586092c2ef842f08161a2202ac5e313ee1724126844280a71a4457281c4809f1224351404d95ca01e201ec03d05121cba01fc4eb0d1100ee22a84570d1e192c1388039800219da00cc001003201a45578308803300e400c842908ae226c187830900de01b40ae401996ba017c016803908aa289c034805308ae182c0ef8411002a00ec00c800b001e05e4556803f0176195409c82a3035100fe01f84f503d100fe513806d15d60e445ac810a807700ec5ae805f144e077c037806d0f8500ee22b889b12fa047c184403980722a5c01d830f061201a403680f8807700e426a83db057a00fc01c802d099e16b42178bcf13f201340a5823b0782139c131803a809b0d1c443404b8072135426783490b5a10bc513804987c6221a01dc38f09e900e601c803a80832794268403b954e218c5734039882200e401d85a3130500ee19e84ba80730cf44b18a2707c62c5a016c02d093a0d1c01c8963099e134451383eb17e500e601682f300720d1c4f288e3093a) (q (ReplayFast.packedGroup 5 0x2e0148a3b111e002c26484a5054a01140ad861c801700a430e8b2500162e341f7849f0425002e024800b0062056c0aa804f14a62154025846108be136c4c98036809f000c018804902aa056c005804f07c200044c9888f0a360f0c22f84dd09b60fa402a8887086a134c59b8321180a2a741ee400b8062013c0248a3b02b60f841e18055160a014426d800a80ab00044a9897d028a0362028c4310566017c029881a801700c4024815b0015013e018804902b6013c005c51b0016000a027c51300622e94024804f02aa0fa42508002809f05540ad837d07c2012c070846113260a8c2698b3701162ffc080839e8097146c005846080930a941f483eb110e000a018c0290c39002619f874700a2138400480ee8057023404488e3006100a601c82730d1e000c0148ab509de1a44024803901b609cc3478003005200ac3458acf0c1e16dc2b140298052192a024c0290c9600e4139868f01b6020c22d8002808b050442e40439326223a020c5030006116c32585030006115401ac44500ee1a22018c8a5054900be223868c802b0bb4162837902be0ea4018802f02960534109810d03aa01fc00a82e4805f0bb4162837909720d040af83a9005e00d41528b830522023429f403586f20b14176803109720d04141403185da0b141bc83a9006200d45dd81f9073900d625c815f006a00ba018c37905da0b1425c815f075214fc44c83a10172211a017c4b91212074c55080f28057116c022401585c20052014c001076d009622b89aa804701044c34011889629b42ca830a801b269c00a400b87d6264a002c005004600441f0801107be0f8c005800d157a2b1c268804f0549005e48d85f5086d00360058001001a10041b480170a7e016a00bc9530161003600883df005500160068457004a0014008800b07c20f8c1ef82ed0156000433f89e1110e2be2006c029004a0014055800d002a13dc008842f08262f1c1f0802f0a5a045c4d5823b135e005c200898300d2089c3d88225008500be0028011001a0054014842f178e25f45f24029801a00542168025000a004443c89ad17ca0b6a012c00d00220df400280250732023c1cf4025801a005400883df07c610b4006800501e6100425b402388aa1a3a00ec539146601b200ccb630861004600884570032134456383691292002c15240198476004600c8455003a0044002800d027d006600c8023001600a4267814b080212f402d40198046001400c402384fe0dc413f800b000a01a4152401d801a0054002801d004600a4180802509a100ae00288f680532a7c48488608047001404383e507ce09fc26a83690045007600680150016) (ReplayFast.packedGroup 4 0x1512005cb9f093a0bcc2088005001610d40b688771106094c054802c8017001424e8c0d173e0e0c01182f309060044471823f05c62ab417e8b83001500461908013162207b2004c2890d21001e00180010012068c0058295007209bc30e8019030e004400d800707d20a740218139011a00ac03484d2802300640d1845f003d002600f803904de187400c81a308be00d40b98689001212342f285c106ad002600c801f007209bc30e801b0346117c01a8689058604c4004868b00221a42004ca1b10fa131c004401f83460004535803904de187400c82710d1e068c0c381c301ca08fc0238021003e010408281910052112c34440298f821f940938804803300e4137861d0072006422a80328033006c0d18029006a28ec00c4037863e2ac40c7401988aa13fc26e84db151210bc00c889b12fa061447982d901be307417d886311ed00d61df80408037006c0208028803700dc01a801a806f00a400d8455000500ce138868e80370ea400d80450346017c03980530d0a0dec01b401b800219dc34281a3008a0dec00d803300160fb2019c68504e20a1c03a82b48037011413883bd000a1a9c138868500ea006c0194045947626f2021cb830085008e24e8022806f1ad42468a6d089613e42dd824b1421002e325800b0053000434782710ced))) (q (ReplayFast.packedGroup 3 0x60088689001a1a3c0018001000e002c3258bb90cee1a44345849100790036006803e8023009c347400d8002003401d8002801b1a3c001800d0cee0e5c2088431030226bc0a48024801b1044274800d02fa00ec2178b79058600dc340400b8022002c03c4011815600542ac400b8016000a002c00f0476115400284d5002226e4009808d01ba005c59d84ff020a137426f80fb04520a92009c01108aa2b6c0f1801d03c9004622a84d114662f3427f84db085e019c3c3864a801f001c325400b800a1044179849d00162ee4007843511e621dc56c8252801f002c5cf82f305aa0b3c0168883001e05e414e8b5f0a2e) (q (ReplayFast.packedGroup 2 0x102c24680070c962b542fe85c70bae18242cf800d0d020024211854702fa0b0c007845b0d1a125c24584c308860d44116818d15be0772007c001146619dc1bb8243141d00260028691000211140178a33135e19dc24880090a21003600083d50081002e000803500610016007804d0001000e00080050005) (ReplayFast.packedGroup 0 0x140008691001607f434180030d12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20205 : (runProg 6 (evenMask 217) (s20205,get4 s20205 0) p20205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h64 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u14 := (R (R (R (R (R Z4940 u26 26) u36 36) u78 78) u90 90) u100 100)
  have u22 := (R (R (R (R (R Z5196 u26 26) u36 36) u86 86) u90 90) u100 100)
  have u29 := (R (R (R (R (R Z5328 u26 26) u36 36) u90 90) u93 93) u100 100)
  have u51 := (R (R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100) u115 115)
  have u59 := (R u57 (R u51 (R u43 Z3032 43) 51) 57)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s20205 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7299,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u111 Z2485 111),Z3878⟩,⟨(R u71 Z361 71),(R (R (R u29 Z1469 29) u30 30) u61 61),(R u62 Z2780 62),(R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z585,Z1903,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5694 u36 36) u100 100)⟩,⟨Z894,(R u121 Z2119 121),Z3633,Z6818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7586,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1169 71),Z2581,(R (R Z4789 u26 26) u90 90)⟩,⟨(R u65 Z418 65),(R u96 Z1640 96),Z2855,(R (R Z5376 u26 26) u90 90)⟩,⟨(R u14 Z653 14),Z1951,Z3322,Z5783⟩,⟨(R (R Z969 u67 67) u115 115),(R (R Z2188 u110 110) u122 122),Z3716,Z6897⟩⟩,⟨⟨Z184,(R Z1231 u86 86),(R u51 Z2632 51),Z4865⟩,⟨(R (R Z491 u78 78) u90 90),Z1706,(R Z2899 u64 64),(R (R Z5416 u26 26) u90 90)⟩,⟨(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z2012 71) 111),Z3425,Z6357⟩,⟨(R u28 Z987 28),Z2287,Z3780,Z6969⟩⟩,⟨⟨(R u7 Z316 7),Z1387,(R (R Z2717 u100 100) u115 115),(R (R Z5130 u36 36) u100 100)⟩,⟨(R u28 Z552 28),Z1765,(R u121 Z2961 121),(R (R Z5662 u36 36) u100 100)⟩,⟨(R u96 Z804 96),Z2064,Z3550,Z6751⟩,⟨Z1019,(R u111 Z2430 111),Z3837,Z7084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7494,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1139 7),(R (R Z2506 u110 110) u128 128),Z3882⟩,⟨(R u71 Z365 71),(R u29 Z1566 29),(R u62 (R u22 Z2787 22) 62),(R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R Z595 u92 92),(R Z1919 u69 69),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R Z5702 u36 36) u100 100)⟩,⟨(R (R Z915 u86 86) u90 90),Z2136,Z3670,Z6884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7808,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),Z2590,(R (R Z4797 u26 26) u90 90)⟩,⟨(R u65 Z427 65),(R u1 Z1663 1),Z2866,(R (R Z5381 u26 26) u90 90)⟩,⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z1974 u110 110) u118 118),Z3353,Z5840⟩,⟨Z973,Z2242,Z3737,Z6918⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z1341,(R u51 Z2668 51),(R (R Z5073 u26 26) u90 90)⟩,⟨(R u43 Z503 43),Z1743,Z2911,(R (R Z5446 u36 36) u100 100)⟩,⟨(R u71 Z748 71),(R u71 Z2019 71),Z3458,Z6717⟩,⟨Z997,(R (R Z2293 u100 100) u107 107),Z3787,Z7049⟩⟩,⟨⟨(R u71 Z322 71),(R Z1391 u92 92),(R Z2741 u61 61),(R (R Z5136 u36 36) u100 100)⟩,⟨(R u28 Z558 28),(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),(R u62 (R u57 Z2966 57) 62),(R (R Z5668 u36 36) u100 100)⟩,⟨(R u1 Z823 1),Z2076,Z3585,Z6789⟩,⟨(R u29 (R u22 Z1032 22) 29),(R u111 Z2441 111),Z3858,Z7113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7508,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),(R u121 Z2538 121),(R (R Z4752 u26 26) u90 90)⟩,⟨(R u71 Z369 71),(R u96 Z1586 96),Z2825,(R (R (R (R Z5362 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z599,(R Z1923 u69 69),(R (R (R Z3237 u47 47) u59 59) u61 61),(R (R Z5706 u36 36) u100 100)⟩,⟨(R u51 Z926 51),Z2164,Z3691,Z6888⟩⟩,⟨⟨(R u65 Z71 65),(R Z1207 u32 32),(R (R Z2608 u118 118) u122 122),(R (R Z4841 u36 36) u100 100)⟩,⟨Z436,(R u65 Z1692 65),Z2875,(R (R Z5404 u26 26) u90 90)⟩,⟨(R u7 Z710 7),(R u7 Z1981 7),Z3382,Z5860⟩,⟨(R u28 Z978 28),(R u43 Z2248 43),Z3758,Z6928⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u28 Z1349 28),(R u51 Z2675 51),(R (R Z5082 u26 26) u90 90)⟩,⟨Z531,Z1756,(R (R Z2926 u118 118) u128 128),(R (R Z5452 u36 36) u100 100)⟩,⟨(R u14 Z771 14),Z2030,Z3498,Z6732⟩,⟨Z1003,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3806,Z7060⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u28 Z1403 28),Z2758,Z5156⟩,⟨(R u28 Z565 28),Z1879,(R u121 Z3048 121),(R (R Z5681 u36 36) u100 100)⟩,⟨(R u65 Z847 65),(R Z2081 u100 100),Z3595,Z6795⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u111 (R Z2450 u107 107) 111),Z3862,Z7168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7520,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1161 71),(R u121 Z2551 121),Z4765⟩,⟨(R u1 Z389 1),Z1598,Z2833,(R (R Z5370 u26 26) u90 90)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z1931,(R u111 Z3257 111),Z5740⟩,⟨(R Z964 u67 67),(R (R Z2183 u110 110) u122 122),Z3708,Z6893⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R u96 Z1225 96),(R u51 Z2616 51),(R (R Z4846 u36 36) u100 100)⟩,⟨Z481,(R u65 Z1700 65),Z2884,(R (R Z5412 u26 26) u90 90)⟩,⟨(R u7 Z722 7),(R u7 Z1993 7),Z3388,Z5870⟩,⟨Z982,Z2258,Z3763,Z6938⟩⟩,⟨⟨(R u7 Z305 7),Z1381,Z2707,(R (R Z5090 u36 36) u100 100)⟩,⟨(R (R Z545 u67 67) u107 107),(R Z1760 u100 100),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z5656 u36 36) u100 100)⟩,⟨(R u96 Z794 96),(R Z2053 u36 36),Z3505,Z6737⟩,⟨Z1012,(R u111 Z2334 111),Z3829,Z7073⟩⟩,⟨⟨(R u7 Z341 7),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R Z2769 u118 118) u125 125),(R (R Z5321 u26 26) u90 90)⟩,⟨Z577,Z1898,(R u28 Z3091 28),(R (R Z5686 u36 36) u100 100)⟩,⟨(R u65 Z854 65),(R u57 Z2089 57),Z3610,Z6807⟩,⟨(R u22 Z1080 22),Z2454,Z3874,Z7216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7303,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1132 7),(R u111 Z2487 111),Z3879⟩,⟨(R u71 Z362 71),(R (R (R u29 Z1470 29) u30 30) u61 61),(R u62 (R u22 Z2781 22) 62),(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z587,Z1905,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5695 u36 36) u100 100)⟩,⟨Z906,(R u121 Z2126 121),Z3661,Z6832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7628,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),Z2582,(R (R Z4791 u26 26) u90 90)⟩,⟨(R u65 Z421 65),(R u96 (R u94 Z1646 94) 96),Z2859,(R (R Z5378 u26 26) u90 90)⟩,⟨(R u14 Z654 14),Z1957,Z3326,Z5785⟩,⟨Z970,(R u43 Z2198 43),Z3719,Z6899⟩⟩,⟨⟨(R Z188 u67 67),(R u57 (R u29 Z1248 29) 57),(R (R u51 Z2635 51) u59 59),Z4867⟩,⟨(R (R Z492 u78 78) u90 90),Z1712,(R Z2900 u64 64),(R (R Z5417 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R u71 Z2013 71),Z3427,Z6713⟩,⟨(R u28 Z988 28),(R (R Z2289 u100 100) u107 107),Z3782,Z6978⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1388 u92 92),Z2719,(R (R Z5132 u36 36) u100 100)⟩,⟨(R u28 Z554 28),(R u51 (R u43 Z1779 43) 51),(R u121 Z2962 121),(R (R Z5664 u36 36) u100 100)⟩,⟨(R Z806 u78 78),Z2070,Z3551,Z6753⟩,⟨(R Z1021 u92 92),(R u111 Z2431 111),Z3840,Z7094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7497,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1141 7),(R u57 (R u51 Z2509 51) 57),Z3883⟩,⟨(R u71 Z366 71),(R Z1578 u32 32),(R u62 Z2789 62),(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R Z596 u92 92),(R Z1920 u69 69),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5703 u36 36) u100 100)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z2157 u46 46),Z3675,Z6885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7828,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1177,Z2596,(R (R Z4798 u26 26) u90 90)⟩,⟨(R u65 Z428 65),(R u1 Z1666 1),(R Z2872 u115 115),(R (R Z5394 u26 26) u90 90)⟩,⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z1975 u110 110) u118 118),Z3355,Z5842⟩,⟨(R u28 Z975 28),(R u43 Z2243 43),Z3738,Z6919⟩⟩,⟨⟨(R (R Z192 u67 67) u100 100),(R u28 Z1344 28),(R u51 Z2670 51),(R (R (R (R Z5076 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R Z514 u3 3),Z1744,Z2914,(R (R Z5447 u36 36) u100 100)⟩,⟨(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z2021 71) 111),Z3469,Z6719⟩,⟨Z999,(R Z2294 u100 100),Z3801,Z7054⟩⟩,⟨⟨(R u71 Z330 71),(R Z1392 u92 92),(R Z2743 u61 61),(R (R Z5137 u36 36) u100 100)⟩,⟨(R u28 Z560 28),(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115),(R u62 (R u57 Z2970 57) 62),(R (R Z5669 u36 36) u100 100)⟩,⟨(R u65 Z840 65),(R Z2077 u100 100),Z3586,Z6792⟩,⟨Z1062,(R u111 Z2443 111),Z3859,Z7117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7514,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),(R u121 Z2541 121),(R (R Z4756 u36 36) u100 100)⟩,⟨(R u71 Z370 71),(R u96 Z1588 96),(R u51 Z2826 51),(R (R Z5363 u26 26) u90 90)⟩,⟨(R u29 (R u14 Z609 14) 29),Z1924,(R u111 Z3254 111),(R (R Z5707 u36 36) u100 100)⟩,⟨(R Z938 u3 3),Z2166,Z3694,Z6889⟩⟩,⟨⟨Z141,(R u96 Z1213 96),(R Z2610 u122 122),(R (R Z4842 u36 36) u100 100)⟩,⟨Z440,(R u65 Z1694 65),(R Z2876 u115 115),(R (R Z5405 u26 26) u90 90)⟩,⟨(R u7 Z713 7),(R u7 Z1984 7),Z3384,Z5861⟩,⟨(R u28 Z979 28),(R u43 Z2249 43),Z3759,Z6932⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1358,Z2677,(R (R Z5085 u26 26) u90 90)⟩,⟨(R Z540 u67 67),Z1757,(R (R Z2928 u118 118) u128 128),(R (R Z5453 u36 36) u100 100)⟩,⟨(R Z783 u32 32),Z2038,Z3500,Z6733⟩,⟨Z1006,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3823,Z7064⟩⟩,⟨⟨Z334,(R u28 Z1404 28),Z2761,Z5187⟩,⟨(R u28 Z566 28),(R Z1893 u5 5),(R u121 Z3057 121),(R (R Z5683 u36 36) u100 100)⟩,⟨(R u65 Z849 65),(R Z2082 u100 100),Z3596,Z6799⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u111 Z2451 111),Z3866,Z7198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7562,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1163 71),(R Z2556 u115 115),(R (R Z4784 u26 26) u90 90)⟩,⟨(R u1 Z398 1),(R Z1605 u93 93),(R u51 Z2836 51),(R (R Z5371 u26 26) u90 90)⟩,⟨(R (R Z647 u69 69) u78 78),Z1937,(R (R Z3259 u125 125) u128 128),Z5741⟩,⟨(R (R Z966 u67 67) u115 115),(R (R Z2185 u110 110) u122 122),Z3710,Z6894⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u96 Z1226 96),(R u51 Z2619 51),(R (R Z4847 u36 36) u100 100)⟩,⟨(R (R Z487 u78 78) u90 90),(R u65 Z1701 65),Z2885,(R (R Z5413 u26 26) u90 90)⟩,⟨(R u71 Z733 71),(R u7 Z1996 7),Z3390,Z5871⟩,⟨(R u28 Z984 28),Z2280,Z3775,Z6942⟩⟩,⟨⟨(R u7 Z306 7),Z1384,Z2710,Z5100⟩,⟨Z546,(R Z1761 u100 100),(R u121 Z2955 121),(R (R Z5657 u36 36) u100 100)⟩,⟨(R u96 Z801 96),(R Z2055 u36 36),Z3531,Z6744⟩,⟨Z1015,(R u111 Z2336 111),Z3830,Z7074⟩⟩,⟨⟨(R u7 Z342 7),(R (R u28 Z1419 28) u32 32),(R (R Z2770 u118 118) u125 125),(R (R Z5324 u26 26) u90 90)⟩,⟨Z579,Z1899,(R (R Z3092 u59 59) u64 64),(R (R Z5687 u36 36) u100 100)⟩,⟨(R u65 Z856 65),(R u57 (R u43 Z2095 43) 57),Z3611,Z6811⟩,⟨(R u22 Z1082 22),Z2472,Z3875,Z7293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7421,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),(R u111 Z2489 111),Z3880⟩,⟨(R u71 Z363 71),(R (R (R u29 Z1472 29) u30 30) u61 61),(R u62 Z2783 62),(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z590,Z1911,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z5696 u36 36) u100 100)⟩,⟨(R (R Z911 u86 86) u90 90),(R u121 Z2128 121),Z3663,Z6835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7639,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),Z2586,(R (R Z4793 u26 26) u90 90)⟩,⟨(R u65 Z422 65),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2860,(R (R Z5379 u26 26) u90 90)⟩,⟨(R u14 Z657 14),(R (R Z1971 u110 110) u118 118),Z3335,Z5787⟩,⟨Z971,(R u43 Z2204 43),Z3722,Z6900⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u121 Z1276 121),Z2666,Z4877⟩,⟨Z493,Z1729,(R Z2904 u64 64),(R (R Z5443 u36 36) u100 100)⟩,⟨(R u71 Z745 71),(R u71 Z2016 71),Z3428,Z6715⟩,⟨Z989,(R (R Z2290 u100 100) u107 107),Z3784,Z6988⟩⟩,⟨⟨(R u71 Z320 71),(R Z1389 u92 92),Z2735,(R (R Z5134 u36 36) u100 100)⟩,⟨Z555,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u121 Z2963 121),(R (R Z5665 u36 36) u100 100)⟩,⟨Z811,Z2071,Z3581,Z6760⟩,⟨(R Z1022 u92 92),(R u111 Z2435 111),Z3841,Z7105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7499,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1143 7),(R u57 Z2512 57),Z3884⟩,⟨(R u71 Z367 71),(R u96 Z1584 96),(R u62 (R u22 Z2790 22) 62),(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R Z597 u92 92),(R Z1921 u69 69),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R Z5704 u36 36) u100 100)⟩,⟨Z917,(R Z2159 u46 46),Z3689,Z6886⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2602,(R (R Z4838 u36 36) u100 100)⟩,⟨(R u65 Z430 65),(R u1 Z1672 1),(R Z2873 u115 115),(R (R Z5395 u26 26) u90 90)⟩,⟨Z705,(R (R Z1976 u110 110) u118 118),Z3357,Z5852⟩,⟨Z976,(R u43 Z2245 43),Z3739,Z6923⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u28 Z1346 28),(R u51 Z2671 51),(R (R Z5077 u26 26) u90 90)⟩,⟨Z522,Z1746,Z2923,(R (R Z5448 u36 36) u100 100)⟩,⟨(R u111 (R u71 Z751 71) 111),(R u71 Z2022 71),Z3471,Z6720⟩,⟨Z1000,Z2295,Z3803,Z7055⟩⟩,⟨⟨(R u71 Z331 71),Z1393,(R Z2744 u61 61),Z5145⟩,⟨(R u28 Z562 28),(R (R (R Z1817 u67 67) u107 107) u115 115),(R u62 (R u57 Z2971 57) 62),(R (R Z5670 u36 36) u100 100)⟩,⟨(R u65 Z843 65),(R Z2078 u100 100),Z3589,Z6793⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R u111 (R Z2448 u107 107) 111),Z3860,Z7123⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7515,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1149 7),(R u121 Z2542 121),Z4762⟩,⟨Z386,(R u96 Z1589 96),Z2827,(R (R Z5367 u26 26) u90 90)⟩,⟨(R u29 Z615 29),Z1925,Z3255,Z5714⟩,⟨Z945,Z2171,Z3696,Z6890⟩⟩,⟨⟨Z155,Z1215,(R (R Z2611 u118 118) u122 122),(R (R Z4843 u36 36) u100 100)⟩,⟨(R u14 Z453 14),(R u65 Z1695 65),(R Z2877 u115 115),(R (R Z5406 u26 26) u90 90)⟩,⟨(R u7 Z716 7),(R u7 Z1987 7),Z3385,Z5862⟩,⟨Z980,(R u43 Z2252 43),Z3760,Z6933⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z1378,Z2703,(R (R Z5086 u26 26) u90 90)⟩,⟨(R (R Z541 u67 67) u107 107),Z1758,(R (R Z2930 u118 118) u128 128),(R (R Z5653 u36 36) u100 100)⟩,⟨(R u96 Z790 96),Z2044,Z3501,Z6734⟩,⟨Z1008,(R (R Z2320 u46 46) u61 61),Z3826,Z7068⟩⟩,⟨⟨(R u7 Z339 7),(R u28 Z1414 28),(R (R Z2766 u118 118) u125 125),Z5191⟩,⟨Z573,(R Z1894 u5 5),(R (R Z3069 u107 107) u115 115),(R (R Z5684 u36 36) u100 100)⟩,⟨(R u65 Z851 65),Z2083,Z3606,Z6802⟩,⟨(R u22 Z1077 22),(R u111 (R Z2452 u107 107) 111),Z3868,Z7202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7581,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),Z2560,(R (R (R (R Z4787 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u1 Z401 1),(R u96 (R u94 Z1634 94) 96),Z2853,(R (R Z5372 u26 26) u90 90)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R Z1948 u46 46),Z3318,Z5747⟩,⟨(R (R Z967 u67 67) u115 115),(R Z2186 u122 122),Z3712,Z6895⟩⟩,⟨⟨(R (R Z165 u3 3) u36 36),Z1227,(R u51 Z2620 51),(R (R Z4848 u36 36) u100 100)⟩,⟨(R (R Z489 u78 78) u90 90),(R u65 Z1703 65),Z2888,(R (R Z5414 u26 26) u90 90)⟩,⟨(R u71 Z736 71),(R u71 Z2007 71),Z3422,Z5872⟩,⟨(R u28 Z985 28),Z2281,Z3776,Z6951⟩⟩,⟨⟨(R u7 Z314 7),Z1385,(R (R Z2715 u100 100) u115 115),(R (R Z5127 u36 36) u100 100)⟩,⟨(R u28 Z549 28),(R Z1762 u100 100),(R u121 Z2956 121),(R (R Z5660 u36 36) u100 100)⟩,⟨Z802,Z2058,Z3545,Z6749⟩,⟨(R Z1017 u92 92),(R (R Z2346 u110 110) u125 125),Z3833,Z7078⟩⟩,⟨⟨(R u7 Z343 7),(R (R u28 (R Z1420 u26 26) 28) u32 32),(R u62 Z2774 62),(R (R Z5325 u26 26) u90 90)⟩,⟨Z581,Z1900,(R (R Z3118 u122 122) u128 128),(R (R Z5691 u36 36) u100 100)⟩,⟨Z864,(R u121 Z2115 121),Z3613,Z6814⟩,⟨(R u22 Z1088 22),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3876,Z7294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7490,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1137 7),Z2498,Z3881⟩,⟨(R u71 Z364 71),Z1553,(R u62 Z2786 62),(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R Z593 u92 92),Z1914,Z3211,(R (R Z5697 u36 36) u100 100)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z2131 u107 107),Z3665,Z6837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7717,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),Z2589,(R (R Z4796 u26 26) u90 90)⟩,⟨(R u65 Z424 65),Z1659,Z2865,(R (R Z5380 u26 26) u90 90)⟩,⟨(R u14 Z663 14),(R Z1973 u118 118),Z3351,Z5836⟩,⟨(R u28 Z972 28),(R (R (R u43 Z2212 43) u47 47) u59 59),Z3733,Z6915⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u121 Z1277 121),(R u51 Z2667 51),Z4903⟩,⟨(R u43 Z500 43),(R Z1735 u36 36),Z2910,(R (R Z5444 u36 36) u100 100)⟩,⟨(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z2018 71) 111),Z3454,Z6716⟩,⟨(R u28 Z990 28),(R (R Z2292 u100 100) u107 107),Z3786,Z7038⟩⟩,⟨⟨(R u71 Z321 71),(R Z1390 u92 92),(R Z2740 u61 61),(R (R Z5135 u36 36) u100 100)⟩,⟨(R u28 Z556 28),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5666 u36 36) u100 100)⟩,⟨(R u1 Z814 1),Z2072,Z3583,Z6764⟩,⟨Z1023,(R u111 Z2437 111),Z3854,Z7107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7504,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1145 7),(R u57 (R u51 Z2518 51) 57),Z3885⟩,⟨(R u71 Z368 71),(R u96 Z1585 96),(R u62 (R u22 Z2792 22) 62),(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R Z598 u92 92),(R Z1922 u69 69),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z5705 u36 36) u100 100)⟩,⟨(R u51 Z921 51),(R Z2162 u46 46),Z3690,Z6887⟩⟩,⟨⟨(R u65 Z70 65),(R u22 Z1195 22),(R (R Z2607 u118 118) u122 122),(R (R Z4839 u36 36) u100 100)⟩,⟨(R u65 Z431 65),(R u65 Z1689 65),(R Z2874 u115 115),(R (R Z5401 u26 26) u90 90)⟩,⟨(R u7 Z707 7),Z1977,Z3359,Z5858⟩,⟨Z977,(R u43 Z2246 43),Z3756,Z6924⟩⟩,⟨⟨Z286,(R u28 Z1347 28),(R u51 Z2673 51),(R (R Z5078 u26 26) u90 90)⟩,⟨Z525,Z1755,(R (R Z2925 u118 118) u128 128),(R (R Z5450 u36 36) u100 100)⟩,⟨Z758,(R u111 (R u71 Z2023 71) 111),Z3472,Z6731⟩,⟨Z1002,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3805,Z7059⟩⟩,⟨⟨(R u71 Z332 71),(R u28 Z1402 28),Z2757,Z5146⟩,⟨(R u28 Z563 28),Z1871,(R u121 Z3045 121),(R (R Z5671 u36 36) u100 100)⟩,⟨(R u65 Z845 65),(R Z2079 u100 100),Z3591,Z6794⟩,⟨(R (R Z1072 u69 69) u86 86),(R u111 (R Z2449 u107 107) 111),Z3861,Z7158⟩⟩⟩,⟨⟨⟨⟨Z35,Z7518,Z35,Z35⟩,(R u71 Z1158 71),(R u121 Z2550 121),Z4764⟩,⟨Z387,Z1597,(R u51 Z2830 51),(R (R Z5369 u26 26) u90 90)⟩,⟨Z638,Z1928,(R u111 Z3256 111),Z5716⟩,⟨Z948,Z2177,Z3707,Z6892⟩⟩,⟨⟨(R Z162 u3 3),(R u96 Z1217 96),(R (R Z2612 u118 118) u122 122),(R (R Z4845 u36 36) u100 100)⟩,⟨Z470,(R u65 Z1698 65),Z2878,(R (R Z5407 u26 26) u90 90)⟩,⟨(R u7 Z719 7),(R u7 Z1990 7),Z3386,Z5869⟩,⟨(R u28 Z981 28),Z2254,Z3762,Z6937⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1379,Z2705,(R (R Z5087 u26 26) u90 90)⟩,⟨(R (R Z544 u67 67) u107 107),(R Z1759 u100 100),(R u57 Z2945 57),(R (R Z5655 u36 36) u100 100)⟩,⟨Z791,(R Z2052 u36 36),Z3503,Z6736⟩,⟨Z1009,(R u111 Z2332 111),Z3827,Z7069⟩⟩,⟨⟨(R u7 Z340 7),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R Z2767 u118 118) u125 125),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z576,(R Z1897 u5 5),Z3071,(R (R Z5685 u36 36) u100 100)⟩,⟨(R u65 Z853 65),(R u57 (R u43 Z2086 43) 57),Z3609,Z6804⟩,⟨(R u22 Z1079 22),(R u111 (R Z2453 u107 107) 111),Z3873,Z7204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7584,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1167 71),Z2576,(R (R Z4788 u26 26) u90 90)⟩,⟨(R u65 Z415 65),(R u96 (R u94 Z1635 94) 96),Z2854,(R (R Z5374 u26 26) u90 90)⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1950 u46 46),Z3319,Z5773⟩,⟨(R (R Z968 u67 67) u115 115),(R (R Z2187 u110 110) u122 122),Z3713,Z6896⟩⟩,⟨⟨(R (R Z166 u3 3) u36 36),(R u96 Z1228 96),(R u51 Z2623 51),Z4853⟩,⟨(R Z490 u90 90),(R u65 Z1704 65),Z2897,(R (R Z5415 u26 26) u90 90)⟩,⟨(R u71 Z739 71),(R u71 Z2010 71),Z3424,Z6029⟩,⟨Z986,Z2284,Z3778,Z6955⟩⟩,⟨⟨(R u7 Z315 7),Z1386,(R (R Z2716 u100 100) u115 115),(R (R Z5128 u36 36) u100 100)⟩,⟨Z551,(R Z1764 u100 100),(R u121 Z2957 121),(R (R Z5661 u36 36) u100 100)⟩,⟨(R u96 Z803 96),Z2059,Z3547,Z6750⟩,⟨(R Z1018 u92 92),(R u111 Z2429 111),Z3835,Z7083⟩⟩,⟨⟨(R u7 Z344 7),(R u29 Z1461 29),(R u62 Z2777 62),(R (R Z5326 u26 26) u90 90)⟩,⟨Z583,Z1902,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5692 u36 36) u100 100)⟩,⟨(R u22 Z877 22),(R u121 Z2117 121),Z3620,Z6816⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R (R Z2477 u46 46) u47 47) u64 64),Z3877,Z7298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20205 ok20205)
