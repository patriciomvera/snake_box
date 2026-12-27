import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26163 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035947770123173978) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 139650862661696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 8560172038198548529174) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1657386792662138960)) (node (node (lf 1663115) (lf 9150611964845915668504) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 3162371)) (node (node (lf 10268876933) (lf 8855256905078282829868) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 9371927890719907987540) (lf 16711622839) (lf 16711622839)) (lf 15369789603) (lf 3211591)) (node (node (lf 4228112411) (lf 9150620983040286703660) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918561476612) (lf 8191102041038283653128) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1925227) (lf 3424633))) (node (node (node (lf 1204359) (lf 8855211858086892765208) (lf 1204359) (lf 1204359)) (node (lf 15637815463) (lf 8634031095177303195712) (lf 15637815463) (lf 15637815463)) (node (lf 14295916691) (lf 7969930279830390702118) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 81605370723245044590002182) (lf 8633850931400998748188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (lf 14832853149) (lf 3162383)) (node (node (lf 711652314142883974) (lf 123156845821996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1392794) (lf 1144034160575987798) (lf 1392794) (lf 1392794)) (lf 1062977070778040516) (lf 3375445)) (node (node (lf 15100797085) (lf 9150449851752004452406) (lf 15100797085) (lf 15100797085)) (node (lf 1035941177349128326) (lf 6051198665889813790732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458690218) (lf 10201653272))) (node (node (node (lf 4630814725) (lf 10201169944) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881714614408) (lf 9150566950839874437184) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 990910679573217476) (lf 936856486981271620) (lf 990910679573217476) (lf 990910679573217476)) (lf 16712130743)) (node (node (lf 1140957193) (lf 8633941003393546321948) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 136354877866086) (lf 132504104607889) (lf 132504104607889)) (lf 140202833862863) (lf 3244315)) (node (node (lf 10268893321) (lf 1144008871808434220) (lf 10268893321) (lf 10268893321)) (node (lf 106115691372703) (lf 9150639022727563657306) (lf 106115691372703) (lf 106115691372703)) (lf 131407277777095) (lf 3342687)) (node (node (lf 1008911880251703440) (lf 8043735279319965663286) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8634058124478159274122) (lf 7453160222693544607756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826438324327) (lf 12214919222))) (node (node (node (lf 1237127) (lf 8486457120597125791768) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 9372062987713613070400) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348761) (lf 7969930296323065118788) (lf 53332287348761) (lf 53332287348761)) (lf 136904768684216)) (node (node (lf 1543675923) (lf 1026906483659030556) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1053968763756265548) (lf 135802102669463) (lf 135802102669463)) (lf 123710025179345) (lf 3244331)) (node (node (lf 120407060603027) (lf 1116987273641639980) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 9372063008604333998182) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 3391851)) (node (node (lf 10773348923200854310916) (lf 9371972910223507357750) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 7453223278585886048278) (lf 6375989319) (lf 6375989319)) (lf 131407411994831) (lf 15301927012)))) (node (node (node (node (lf 155659) (lf 7822122132363240767512) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 1008911876090331200) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353681) (lf 8191327228716233981974) (lf 132506252353681) (lf 132506252353681)) (lf 132507191877809)) (node (node (lf 6346382602072256233604) (lf 9150638986443679940632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 14630469718) (lf 7449600047) (lf 7449600047)) (lf 1558295504352788506) (lf 3252619)) (node (node (lf 14295408773) (lf 7822284272944942678060) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 9150611997831264501844) (lf 16711688377) (lf 16711688377)) (lf 15772442819) (lf 3342663)) (node (node (lf 6375858207) (lf 9150666019036560490540) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 891813890416492552) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545428901930) (lf 3187075))) (node (node (node (lf 1335435) (lf 819738700836945944) (lf 1335435) (lf 1335435)) (node (lf 12416589989) (lf 981890277923536960) (lf 12416589989) (lf 12416589989)) (node (lf 1744981) (lf 972878685991010346) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 1433745) (lf 7084369465202851627036) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 126458870415456) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1008927827197329564) (lf 3293455)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (node (lf 173727132516380) (lf 1144039658134208598) (lf 173727132516380) (lf 173727132516380)) (lf 1062977070777794724) (lf 3490133)) (node (node (lf 15100780697) (lf 12214517814) (lf 15100780697) (lf 15100780697)) (node (lf 1663051) (lf 828743704692031500) (lf 1663051) (lf 1663051)) (lf 16175177963) (lf 1008889888475185176))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 9150593972437638709312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990910679573102740) (lf 1071965575314260038) (lf 990910679573102740) (lf 990910679573102740)) (lf 1144050661371723958)) (node (node (lf 5435957257) (lf 116558702215196) (lf 5435957257) (lf 5435957257)) (node (lf 1507476) (lf 139653681234026) (lf 1507476) (lf 1507476)) (lf 1144037465621479630) (lf 3178789)) (node (node (lf 10268876937) (lf 8412670155297269645356) (lf 10268876937) (lf 10268876937)) (node (lf 12819292319) (lf 9150612004428334268512) (lf 12819292319) (lf 12819292319)) (lf 131407143526599) (lf 3490145)) (node (node (lf 2885984291) (lf 9150539923744552026166) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 8191102043237306908684) (lf 44535388872717) (lf 44535388872717)) (lf 110621361578709332567638062) (lf 12886040640))) (node (node (node (lf 9739988966106397196292) (lf 9371900836136794882072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 15033172044) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865689) (lf 7969930297422576746566) (lf 66526426865689) (lf 66526426865689)) (lf 69826438225983)) (node (node (lf 14161191059) (lf 9371972895929856196636) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552431766) (lf 1144050653250650188) (lf 855785096552431766) (lf 855785096552431766)) (lf 15101305041) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 8486484153190006341676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 5460866824533992112136) (lf 13356277955) (lf 13356277955)) (lf 66528037642343) (lf 3244399)) (node (node (lf 15369281699) (lf 9371999931821271629878) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 8191102048734865047574) (lf 14027448519) (lf 14027448519)) (lf 140203773452495) (lf 15435874315)))) (node (node (node (node (lf 548883) (lf 774702703892070424) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 1080969471202000960) (lf 15503646887) (lf 15503646887)) (node (lf 1080987069898670224) (lf 999900282681540634) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1085498367919390896)) (node (node (lf 253969) (lf 9372062965723380514840) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 15704342614) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3383707)) (node (node (lf 47830836387863) (lf 8633941012189639344172) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 9150639019429028773972) (lf 12953526425) (lf 12953526425)) (lf 57731139018789) (lf 3342667)) (node (node (lf 1826975) (lf 864791189114060854) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 999900281473581064) (lf 1630279) (lf 1630279)) (lf 131407546245291) (lf 3383707))) (node (node (node (lf 1597603) (lf 864774697110732824) (lf 1597603) (lf 1597603)) (node (lf 15637880997) (lf 1053947873035206720) (lf 15637880997) (lf 15637880997)) (node (lf 12544182333624451366932) (lf 1071957878195994672) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8121147447)) (node (node (lf 1302663) (lf 819740899860201500) (lf 1302663) (lf 1302663)) (node (lf 16174686383) (lf 139653010145376) (lf 16174686383) (lf 16174686383)) (lf 69825498701911) (lf 3227927)) (node (node (lf 48929945329673) (lf 94563771973676) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956063) (lf 1080992560946430038) (lf 69823350956063) (lf 69823350956063)) (lf 65427989127207) (lf 3424599)) (node (node (lf 12953264273) (lf 126456051843126) (lf 12953264273) (lf 12953264273)) (node (lf 99740291233317385788735498) (lf 7453151215494289850380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175177901) (lf 1143997877296545816))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 9150611986836148224064) (lf 15772000427) (lf 15772000427)) (node (lf 52232641372183) (lf 999913478834339920) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161176)) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 116554004594764) (lf 1499191) (lf 1499191)) (lf 1144037465621381278) (lf 3162407)) (node (node (lf 14563877001) (lf 9150539918246993887276) (lf 14563877001) (lf 14563877001)) (node (lf 9371810785588483047582) (lf 9150666047623862812768) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 135805726941351) (lf 3424613)) (node (node (lf 11476967587) (lf 1035927976699150390) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 936849886958714892) (lf 1695823) (lf 1695823)) (lf 132507192090831) (lf 1116998269764829248))) (node (node (node (lf 684626317392527492) (lf 1053925882802651160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062944631225090188) (lf 16107044940) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136904298930329) (lf 140204310388927)) (node (node (lf 945840594210685075) (lf 100067101294636) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1107989974220062870) (lf 1035944469373567060) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6913040483) (lf 3277117)) (node (node (lf 86322065875085) (lf 9371927868729675431980) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 828744803935240200) (lf 13624729795) (lf 13624729795)) (lf 15638257893) (lf 3408241)) (node (node (lf 1876133) (lf 12885606464) (lf 1876133) (lf 1876133)) (node (lf 14966972619) (lf 891813891356016662) (lf 14966972619) (lf 14966972619)) (lf 9372026984762365821102) (lf 16107266160)))) (node (node (node (node (lf 1138821) (lf 8264916047727113371672) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 8043735284817523802176) (lf 11208532105) (lf 11208532105)) (node (lf 6107603027) (lf 7969876236634862157862) (lf 6107603027) (lf 6107603027)) (lf 974931)) (node (node (lf 385031) (lf 7822194192156302082076) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 123159932829786) (lf 12819226791) (lf 12819226791)) (lf 990912328639266970) (lf 3260681)) (node (node (lf 84023517546408279781031942) (lf 11543347244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819194011) (lf 9372062998708729348180) (lf 12819194011) (lf 12819194011)) (lf 1603338648727093284) (lf 3178833)) (node (node (lf 12819095703) (lf 8265006136212335362102) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 7969930263337716285448) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407411962027) (lf 3506559))) (node (node (node (lf 1409359877) (lf 8633941001194523066392) (lf 1409359877) (lf 1409359877)) (node (lf 15637815433) (lf 8265123235300205346880) (lf 15637815433) (lf 15637815433)) (node (lf 117112149942421) (lf 7969930285327948841008) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 1695903) (lf 864776895462899740) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (lf 105785658223678075989245982) (lf 3490073)) (node (node (lf 10268893333) (lf 1035922479140929580) (lf 10268893333) (lf 10268893333)) (node (lf 12953575607) (lf 8412724223781565628506) (lf 12953575607) (lf 12953575607)) (lf 131407277777123) (lf 3440987)) (node (node (lf 864778000343957648) (lf 139650191573046) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 981897982089117834) (lf 8559955859918876213260) (lf 981897982089117834) (lf 981897982089117834)) (lf 62129856929895) (lf 94567060308012))) (node (node (node (lf 188423) (lf 954846689658306584) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 9150639008433912496192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287348821) (lf 1071975470918910040) (lf 53332287348821) (lf 53332287348821)) (lf 136905708339416)) (node (node (lf 1450129) (lf 136349911810076) (lf 1450129) (lf 1450129)) (node (lf 105015777091751) (lf 1117012562409111628) (lf 105015777091751) (lf 105015777091751)) (lf 1585320401457315920) (lf 3309863)) (node (node (lf 10404098780955983101962) (lf 1026915279752052780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575609) (lf 9150639028225121796196) (lf 12953575609) (lf 12953575609)) (lf 9076870068535266394278) (lf 3457383)) (node (node (lf 1017906985415508131) (lf 9150566945342316298294) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 7449747535) (lf 1071957875780075532) (lf 7449747535) (lf 7449747535)) (lf 132507192058031) (lf 1106006))) (node (node (node (lf 614411) (lf 8412697165899917639704) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (lf 136354006204568) (lf 140204243271870)) (node (node (lf 10537312403) (lf 8043600165833586163756) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1144030862041071700) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 3547567)) (node (node (lf 121506572181645) (lf 8486529189186280128556) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 8781325793804024987656) (lf 15235375299) (lf 15235375299)) (lf 16175145189) (lf 3359091)) (node (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1071957876451164182) (lf 16040845519) (lf 16040845519)) (lf 62129856913489) (lf 116554004594695))))) (node (node (node (node (node (lf 155653) (lf 1053962168632688730) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 954868679756578880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716465226540220432) (lf 7674755344256643710998) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792662138928)) (node (node (lf 42334217805837) (lf 9371972893730832941080) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (lf 1558297154224275530) (lf 3187075)) (node (node (lf 14295441557) (lf 9150404810258172526636) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 8412724220483030745172) (lf 136901614297241) (lf 136901614297241)) (lf 15772475619) (lf 3227975)) (node (node (lf 6375596059) (lf 8855491092258906521644) (lf 6375596059) (lf 6375596059)) (node (lf 11953940561512599404548) (lf 828759097586614280) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61030076604459) (lf 3449251))) (node (node (node (lf 1335431) (lf 9150359763266782461976) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 8855392024062220468288) (lf 12416508041) (lf 12416508041)) (node (lf 14698569923) (lf 8191327237512327004198) (lf 14698569923) (lf 14698569923)) (lf 2023635)) (node (node (lf 1187979) (lf 8855211860285916020764) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 136354072559706) (lf 62126769446957) (lf 62126769446957)) (lf 15101305045) (lf 3211535)) (node (node (lf 819738705199775878) (lf 125355869110316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 532525) (lf 1026943867054456918) (lf 532525) (lf 532525)) (lf 1062977070778040484) (lf 3391829)) (node (node (lf 12953313433) (lf 9371810780636921724982) (lf 12953313433) (lf 12953313433)) (node (lf 126457193447558) (lf 6124985642184786214924) (lf 126457193447558) (lf 126457193447558)) (lf 1071986469458493610) (lf 954846692946640920))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432230536) (lf 9371927879724791709760) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 990910679573217428) (lf 972885284000301124) (lf 990910679573217428) (lf 990910679573217428)) (lf 17114783975)) (node (node (lf 3288473613) (lf 8855301932278463594524) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 139653412798566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140202833862815) (lf 3277083)) (node (node (lf 12416393367) (lf 954857684774584364) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117047) (lf 9150666044325327929434) (lf 140200686117047) (lf 140200686117047)) (lf 131407277777063) (lf 3375457)) (node (node (lf 1008911880117485712) (lf 8265096208204882935862) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 44535388921925) (lf 7674521151578461880332) (lf 44535388921925) (lf 44535388921925)) (lf 61030076833839) (lf 100064618528822))) (node (node (node (lf 1368199) (lf 8634031073187070640152) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 14227767372) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 8191327254005001420868) (lf 66526426882073) (lf 66526426882073)) (lf 1941725)) (node (node (lf 1812127763) (lf 1035913683047989276) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 1080992560946430028) (lf 105015642742935) (lf 105015642742935)) (lf 15101321433) (lf 3309867)) (node (node (lf 14698127515) (lf 1144008871808516140) (lf 14698127515) (lf 14698127515)) (node (lf 5033730115) (lf 9150666053121420951658) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 3441003)) (node (node (lf 1351843) (lf 9371981917422762115126) (lf 1351843) (lf 1351843)) (node (lf 7449731143) (lf 7969732112650693017622) (lf 7449731143) (lf 7449731143)) (lf 131407411994799) (lf 15301640203)))) (node (node (node (node (lf 286731) (lf 6715389545532692463640) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1026926274868248640) (lf 15503515811) (lf 15503515811)) (node (lf 131956429430990) (lf 8560262110191096102934) (lf 131956429430990) (lf 131956429430990)) (lf 132507057856721)) (node (node (lf 702640716170477700) (lf 9371999915328597213208) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 15033172054) (lf 11879702699) (lf 11879702699)) (lf 122610379350219) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 864785692227010604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515673) (lf 9371972926716181774420) (lf 1515673) (lf 1515673)) (lf 15772442787) (lf 3162443)) (node (node (lf 1302683) (lf 9372026947921477763116) (lf 1302683) (lf 1302683)) (node (lf 125357547602052) (lf 909828288926007304) (lf 125357547602052) (lf 125357547602052)) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 1597579) (lf 105563317338136) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 1008911876090413120) (lf 11879620745) (lf 11879620745)) (node (lf 46734814781461) (lf 1071957877793341482) (lf 46734814781461) (lf 46734814781461)) (lf 8523817079)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333661712) (lf 128657893703776) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 1826911) (lf 3326223)) (node (node (lf 13745439023113) (lf 136350985551916) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1053968763756265558) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3539285)) (node (node (lf 12953297041) (lf 119858981978166) (lf 12953297041) (lf 12953297041)) (node (lf 58829979623499) (lf 7010429357724455305228) (lf 58829979623499) (lf 58829979623499)) (lf 15906726117) (lf 1026904286984699928))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8486529200181396406336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775721031) (lf 936859785516154954) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 5436219409) (lf 10469687324) (lf 5436219409) (lf 5436219409)) (node (lf 12349374612) (lf 136355548954736) (lf 12349374612) (lf 12349374612)) (lf 1008928926708908190) (lf 3195173)) (node (node (lf 12416393365) (lf 8486457131592242069548) (lf 12416393365) (lf 12416393365)) (node (lf 17114325175) (lf 9150621011627589025888) (lf 17114325175) (lf 17114325175)) (lf 131407143526567) (lf 3514795)) (node (node (lf 3422855203) (lf 981884780365398070) (lf 3422855203) (lf 3422855203)) (node (lf 1495239061920104516) (lf 7674638245168773726220) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 110621361578709332299202606) (lf 105562176585792))) (node (node (node (lf 1188959098322862084) (lf 981868287690981400) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 792728653582860428) (lf 15301640268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769369) (lf 8191327257303536304202) (lf 66526963769369) (lf 66526963769369)) (lf 1720444884563640414)) (node (node (lf 10403111059) (lf 9150638988642703196188) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287311014) (lf 981901273039814740) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15101272273) (lf 3309873)) (node (node (lf 1286173) (lf 8634058105779951190060) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 828739306377019400) (lf 13624713411) (lf 13624713411)) (lf 66528037642341) (lf 3285391)) (node (node (lf 1417381) (lf 9150666024534118629430) (lf 1417381) (lf 1417381)) (node (lf 14966989007) (lf 828759098526138390) (lf 14966989007) (lf 14966989007)) (lf 9372026984762366017742) (lf 15436177510)))) (node (node (node (node (lf 548899) (lf 7822194189957278826520) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 1116998268757835840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429430928) (lf 8191147093527231856678) (lf 131956429430928) (lf 131956429430928)) (lf 1085498367650955440)) (node (node (lf 385041) (lf 6715389547731715719196) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 16107044950) (lf 11745452199) (lf 11745452199)) (lf 999920078253867210) (lf 3178761)) (node (node (lf 47832447000599) (lf 8855301941074556616748) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 9371999948313946046548) (lf 16711688377) (lf 16711688377)) (lf 1603338648727339076) (lf 3375437)) (node (node (lf 10671579287) (lf 7822284278442500816950) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512300269574) (lf 1044936277747367944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130307900334283) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 8043645190834743672856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 1080969471202082880) (lf 15637717129) (lf 15637717129)) (node (lf 1531270608053633044) (lf 7969876242132420296752) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8523800679)) (node (node (lf 1433735) (lf 8264961085922410414108) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 53332690001951) (lf 3277079)) (node (node (lf 1261056275853262868) (lf 981879282807177260) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823216672815) (lf 1117021358502264918) (lf 69823216672815) (lf 69823216672815)) (lf 57731273252903) (lf 3490135)) (node (node (lf 15100747921) (lf 128655075131446) (lf 15100747921) (lf 15100747921)) (node (lf 120410416439491) (lf 7674512144379207122956) (lf 120410416439491) (lf 120410416439491)) (lf 15906676909) (lf 10470088732))) (node (node (node (lf 13221666949) (lf 139648178307096) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 9371972915721065496640) (lf 11745452195) (lf 11745452195)) (node (lf 103367511432038939215151174) (lf 1044949475108126800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 206716307046488)) (node (node (lf 14026940557) (lf 126454307012636) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1117009263874179148) (lf 34638307581975) (lf 34638307581975)) (lf 1144036915530023070) (lf 3211559)) (node (node (lf 14564139161) (lf 9371900847131911159852) (lf 14564139161) (lf 14564139161)) (node (lf 1581121) (lf 9372063005305799114848) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 3457381)) (node (node (lf 15235063971) (lf 1053942375477067830) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 972878683977744396) (lf 5436465227) (lf 5436465227)) (lf 132507192090799) (lf 1105996))) (node (node (node (lf 106507) (lf 1080947480969527320) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 16643981388) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136354476007636) (lf 140204310257855)) (node (node (lf 1220629) (lf 819749695282135084) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1053958868151484500) (lf 12953526455) (lf 12953526455)) (lf 7181475939) (lf 3244351)) (node (node (lf 121506572230805) (lf 8412724198492798189612) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (lf 136905372803303) (lf 3441009)) (node (node (lf 11611185285) (lf 119859653066816) (lf 11611185285) (lf 11611185285)) (node (lf 16040714443) (lf 936849887629803542) (lf 16040714443) (lf 16040714443)) (lf 9372026984762097385646) (lf 16644104312)))) (node (node (node (node (lf 1204357) (lf 8412490000317058220056) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 8265096213702441074752) (lf 15637733541) (lf 15637733541)) (node (lf 6107619411) (lf 7453376409769309945894) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 385055) (lf 774704903586414620) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 999919527894007962) (lf 3293449)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (node (lf 1556650) (lf 1026940568519524438) (lf 1556650) (lf 1556650)) (lf 130307766132933) (lf 3211601)) (node (node (lf 14966579351) (lf 8412580088802280210486) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 8560262102494514708488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419) (lf 1105931))) (node (node (node (lf 2483101701) (lf 8855301930079440338968) (lf 2483101701) (lf 2483101701)) (node (lf 15637880969) (lf 8412697187890150195264) (lf 15637880969) (lf 15637880969)) (node (lf 121510599237781) (lf 972881985465417790) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575)) (node (node (lf 1695919) (lf 7822284264148849655836) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 139653278580836) (lf 12953460881) (lf 12953460881)) (lf 123710025195727) (lf 3522841)) (node (node (lf 84122774184073) (lf 1053936877918847020) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 9150593986731289870426) (lf 12953575599) (lf 12953575599)) (lf 128108608643271) (lf 3473755)) (node (node (lf 1008893188419813520) (lf 100061330112566) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1053955576127045770) (lf 8781316788803793485836) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 69826572574827) (lf 94567060389932))) (node (node (node (lf 319495) (lf 8043735262827291246616) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 9371999937318829768768) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1044957171689521246) (lf 66526426882133) (lf 66526426882133)) (lf 136905708339384)) (node (node (lf 1712273) (lf 139648446742556) (lf 1712273) (lf 1712273)) (node (lf 105015777091735) (lf 1144034160575987788) (lf 105015777091735) (lf 105015777091735)) (lf 193520556818520) (lf 3326247)) (node (node (lf 10404368998033136959498) (lf 1035922479141011500) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575601) (lf 9372063007504822370404) (lf 12953575601) (lf 12953575601)) (lf 8781695141208057757862) (lf 3309929)) (node (node (lf 1351717) (lf 8412724203990356328502) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 828744804740546580) (lf 5302214727) (lf 5302214727)) (lf 140203907735759) (lf 14630838362))) (node (node (node (lf 1155211) (lf 9150566928849641881624) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (lf 136354476007576) (lf 140204243140798)) (node (node (lf 14295408787) (lf 8264961094718503436332) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 8265123246295321624660) (lf 12953526455) (lf 12953526455)) (lf 15504023779) (lf 3195205)) (node (node (lf 990878240020267148) (lf 8634103141776224976940) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 828747002958528520) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016101) (lf 3252619)) (node (node (lf 56628540137507) (lf 128655746220096) (lf 56628540137507) (lf 56628540137507)) (node (lf 8781650092566125297862) (lf 7453367393773962166294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913457) (lf 125353386082390))))) (node (node (node (node (node (lf 286725) (lf 1080983766396960858) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 105558888251456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12396716473473078771728) (lf 8560199059796312801302) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192107241)) (node (node (lf 81000834017446539126980612) (lf 9150620972045170425880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 1558297154224275482) (lf 3195139)) (node (node (lf 10537312389) (lf 105564659515436) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 9150593983432754987092) (lf 1581241) (lf 1581241)) (lf 15504007363) (lf 3260743)) (node (node (lf 4228112407) (lf 9150638997438796218412) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 7969786148149640167432) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545429098570) (lf 3473785))) (node (node (node (lf 1597575) (lf 9371720692151699734552) (lf 1597575) (lf 1597575)) (node (lf 15637880999) (lf 9150539929242110165056) (lf 15637880999) (lf 15637880999)) (node (lf 14698569875) (lf 8560262118987189125158) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 139652607492186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101304989) (lf 3244303)) (node (node (lf 819742003801809030) (lf 126455380754476) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 532509) (lf 1117015860944044118) (lf 532509) (lf 532509)) (lf 1044961022799544484) (lf 3424597)) (node (node (lf 15101075615) (lf 12214435894) (lf 15101075615) (lf 15101075615)) (node (lf 126457663250566) (lf 6272559594774731063308) (lf 126457663250566) (lf 126457663250566)) (lf 1062978719843958954) (lf 83571944112152))) (node (node (node (lf 10000343173) (lf 10201251864) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432214152) (lf 8412724209487914467392) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 972894631594852500) (lf 972886383511928902) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114783927)) (node (node (lf 5435957261) (lf 9371810766343270563868) (lf 5435957261) (lf 5435957261)) (node (lf 12416491669) (lf 131957099724906) (lf 12416491669) (lf 12416491669)) (lf 140202699612367) (lf 3293467)) (node (node (lf 14563877015) (lf 8043735273822407524396) (lf 14563877015) (lf 14563877015)) (node (lf 140200686117039) (lf 9372026973210245202010) (lf 140200686117039) (lf 140200686117039)) (lf 135805324288199) (lf 3408225)) (node (node (lf 1335331) (lf 8412670160794827784246) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 7969669056758351577100) (lf 44535388921869) (lf 44535388921869)) (lf 110621361578709332567834670) (lf 981884783385329718))) (node (node (node (lf 1630343) (lf 8855392002071987912728) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 704588) (lf 3020251149) (lf 3020251149)) (node (lf 66526963769429) (lf 8560262135479863541828) (lf 66526963769429) (lf 66526963769429)) (lf 1933532)) (node (node (lf 10134659219) (lf 1053928081825906716) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1117021358502264908) (lf 135802505322663) (lf 135802505322663)) (lf 15101321425) (lf 3178801)) (node (node (lf 14698143899) (lf 8265123224305089069100) (lf 14698143899) (lf 14698143899)) (node (lf 5033746499) (lf 9372063010803357253738) (lf 5033746499) (lf 5033746499)) (lf 62129454243941) (lf 3457387)) (node (node (lf 11611185315) (lf 8855491097756464660534) (lf 11611185315) (lf 11611185315)) (node (lf 7449862223) (lf 828753600967917590) (lf 7449862223) (lf 7449862223)) (lf 140203773485263) (lf 15301959780)))) (node (node (node (node (lf 548875) (lf 7084324427007554584600) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 1035933474257207360) (lf 12282355879) (lf 12282355879)) (node (lf 123159329751184) (lf 8781695096670051434518) (lf 123159329751184) (lf 123159329751184)) (lf 1085498367919587536)) (node (node (lf 774698310208405636) (lf 9150666008041444212760) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 15301640278) (lf 11879702695) (lf 11879702695)) (lf 122610379350171) (lf 3482023)) (node (node (lf 30238247673875) (lf 8412580083304722071596) (lf 30238247673875) (lf 30238247673875)) (node (lf 2039993) (lf 8634112170965712289876) (lf 2039993) (lf 2039993)) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 1302679) (lf 9372062976718496792620) (lf 1302679) (lf 1302679)) (node (lf 1026937276495052932) (lf 936849886690279432) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407546245347) (lf 3416479))) (node (node (node (lf 1335443) (lf 864774696439644184) (lf 1335443) (lf 1335443)) (node (lf 15637815461) (lf 1026926274868330560) (lf 15637815461) (lf 15637815461)) (node (lf 1531272257522516036) (lf 972878686393663536) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147495)) (node (node (lf 1433739) (lf 819740899189112860) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 131956428636256) (lf 11879702701) (lf 11879702701)) (lf 53332690034775) (lf 3162391)) (node (node (lf 48929945346069) (lf 139649520484396) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211759) (lf 1117019159478976598) (lf 35738356211759) (lf 35738356211759)) (lf 61029942616135) (lf 3359063)) (node (node (lf 15100780689) (lf 123157516910646) (lf 15100780689) (lf 15100780689)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726061) (lf 1035911486239457304))) (node (node (node (lf 11074117765) (lf 128653061865496) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 8634103152771341254720) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775720983) (lf 1044946176573243466) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264484952)) (node (node (lf 9731940489) (lf 119857237147676) (lf 9731940489) (lf 9731940489)) (node (lf 1343636) (lf 139654083887216) (lf 1343636) (lf 1343636)) (lf 1144037465621479582) (lf 3227941)) (node (node (lf 14563877013) (lf 8634031084182186917932) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 8855491120846208843872) (lf 17114325167) (lf 17114325167)) (lf 127008828350631) (lf 3375461)) (node (node (lf 2886000675) (lf 1008906378532274230) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 882806691430170636) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507192090855) (lf 954868683179196480))) (node (node (node (lf 1188963496369373188) (lf 1026904284635775000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062946280693907620) (lf 15435874380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136904298930389) (lf 8781695132953935151192) (lf 136904298930389) (lf 136904298930389)) (lf 1720444884563640382)) (node (node (lf 14161207443) (lf 9372026939125384740892) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287310998) (lf 1008922871206690900) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1013431976714764496) (lf 3326257)) (node (node (lf 10537361557) (lf 8855419034664868462636) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 7969624018563054534664) (lf 14161584323) (lf 14161584323)) (lf 1621357445551800420) (lf 3309935)) (node (node (lf 15369347237) (lf 12885524544) (lf 15369347237) (lf 15369347237)) (node (lf 16040730831) (lf 7969786155846221561878) (lf 16040730831) (lf 16040730831)) (lf 9372026984762366017710) (lf 15704580202)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702704563159064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1144019866924712000) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 972878685722574886) (lf 1728595) (lf 1728595)) (lf 1085497268139327664)) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 16643981398) (lf 12819226795) (lf 12819226795)) (lf 999920078253867162) (lf 3211529)) (node (node (lf 84022336846697872777953286) (lf 9150449846254446313516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184537) (lf 9150666041026793046100) (lf 136902151184537) (lf 136902151184537)) (lf 1603338648727339044) (lf 3391821)) (node (node (lf 12819095707) (lf 864791189785149494) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1071957875511640072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130307900137643) (lf 3441023))) (node (node (node (lf 1089541) (lf 8265006119719660945432) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 1116998268757917760) (lf 12416589961) (lf 12416589961)) (node (lf 1531272257522401300) (lf 7969885249331675054128) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523800663)) (node (node (lf 1695879) (lf 8412535038512355262492) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 128658162139236) (lf 12953460909) (lf 12953460909)) (lf 52232909938767) (lf 3293463)) (node (node (lf 1261056275853262856) (lf 1008900880974053420) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11732417495893667069982) (lf 1117024657037197398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029808136231) (lf 3359067)) (node (node (lf 15101075609) (lf 131953610063926) (lf 15101075609) (lf 15101075609)) (node (lf 129206509461699) (lf 7969660049559096819724) (lf 129206509461699) (lf 129206509461699)) (lf 1080994218402152620) (lf 10470121500))) (node (node (node (lf 13221798021) (lf 954846689524023320) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 9150620994035402981440) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151126) (lf 999917876880851032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775456473)) (node (node (lf 1187977) (lf 128653330300956) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578662) (lf 136347495612492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843297) (lf 3227943)) (node (node (lf 7969822186296669536392) (lf 981879282807259180) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592305) (lf 9150621013826612281444) (lf 4362592305) (lf 4362592305)) (lf 135805189808295) (lf 3506533)) (node (node (lf 11476983971) (lf 1144014369366655030) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 999900281742016524) (lf 5436465223) (lf 5436465223)) (lf 140203907735783) (lf 14228185172))) (node (node (node (lf 221195) (lf 1116976278525362200) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 17046683724) (lf 1433647) (lf 1433647)) (lf 123159866671256) (lf 140203773386943)) (node (node (lf 46731190542357) (lf 7822239236948668891180) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515703) (lf 1080980466318360660) (lf 1515703) (lf 1515703)) (lf 6778806339) (lf 3309887)) (node (node (lf 10537312397) (lf 8634085127377715462188) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 7969669054559328321544) (lf 15235342531) (lf 15235342531)) (lf 16175145191) (lf 3457393)) (node (node (lf 15369347237) (lf 123158187999296) (lf 15369347237) (lf 15369347237)) (node (lf 14966972615) (lf 972878684648833046) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710) (lf 17046757502)))) (node (node (node (node (lf 1335429) (lf 8486276976612030644248) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 8412670166292385923136) (lf 12416589991) (lf 12416589991)) (node (lf 14698586323) (lf 8191264187117543702566) (lf 14698586323) (lf 14698586323)) (lf 811059)) (node (node (lf 647199) (lf 8412490002516081475612) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 126458467762266) (lf 16040583343) (lf 16040583343)) (lf 15101305051) (lf 3326217)) (node (node (lf 100615985504407) (lf 11543429164) (lf 100615985504407) (lf 100615985504407)) (node (lf 1556634) (lf 1053962166686400598) (lf 1556634) (lf 1556634)) (lf 130307766132901) (lf 3244369)) (node (node (lf 14966841503) (lf 8633941017687197483062) (lf 14966841503) (lf 14966841503)) (node (lf 127007486173379) (lf 5534689831825006821388) (lf 127007486173379) (lf 127007486173379)) (lf 129207851638955) (lf 702645113813434392))) (node (node (node (lf 4630585349) (lf 9150449835259330035736) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 8634058116775067467840) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119311307415701) (lf 999903583229689918) (lf 119311307415701) (lf 119311307415701)) (lf 17114800375)) (node (node (lf 7600842271574581133446) (lf 8412580074508629049372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174817457) (lf 128658296356966) (lf 16174817457) (lf 16174817457)) (lf 140202833862875) (lf 3162395)) (node (node (lf 101715094462613) (lf 1080958476085723180) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 9150612001129799385178) (lf 12953575583) (lf 12953575583)) (lf 128108608643239) (lf 3490139)) (node (node (lf 1008911880251736216) (lf 1116992771199696950) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1053962173398212746) (lf 828744804203675660) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856929871) (lf 981879285827190828))) (node (node (node (lf 581639) (lf 8265096191712208519192) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 9150666030031676768320) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603545) (lf 1071978769453793374) (lf 48934106603545) (lf 48934106603545)) (lf 136905708208312)) (node (node (lf 14027202705) (lf 8412670146501176623132) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 1117015860944044108) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457315920) (lf 3162411)) (node (node (lf 10671595675) (lf 1053936877918928940) (lf 10671595675) (lf 10671595675)) (node (lf 106115624272048) (lf 9150639029324633423974) (lf 106115624272048) (lf 106115624272048)) (lf 9076843046387410583718) (lf 3342697)) (node (node (lf 1315075282931302404) (lf 9150593966940080570422) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989323) (lf 972878684514615316) (lf 6375989323) (lf 6375989323)) (lf 140203907735727) (lf 15033491552))) (node (node (node (lf 1269899) (lf 8412724187497681911832) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (lf 1117015867454554264) (lf 140203706269886)) (node (node (lf 10537345173) (lf 8412535047308448284716) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184567) (lf 8412697198885266473044) (lf 136902151184567) (lf 136902151184567)) (lf 15772459235) (lf 3227973)) (node (node (lf 1302559) (lf 9150611975841031946284) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 828753600028393480) (lf 1613893) (lf 1613893)) (lf 16712081641) (lf 3375481)) (node (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 7674728322658879438870) (lf 1712209) (lf 1712209)) (lf 62129856716849) (lf 139646433148939))))) (node (node (node (node (node (lf 548869) (lf 85772107743256) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 981890277923455040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353743) (lf 7969930271034297679894) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074449)) (node (node (lf 95118293049477) (lf 8855491081263790243864) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (lf 1558297154224209946) (lf 3227907)) (node (node (lf 14295474325) (lf 864785691555921964) (lf 14295474325) (lf 14295474325)) (node (lf 12953526425) (lf 8634103163766457532500) (lf 12953526425) (lf 12953526425)) (lf 15504007331) (lf 3293511)) (node (node (lf 6375596055) (lf 9371999926323713490988) (lf 6375596055) (lf 6375596055)) (node (lf 125358554259650) (lf 882806691161735176) (lf 125358554259650) (lf 125358554259650)) (lf 1630363545429098538) (lf 3506553))) (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 9371900858127027437632) (lf 15637733513) (lf 15637733513)) (node (lf 981901281160872082) (lf 8781650069469870669862) (lf 981901281160872082) (lf 981901281160872082)) (lf 16510632146)) (node (node (lf 1302673) (lf 9371720694350722990108) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 125359358771296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832803997) (lf 3260687)) (node (node (lf 819742003734659206) (lf 128654404042796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 368669) (lf 1117018059967332438) (lf 368669) (lf 368669)) (lf 1062975421309026468) (lf 3473749)) (node (node (lf 12953297049) (lf 116560447045686) (lf 12953297049) (lf 12953297049)) (node (lf 1035941177349128326) (lf 6493920523659648335884) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071985919098699946) (lf 981868290710913048))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8634085138372831739968) (lf 1400875) (lf 1400875)) (node (lf 990909030104334484) (lf 999907981276201030) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577781943)) (node (node (lf 3288473609) (lf 10469605404) (lf 3288473609) (lf 3288473609)) (node (lf 1507492) (lf 136355146301546) (lf 1507492) (lf 1507492)) (lf 140202699612319) (lf 3326235)) (node (node (lf 119309428007063) (lf 8265096202707324796972) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 9372063002007264231514) (lf 12819292335) (lf 12819292335)) (lf 128108608413863) (lf 3440993)) (node (node (lf 2617548835) (lf 8634031089679745056822) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (lf 110620845065368920025317422) (lf 12886007872))) (node (node (node (lf 9739988966106397196292) (lf 9150539907251877609496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 14630469708) (lf 3020201997) (lf 3020201997)) (node (lf 53332287332377) (lf 8781560015069509140550) (lf 53332287332377) (lf 53332287332377)) (lf 2089087)) (node (node (lf 10403094675) (lf 1080949679992782876) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1117024657037197388) (lf 135802505322647) (lf 135802505322647)) (lf 15101305049) (lf 3211569)) (node (node (lf 14698111123) (lf 8412697176895033917484) (lf 14698111123) (lf 14698111123)) (node (lf 6644359235) (lf 9372063014101892137072) (lf 6644359235) (lf 6644359235)) (lf 66527500755045) (lf 3162479)) (node (node (lf 125905692565667) (lf 9150639002936354357302) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 7969741119849947774998) (lf 14027448523) (lf 14027448523)) (lf 140203773485231) (lf 15436144742)))) (node (node (node (node (lf 286739) (lf 94568200896536) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1053947873035124800) (lf 15503581351) (lf 15503581351)) (node (lf 131955422773392) (lf 8191102050933888303130) (lf 131955422773392) (lf 131955422773392)) (lf 1085498367919587504)) (node (node (lf 774704907278172292) (lf 9372026936926361485336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 15435874390) (lf 12819243183) (lf 12819243183)) (lf 121510733373595) (lf 3514795)) (node (node (lf 30238650343447) (lf 8486367059599694495788) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 9150621005030519259220) (lf 16711622809) (lf 16711622809)) (lf 1876069) (lf 3244363)) (node (node (lf 1564831) (lf 105565330604086) (lf 1564831) (lf 1564831)) (node (lf 125358554259588) (lf 972878683709308936) (lf 125358554259588) (lf 125358554259588)) (lf 131407546245323) (lf 3359103))) (node (node (node (lf 1597587) (lf 7822284261949826400280) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 1035933474257289280) (lf 12416491657) (lf 12416491657)) (node (lf 1531272257522515988) (lf 999900284157935664) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147479)) (node (node (lf 1695883) (lf 7822239228152575868956) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 136354475212896) (lf 12953460911) (lf 12953460911)) (lf 69825498701915) (lf 3211543)) (node (node (lf 48929945346057) (lf 954857684640301100) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956087) (lf 1144040757645852758) (lf 69823350956087) (lf 69823350956087)) (lf 61029942616103) (lf 3408215)) (node (node (lf 15101075613) (lf 125356540198966) (lf 15101075613) (lf 15101075613)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175177957) (lf 1080947482513244184))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 8855464081656258527296) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 972891881070067792) (lf 48934106488855) (lf 48934106488855)) (lf 206716307161192)) (node (node (lf 1187981) (lf 123155772080156) (lf 1187981) (lf 1187981)) (node (lf 12349374612) (lf 139654620758136) (lf 12349374612) (lf 12349374612)) (lf 9371954918371161129118) (lf 3260709)) (node (node (lf 12416393353) (lf 8855392013067104190508) (lf 12416393353) (lf 12416393353)) (node (lf 17114325151) (lf 9150639026026098540640) (lf 17114325151) (lf 17114325151)) (lf 135805726941383) (lf 3391845)) (node (node (lf 11208532131) (lf 1026920777310191670) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 909828289194442764) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203907735787) (lf 105562176667712))) (node (node (node (lf 1188963496839159814) (lf 1035911484024733720) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1062946280693907596) (lf 15704342604) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 136903762026649) (lf 1720444884563509310)) (node (node (lf 14161240211) (lf 7084369473998944649260) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685179542) (lf 1026937269984608340) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1859683) (lf 3359031)) (node (node (lf 14832345243) (lf 9150566939844758159404) (lf 14832345243) (lf 14832345243)) (node (lf 15235326147) (lf 828743704423596040) (lf 15235326147) (lf 15235326147)) (lf 132506789404901) (lf 3342703)) (node (node (lf 1351813) (lf 116561118134336) (lf 1351813) (lf 1351813)) (node (lf 13893198023) (lf 882806692101259286) (lf 13893198023) (lf 13893198023)) (lf 8855513644349823500462) (lf 16107233392)))) (node (node (node (node (lf 1106053) (lf 8043555118842196099096) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 954868679890862144) (lf 12416508069) (lf 12416508069)) (node (lf 5839167571) (lf 999900283486847014) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 385035) (lf 774704902915325980) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 17046683734) (lf 16040452267) (lf 16040452267)) (lf 999920078253801626) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 9371810775139363586092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622809) (lf 9372026969911710318676) (lf 16711622809) (lf 16711622809)) (lf 1603336999258325028) (lf 3457357)) (node (node (lf 14966579355) (lf 8043645207327418089526) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504384708614) (lf 7969876220142187741192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 131407411962059) (lf 3473791))) (node (node (node (lf 872488965) (lf 8412580072309605793816) (lf 872488965) (lf 872488965)) (node (lf 15637881009) (lf 1144019866924793920) (lf 15637881009) (lf 15637881009)) (node (lf 119311307530389) (lf 7969903263730184568880) (lf 119311307530389) (lf 119311307530389)) (lf 8523800631)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 16174686381) (lf 131956697071716) (lf 16174686381) (lf 16174686381)) (lf 69825364451415) (lf 3326231)) (node (node (lf 1261056275853246472) (lf 1026915279751970860) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11732696719070564040734) (lf 1144050653250650198) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 15101075601) (lf 136351656640566) (lf 15101075601) (lf 15101075601)) (node (lf 129207314768067) (lf 8191020978444014092300) (lf 129207314768067) (lf 129207314768067)) (lf 1957999) (lf 11543830572))) (node (node (node (lf 73735) (lf 1116976278525280280) (lf 73735) (lf 73735)) (node (lf 15771984035) (lf 8855491103254022799424) (lf 15771984035) (lf 15771984035)) (node (lf 1777753) (lf 1044953873154637912) (lf 1777753) (lf 1777753)) (lf 136904835801273)) (node (node (lf 14026940553) (lf 131951865233436) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 1035947767908483148) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690018385) (lf 3260711)) (node (node (lf 1269787) (lf 1008900880974135340) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 9371981942711529554020) (lf 106115691389105) (lf 106115691389105)) (lf 9076870068535266394310) (lf 3359079)) (node (node (lf 15235113123) (lf 8412697182392592056374) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1044936278015803404) (lf 6376005711) (lf 6376005711)) (lf 132507192058063) (lf 14228217940))) (node (node (node (lf 352267) (lf 1143997876692238360) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 14227783764) (lf 3288719403) (lf 3288719403)) (lf 1117015867454554264) (lf 140204243271902)) (node (node (lf 10268876947) (lf 819749695953223724) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 1117009263874195540) (lf 12416639129) (lf 12416639129)) (lf 6778806307) (lf 3350935)) (node (node (lf 14832345237) (lf 9150593961442522431532) (lf 14832345237) (lf 14832345237)) (node (lf 14161633475) (lf 8191029983444245594120) (lf 14161633475) (lf 14161633475)) (lf 16712016103) (lf 3482023)) (node (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 16040714439) (lf 999900282413105174) (lf 16040714439) (lf 16040714439)) (lf 1974385) (lf 17046790270)))) (node (node (node (node (lf 1597573) (lf 8633850929201975492632) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 8486457142587358347328) (lf 11879637129) (lf 11879637129)) (node (lf 14295916739) (lf 8781559997477323096102) (lf 14295916739) (lf 14295916739)) (lf 1666396739890462770)) (node (node (lf 647215) (lf 8486276978811053899804) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 14832853205) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 119858310889516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12752076954) (lf 1117012562409111638) (lf 12752076954) (lf 12752076954)) (lf 128108474179749) (lf 3342673)) (node (node (lf 12953313437) (lf 8855301946572114755638) (lf 12953313437) (lf 12953313437)) (node (lf 113263053914246) (lf 5682263784414951669772) (lf 113263053914246) (lf 113263053914246)) (lf 1071986469458690250) (lf 819738704125280280))) (node (node (node (lf 4630618117) (lf 9371810764144247308312) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230564) (lf 8855419045659984740416) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 121510330671253) (lf 909834889216999492) (lf 121510330671253) (lf 121510330671253)) (lf 16712130791)) (node (node (lf 1187857) (lf 8486367050803601473564) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 131956831289446) (lf 16174686353) (lf 16174686353)) (lf 123710025195679) (lf 3195163)) (node (node (lf 119307280507029) (lf 1116987273641558060) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114341567) (lf 9371972930014716657754) (lf 17114341567) (lf 17114341567)) (lf 135805726957799) (lf 3318163)) (node (node (lf 1008911880251736208) (lf 954863182332723254) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1053962173196812426) (lf 7231799293808627335180) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 69826572574823) (lf 1116987274648551468))) (node (node (node (lf 1122439) (lf 8412670144302153367576) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 9372026958916594040896) (lf 3288703019) (lf 3288703019)) (node (lf 66526963769431) (lf 7969885260326791331908) (lf 66526963769431) (lf 66526963769431)) (lf 1121531562716496056)) (node (node (lf 1204243) (lf 8634031075386093895708) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1117018059967332428) (lf 135802102669479) (lf 135802102669479)) (lf 193520556769360) (lf 3195179)) (node (node (lf 10537361555) (lf 1080958476085805100) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 9150666050922397696102) (lf 1597507) (lf 1597507)) (lf 9076870068535266164902) (lf 3359083)) (node (node (lf 1315106069726666786) (lf 9150611981338590085174) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 140203773485287) (lf 15301640199))) (node (node (node (lf 1400971) (lf 9150593950447406153752) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (lf 1794139) (lf 1148553160883421374)) (node (node (lf 117108525703317) (lf 8633895976193365557292) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 9150566961834990714964) (lf 12416639129) (lf 12416639129)) (lf 15369789635) (lf 3162439)) (node (node (lf 2080595991) (lf 9371972904725949218860) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 7969741112153366380552) (lf 55531042086981) (lf 55531042086981)) (lf 1117024664621465828) (lf 3408249)) (node (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192781) (lf 7969876227838769135638) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665) (lf 1026940570868416602))))))
set_option maxRecDepth 524288 in
private def p26163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c6b94d1b81c6016468d4cd580fe335264bc065192d329606d8ca4877302041dc408f80f6023a046c07b0119321e0318c86877702041dd43bf81020efa109c0630425096603f8258823f018408f412780c2049a044c07b01110486030812098ef01f463b416980fa05a21d1c06507450e9603283a4827b04f469e4cdb8c7e336a659c3711965367e0248ca898e7018c6394d9d827a365a6cdc061031a050c08f4d998a1200ca6cbc0e5024701840914d4f831a04960308124811701ec0454d2980c206340a0811e8dbf34a436f4cad8302016c1698d4e819b139465640438086017c06643a1804200bc1d04d958c0e364e275841089cf139c3324d918322138c0dd4d8f89c606f21d3c065074d363606d84108de71ac43794d0789c6064426846f5997a134236cc73f0de91b56142805b03020cd436a8d068d8b1b1436c4337850a060468383370dab1b543bd86f29b17188c33d4d8989622552388c6f70e211af63c486bc9b0f039c0194d01831a02f2050c0a10bfa3402100c05b0401361606a807180be01c2353c6a70141360e06e83e90179360606e8d7f87d602f26bec2b1017935ee03b8d369af31bfc3494d778d7e1c026bac2ff05d535561b28d548da31b440504d7384fe341a6b8c7010e1b1e2c3864d6d80fe0a2c05e43bd81020ef2350c05701421a843c4869300d600146844d2381b206ea381c0a11a46045a352c0a10d421a943c4877b0d261c0c6b68392878302041e04d6f80c60a3405e4d6b830201d46b54d6d800e01aa68ac2d31a2935ae0718d6985a634da6b3c3550551359634b86e09ac7031c1ed86889ac30f4c02b83650729357e02b83949abb031c1f085330d11356e38c84029a1f343c05046ab8d5602826acc669066d355e05086a10f121a4c0354d558b060ec2344c0570d11354e35080a09a0334041544d099a120802033c05700cd01be02b806e80cf00ec0334d5180ae1dd2695c057007a01a268ac0571a561cfc36c81ff001e001468a4d2b80ae1a6c35a8d2a8da31b4410246e38e7e1b8a0cdc0610336048237ec77b0df934f60728d3c8e131bdc38446c58e7e1b12351c6a30141345e0508d1702b1328e050840519461a826a7c0e30229353620d84ad0909092603b82488297052c1ae4cf9883211a467c468f8d1e1ca26a5c41309b53526315864e9a8f1e4c39bc78d0e6d1e063c187808d531aa405047238f1a1c8a6a2c21505d5350e31a84b10cdd35062b38c8e8f1f1e443c78cf49a7f0fb405e4d3d80c2066416d811e8dbb1e2436e4d3b839a14d41034d398ef61b5234bc77b0d2d34de02c80a11a460462697c6df1a520a9a34fc78b0d3d340e68182a69a4331f43a64d1d8f161b7a368cd210da91a2e02d8d2e8d071b4436c86830d161a4c3838d1c9a6b1a94050468981421a8435286830d121a4c3818d1d9a3a01aa699c77b0e0534c636c873f0e0d34be0e682009a5b0d94228839a997702f40138120808b011465d4d2b80ce000c08a4d298f161b9a693c0811a4b0f9c05e4d1f9a3e0282358c77b0d61348e3588d218ef61a9268fc6a7196e0452375c68b0dd5347600383948d5b1e24356477580ce02843ba86928d871dac3614d119a221b4268dc17f022934663c486d08d7f1e2c35f46ff8f121bfa68bc6bf0f161a8a687cd0f0d511ace359876b0dad345608a80671a271ab4688c7890d25343e0ff8d0d8d161b62685c7930ec31e343b04d098db2028434586a89a0f07340ff4d05854a340e0508d018dca1dd63c486a08d1b1a343ba40cd819a01c267fc62b0cda31fc3264cfd83e23302641c62b190533ee2ea867899f310bc67bc7290ca21a3e34787868d231a443c74cf58c5619ba348c6910efa1942679c64105fa1972678c57d0cb533be315865099db118426d4ceb8c6e19ba674c0fd061d1bbe3c886ee861f0c3c1644ce78616339608182c885af044c16b4ce386261972392c7830e49338631e86788d731a3c35c4cdf8e421cd63c8873499bb1cd43c8877c99b715cc32c472d8e420b063c8872c85670b0415980bc99b318ec2308cd78226115266ac29304b1334e3268cd189b2104e3c087830e8d102e20580ab0825333e31b832f05a9333620b842c9997006c017838899930c741908cc780fe074414a8258998b0cfc18e4ca186e23282661c08107de0dc41e04cc1860a0b1a65fc6d10f121b9265ec0ab017206ea1cfc065073d32ee02f80d5029201c265cc705196f1dac359453b874214ec2a28626996b02bc05a803283a7074c3134cb380ca0fbc1cf4cb18c7a1322657c3f9017932b61f58cab8322132a32fc63f0cbd32a606a805f02a201c20e1c0e5021506f60e180a70379329e31e865c994b13941f5841099471e2438c4ca181020fbc1dc44e989d2199264fc1f10a513266040836b193132761f484cd80ca0da41d044c9899a02e42644c9b80be035c0384c9987ce0ee264bc3e9073d32560fb81e90065324e318846b0ca132461d58588991f193c28a8c8d8efe1d3e3c6874e991708441774c8987561222643c55318e53216315855d0ac2158c2db8c838c9e32063368c7f8efa31f63c8878e98f718bc231865098f311c432e4c7781de05a2511c6310ca1253e5118323129d244e19283271225230e4618323114531d620f8421006531ce0ea8293042531c6256841b090531be4f8845f13e9) (q (ReplayFast.packedGroup 6 0x3ba631381d7064139ae39b8e6a9dcf01dc13b86a89ae30f6c1b2839b1ae20ec2340c05b038e1a02772c3df06ca14d41cd4ee380f20f743a54ee1850a062469a4edf838e077276ec3071db704041674ed98c6619b276bc0d91dab063c05e4ed381b2064405e4ed187ee0e92525c56b157d25e6525832312f13b3e2b48567156d3b3652a8ecb86462602764ca5d1d8f0c8c4c4478f8f1e1df2762c9851d870c8c52c4ec18832121275fc9ff1d7b0c8c4954ebb93ee3ae619189229d6f15ac75ac5191d6732343274eb186462982757ce9d14813ab619189709d572544754c32314493a9e27985169d4b3a1c05e807d06413a8e3e9837f0fc13a861e283c317593a7e510832312993a76191896e9d37385c2c34e998c061a343c24e978efe1c8c2174e95976a04bc5ce4e9381b6033c5d94e9184ba0922747c5831a5d3a362a982129d1713942064e898b061722743c07f052a02f2070c0e101c62e7a342c6850d291c0e02c87029acb35941244e8580aa00ca741c6470c4d1b7e13b82a50dbe0922125c277039209741254e8187c614b41ca4e7f8bfa0aa273ec19301d6049a1c7c3ef071d39ee32082f90cb939e62c38e778656091c18d4e758e7a1e6439d875d0b76161430b866a9ce705dc3324e7186720c6a737c4590962399c736c7231cd71d1426d4e6989e21452733c41708b210ba3abc5370eae1d32731c4171cc5399626d87490f31398e22c8d43085e1c943ca4e61861a0b2272fc3130cc1397607e82c89cb707ac1634e5981fa0c2c1644e09894e382272bc4a30cc9395625184409ca718ac67c4e518b7619b2727c32b1a85393614a83509c9710742204e498b52199218ac3150cb90e3e1b883a6870f0e1c00f838e9c8f0dac1c44e45893e10742214e438e461d3c289861b0859390620b8723085938fe20e84469c7b07d41664e3b8eba162a1b6c6250a46148402a836d071138e612883209c6f12ac24a4e3589fa167a719c4a11c5d38c63a284d89c5f058c24a4487895e121a716c7870ca11c6e365871a9c571d143a387230f0210bc30c86509c53140427f80329c4f107424945dd8bba176c0d6c1ad034202f2712c1070599388e0f882c69c4309442d04e1f84a20c6a70ec2971c37074412c4e1980f201dc7054e178f021d8a70ac6730639384e6a68e118e72383e3c086509c1b0fac20480bc9c1713cc2c54e09820e110a703c4190911381602d87071a66343469a800b0401380e03c83df0e95380603d80cf0179013e027808a8d3f1a7c3804bcb819203040638bca9bff0d946fec3951af201aa6bfc19101b635fa6fdc05908a21dac65c81189bf300f46fbc0c700d537d6281859e9a5303ac6944df38a0617c26f8c5f90a5a171a69dc0c704fe073469d4085818a00fc1e480849b7716ac6dd4d2f84ba07246974def8d2601aa687c07500b60a140c08d0e9bdb113408c42e182460b8464b4d9983320482304c6090821142e2858d989bd711fc26545498a92153c3134de98a560e926f2c1cd04fe09343708d391bc9379e025808a9bcb0b4c69e4de3894e1992170c2e106eb0dd41b986269a2f01dc1408d169bc334441004cad85a632b435981fe9bbf34b41c44ddd9a2207fa6edc061033202f26ecc4e50381360e13f8d829baf050c0dc4dd589fa14826e9c5a91ba3173c2d14d0180c234026e7c18102b1373619e80bc9b970a3c0ce8d80995f06746574dc986c20e4a6e3c5d10179371637b86da9b8704846e0c02f073d36ce1fc8db29b7f09e429785fb0b8d32be14e8cae9b7b0fd41d24dbb89fa16926dcc5030ab936de1b48db587ea0e7a6d9c6751b4d36c60a181248c17182c3324daf86d20e7a6d6c031071536ae00383929b53114408c4d5b8e96356a6d3c29d0be5369607c81e30065360e0e68d829a77098401b8d3a9b4719d42694da18d2e01aa6c1c6dd049935ae02380709ac70a741fb80bc9a5f09dc697824a9abf19d42684d5d8cea0a741a84d5586d20e2a6a9c0d3011934ee1258d6500d134c606d81ba9a5b0dbc1b686269a1301a46898d1a92271b3437048c38e9213623c8c0db08191e363698d1d04991e2e10287899a620e523c1c05b1a111b4602d86d08a77019429d477b80f2358a3bcc2791ab91a0e02e8682866f016c19b477780f235523b7c2851ad51db602e8d3a8ed70f74696476780ca360a3b2c3d51abd01ae02b806a80db015c036406980ae01a20acc07502b107fe02d81fe810b01cc042424b80ee092a0adc07502b50e5e02e8396872b01741ca43af80f20eba1c9c05d07250e6e02e839a873301741cc420380b6080a103c05b040d081602d82048233016408c411780b2045a08ac05902290eb603c83ac87970ffc1e5424d80ee09321d8c07907611d7e48988c28e631e0c39847518f061d4238ac78d0e2900563bd80148d9b1dec366474b8f12354a340c7890d011c2e3c487668df31e2438546bb8df21aea3a4c74b0e911cf63a5873c8e671d2c39947298e961ca23aec7770ec91d663bb87588e2f1ddc38b47538eee1d4a30fc7910c3d1d6e3c8875e8eaf1e443ab46f78dee1dba3a0c6f70eb91cfe37b87408e3f1bdc38f46fb8e7e1db2378c73f0eb50ca63b583288d0b1e2c34246cb8f161bea343c78b0d95187e3bc861e86531bc419440158d0e0052342c68500291a0634080149ae7060414083349a7b) (ReplayFast.packedGroup 6 0x15ac46b4fcb88ca2b1a7e4c77f0c993f1e22c89f09f8b18f433d4fc388ca116454a4fc188b221127dfc31708e93ef622f8858837f062c0df4fbb8eba3c327dcc2970be11c3e064870e9b4b07bc6d242e1828e0b8268bc1811a2d3ede07282c8870315941c04f258ace3c921d6c3630759030e03980c29cff032c73f4ee180b63b826fdc1871bf537c61f18df0995b0a1465644018b5a100273ac5bb1ce93ed60c18f369bdb061c6f64edf80763b7a525c56714953b5e1478ed68eef0f6c3bb476d85061db23b5c05d0ed53e9e2508fa69f0b127c7c244cf832e133a09cc18d02713ece2b28e689d1b0a6c7464fb1865e33aa6aec19d1ab938d62d58e349f5f03f478d4e2f877a0eec1bb8e2e9f5b08d411d86129f57198c33b867d0c460c6424a4fa98a6a1a0a7d3c163092d3e960b183209f4702a4055825900620eea7d0c29701793e7e1ff84d88d1f1a3c63d4f8582c63e127cec5770f3d3e6e30b858a9e730d0c79c4e179c2e19427ccc4fd0b56148a1cbc361072d305e1f982970b3617ba341cc170d053cbe0e68f2e9f2f0dfc7534f958946110a31cc6390c5e18d45b04f939f222b0c2dc8ac89f2316fc2dd8abc9f1f21442b4884a9f1b0c841348cc89f1715942b58ac09d9f2ae47678ab29f13071c14281fe9f0f225c44e837f11313e1620e84949f07189c6968f818a0e00ca66ac1d519a90e0e02085110705133e1f88491099d3dfe2528f5c9947328c50d845b1491328e22c845f14491d5e0cc83508bdb073c10945eb8bd602ec2f6440184a209b21c0c4f11cd216fc3ab40c584f6032c2ff8ca2807f0f2401f80c507aa0d847bf8dc90e0234cc365871d0702119c2004f7f879200fc062845d08c20e0438d84009efb1174230846316093c9631684f11e4a193a6d0c5351b413de620c842c9dcf3de43c346918d2219aa6f5c4e11bd51b8e12486e31dcd3dee21386269ef31d2426f4f77830e3dd622881169ee70c8c1534f7184620b32716c62f08a61ccc71640698d2601a23d4c4eb0f513dbe3c286529edb071c0ff4f6b8d1e194a7b4c5bf065e3b627b3c62f0ca13d96347842c9ec707343c1468b84fe1a2a7b0c78f1a913d7e34386e69ebb16c433246598c7a19627adc16306393d66012801707113d5e347864c9eab13ec2914f498e1a1b4a2afc2851a29156e2af86210ab53c4e006839a9e1318ac3354dfd838e3d1a62dc025002e16bc1c54c3d8c863d5232bc49f0cc9137626e8656982f004c0028dfc8caf195c05a80b301620c343cf8f1306a21fd43e087c7065e134461e479f8c7a196a32bc31309ba196c31f86570fce1e7c0318c5b182d137626e87dd0fa60ffc2be87ee9be7041c1644c5b8a66316a17ec64105fa196a623c0670d2607f43a54657816a02c432b44dd89ba0c4c6234cf18aba37cc2af4c4789ba02c405283170381137626e8cf100c2019462a8c4717ee113c3ec4cf1816a02c432e86578c7a134226eccf10cae1372461c2070d66046232bc0b50162134226ec4dd025202c40528657016a02942068c508f53029405a840c8caf0c4c0e044dd89ba195c67880b50162018c2688c1709ba33c43d480b1016a134432b806518a23c24623853518b91ea626e865719e202d405884d1016a029462884110ae61f9a26ec4dd0f4f0534187479f80ca311a26eccf108ae1ea43d8830d1e261e7c3d284dd0656230a26ec7a90162029418e8157037613740b187450f4e1cdc6a648c399d6230c3cc4f138c82196a678ccf10c7a3d2432b8f131ea53d5603280630baa157a7a9c0b1014a07027a8c4a10cc91cb6396842c9e9318f432d8cf1016a02c405280610afa10445f987a103823d247a7c7d902261f027a6c1f5058d33c6237831719e13d2e032806309f61572678c0b50c7a029401280170cb633c42088f4b0af60e327a5cc410faa15ec7514cf18c7a33c2784c0b5014a3c227a4c06300c20d0c1744f4784f21e0a341c68304013d1631281d89e87071c6d0c28704011c3e20086fd9b421c721d6c3d307860eb41c086fd0e1d3d061fb83a69e7f140c2d34f3d815602a433a85f49e770dac1dc4f398c8a19e2061c27d018634d279bc48102b535660c482891ab1038e0bf80e302313cd602c81870d513cce1bc8626827304e40904f3189223282797c27f040d3cb6029838a9e57061408c4f2987e6165c1bc83ba9e4f009400b838a9977018465d4f258efe1d3c2894f238baa3c8632186769e3f18b43264f1d89e6144a78dc2f705913c6632283430cf53c5e0c78e869ceb12bc73a861b0c321614685866a9ceb12bc73a8f0e9e2b18ac326442b8c3610ac28b4f138626196a723c5230a4201547234f1181f60b32787c4af09053c362dc84f90b093c061ae829f0c051dce3a887729bc301ec03f85b303ea09c267dc1eb059d2ff66f0806a815f02bc056808100fe188431f863d1e012f0e3218cfa977f2ff45e183c3177d2ff61e283c717f93c2e31f865a9e13181c2084dd18b523742783c72908593c161d58c709e070b0466c4f018b4a169c2d485f29dff16dc3364efd86fa149277cc49d1df13bee27985149df3020403e84bd092d3bde3188cf89deb0eac2414ef388ce3bc620c842e85af18ec16b4eef882e11742174eed883a126229cc5390c4d09be2d8826e9bff0f6c6ff4dd1810201fc6e84eeb895e12120ebc1d70c4d))) (q (ReplayFast.packedGroup 6 0x44842d7836d1f9644a420c8c6b0e421cd4775910c98d707dc866842d06fa14843f690ba86db441c864857b21ee44840ab910d0b5e12bc77587390e7a1e043cc905d06da31ac5398a6d08ca288c74189a498d712bc1d58e0709f6391c7e184c908e631aa703ce071581448687b815722424494894ca3d224f0c8c4b55125a21a3f2c2578eeb0e6e1d1426c8ed914dd4486890910692db28fc191896ca2434484886512386462502890d1010756445a880ce751c0e2b2a2bdc57b2201447e18482c70592332428e911d82e6199288dc31d19920b1c17c90f2925f24bc1918a02a233281c882c323126544068809105222f246419189eca20b44048829108a22b251c889c323143544464b283231471443e523832312e944264fa83231241441686490f702be4334884910f15022a1c3ea83ab095e39d48358a8314fe18fc882510fa202432487b8157221233a4886910f124e0c8c4fd510f895e436439b87451f82136a886ca01064624b2860d0cd00664304059906ca21728641918944a213440488341f7820a07dc1665107923e0c8c4f95105a12e16bc0b9836d059a189c27f8c94a20728a41918954a20343241848ce908ea198287fc7390e4a3de287ec459152543ee1ff8a82a1f312b466c50f7a1aa41ec664801d00620e2429250f586ea1572879c18f1c9b0c84726831ca1e30a8c30150efa1aa1492876c0ab09a143ae2dd86370cd543a61f883ba9fc30c8418e82951fc1439e1238586a1cb12ac26c50e38756322439c873b1c1e1d747cd50e189f61492813c5af204d098e1e782630b15437e3188cf6a1bb12ac7914cf799ee3de2668ccd10ca1436e86a8cc920f6149c00e8663019d434e56e90d3167632245a740cf82f6033c04650d9883232227f0cfe104b2435e00e80310711176e2ed84ca9d0713ec7414eeb88323baa85dc50109fe42ea7b5c46508d2211a74dce9b0c9d10c67b58430a1ab140483d50d39676106458250d18a6a3d1a7f8d0d11f863fc45424f7da1a23f0c85e88671efa2bda868ca7b21a22aba860d0c12175434622d8a8aa19f0e7c2ad50cd80fa00a483d49e38c5618c431689e2a1973ff419c815d02420ba2864c107218f07c416650c589f216e42c350c387e21342860c0b304b142fe0ab8cc8a15f05b418e5007a00e42ba18fc07d00fe0c7a85ec46b08be211285dc0332173057c83d50a99fde057c85450b7908e118c54550a99fde42a40ae8120a16b01f403d817aa1671944858c6310c5e2652857c17b019e07020cbc197212942b631e90a4a1570a5c33c50a98696191483e82f0a14f132c1fc8678a14b0cfc33d50a386d60eea850c4ad1c6231c276cc3ff158939e627c85c11cf23b6284fc4b11451427674c8d48a13715742ac909987ee0e7a84bc5af0cc942560ce831c8607190418d831d19aa05740af8302a12715dc785465f8aee197a848c34b06353e0e3218f82a11f1ce43988cd8877f0dac1df508d8e621ce2845cac50ad62ad2844c16d02d1421e63e8e4ea02312bc808430385e20bac1818120a10b0cbc6a15083843e156a840c9d914820cbc5a34b25896e12bc592507f895e41da83eccd5063541ee190831d20f30a5412c50779a96194283acc8d0c993cb624f841d088239141b58f2ca0e7115c2215071893e107402a8051088d40ce7fb8cf49a1717048198d0b1db141be32086269fc33f8412c506d86a20c6a759ceb31e3941ae8198d0b20b941a678e8f079e0e1d52833c3f3077941962ba8556a0c70dfc5374fe18a023f82830c15720bf091c190505d8b8218cc335505b86fe390a818c2112061416612c831aa0af020c5ea505588a22eda7d5c6631f4a38bc1f98faaa0a7091c70550518de21c1a814d0290ea9413e258866a9b1705941a78d8b09293506278862d1a8141363bf902ca0970af41ae504988ca233a823c64705dd411615f80bca0870af430850418ae6196a81fc297063540f639586bb026535f615f8d7c860319042be83010cb540ee31e8676a04318b48105039809a023a81bc45719b53cce1bb8f32a06b196c2b98ab2a06713e42e085849dff158c77f860ca063191c175502f89de189a816c5671e3d40ae069808aa0531ca421a450d86f21432813c4fb0ade148a812c49d0cc93fae1f38feaa04719443bf874f0e4610ac21650218ace193a80fc34b0c8a19ea80ec37f1999406e1b883ef077540665218c71146d405e1f384eca02b18bc31889d4a02702e41a8441389b6104c3264d8781021104221836b1b0d40462588b1aa01f15ac5634e318e6e38c2806c465154d385e2798e170b15402e31b832f0cd940262b18f1ca00f063c18e50058e521d52801c6430ac138463168e171e19381e31584651c22381a7ebcfd70f294006176819301d605a27ffc56b0c053ff619c831c9ff70fcc2f84ff98efe194a7fbc32b02ae0c727fac34905d93fce2dd85c1157d2bae25784b115d53f062338fc09fe3117c53b4e0788323c3a66ec4191e1e18ac66e4cdf8832381c66f842c9fdf0d2c18e4fed8196356a71dce3b090d337666e864e9c7713cc71d873a9fd70fcc3084fe999ee10d27f3c46508693f963c786509fc733dc7334fe183a2149a7c8cf9115893f7e2b885229fbb16ec67f4fdb8eba1e5c3364fd998fe288a7ebc7811a913f560da84789fa716fc76c4fd18af2148a7e7c8d91f9b) (q (ReplayFast.packedGroup 6 0x4f461c4d5382c6401a61cc30d18721e7a66fc3ab06fe3de466f872702ae1d7482983209903129c0838449059a0154696838a98730c342be82c7059216d488e8cc8986f0c343cf4c3392862f1625684da94c3264c4178a17083629820ebd07b064200b40eb4b8593222814530c4ad211e35323a6c7350e99075e018842703ad1d561bf8f970eaa1ca42168417220528ce1bf906891f728b487c899a875b0c34163426586123f0a09ec26514c204f41d690c904ca058c4a38cc522250eb61d6826502c6332416680fd027a432438aca7708c2210a1d6c26514c209940b18cc9059a03f41638cc521b643242508477212e0c74190829520f600c401181f7219a04f423f8a5f146613146bf823b046e0eec1c483ad13de253c151891a875b2e146198c37187200f41d6413d84ca058c66482cd01fa04f438a887195161174423471584ca058c86a831d14c20c8466482cd01fa331452f86730c4e10542558fef01e604f44fa842f0e420b04191881911f6255c089863b08a904f6132816319920b3407e813d14c21c54233845910e129860b18cc9059a03f41638321063a0d6452f909521da070252fc4a1092e38bc7d1880d8172070238ad0c904ca058c38a8cc9059a03cc18e813d21aa203451985631fc2268425586730c4e105421787290e461e1c3a2865309b23b645724a3382c6432487b480d82c6332416680f3101925b652b83ff141d24be23a865c827b24bc132816321aa332416680f301fa04f45198fc112d928ce09e835304ca058c66482cd01e60c74195892f2236260c191813c92db058c7f7880d0646240c4b08823022640f4733480d894218f43138665082a268421784ab1cd904f6132816319920b3407e892f101a331409e890b88ce1164418480d82c6332416680f3063a0b1c19583592236099e4b68a60827b09940b18cc9059a03f407984a11fde331409e880d11de242c31d8113082e399c332872113420b042558454827b09940b190c90e2a0c7466482c7059a04f407e81f7125e436c13349a18942058c7d5849684cf058c6628fef1342284c41e8a5d146a11dc1ff811317c6301c1338d531789262e1918983931a398c4b0496d9cc628d2497c26502c643548648465063a332419582cd01e638ac38a892f0646260c4b6898b1cc6257a4b6c96d1282267e1ff84de930711947f789830a4a0df47f387290f0e288c328862f11ed260e23285630ca61dfc3918e67123924be864826502c63324163831d06b224ba4b6c62b0b7624f66408650925f058c66482cd01e61c54497831d065624f452f8e63146524f618e832b21ee11942b186531fba1e1450a868d07fe18042b88f92925f119471581631fde3314859877f0e46399c2178a05146610541ff90e51c6520ee518832312b91f363178e1284cb09940b9d09721921c540b990c68797436439c87810796288c123909111f50f3619f831b079a096238ac5af1fc10db62db84ab2075099667e826521924454132911106da09940f882c7059a0bd418580f30e2a0c8c47d8ef710311c564cc8ef71069099667e8264879b02ec14b913087971064871426586da432413283cd1d3e0f2c38a81f1058e0b3417a830b01e623fc77b881e8e2b0c8c0f882c7059a0bd418580f3133a3bdc41c43cd93060c8c52b426586da432441d826522160f2e88c846507fe07c416680f31c56137a132c83b06da4324132892f03ee433486483ab07fe07c416382f506160f2c19188f5102611ac7738c9287971f344c9882f217611ac6498e110efe287c38a85711dfa0f2a132c83b06da09941e681f1058e0b3417a830b01e623cc77b8810879b119420c83ab03e20b34079842f0e4e1c8439487170e6a1e1c1e590d90ca60df40ab856321dd09961b68465083209940f882c7059a0bd418580f3085e0c8c3948991105a1e1c649426586da119420c883b07560ffc0f882cd01e610bc39387290e2e1d743c383cd0ca209947cd483b92da43244a7883b127a0c8c508483b86da119441d899f104207c416382cd05ea03cc77b8900933f03f47d782cd2142240241dc36d107607c416382cd05ea03cc67c83230c62267a41dc36d08ca0c8c41d80fd1f5e0b344cf90a1999218c40ab8e0f0e7243621b6c36d219242848998cc5067e447c0ab831b16a22d3c59d8add21a6091c1d5873b0eba324478685b7225a2d2a899d0a121b615ba850ccfd214144c6265867ca143428486d8eaea143428467e90db1d89428667e90a0a25b190c33c511fa23e0c243cf50a1a192428489690db12a144b685090c921b63aa2850d0a1225a44c472c8822a26333a4407512da142436c1918e5910794286896846721b644bc49f83ab07fe42844b0512f864627fa896d0db1d9144ae31880f319f14496079912185ea0b22718ce31090544061838e5ca1b70c34711505d83e214921b6ccfd06d93f2e191894a9d073fdc7754977895e18ac2328e0f0e721e548198eea8af70cac18e436d86da44222b7c977064629221b6d0c91c0e0db42b1857b0ade44a45648fcb1d061dfc78a8ac68adf441c1b6857b0ade44327e1ccc9058d3a0e20c87230e6e10b42178eeb06fa03cc0ab90da9c8f24fc66ec323142515be88b84af0ac60eac8808cdd20d615bc560436da1920db4703495392a60c8c5134e0793de31ae191891a86db43242bd90f702ae) (ReplayFast.packedGroup 6 0x33240ab83cb08b60c8c4ab43cb864625d41e5893490170c8c40c89748e67291c5158ca310491cc63bf872f8e9e1c8c77d872f085d10ae88a81d78862099440581d71f5e03f416681db1992055c215873108ca257c39987cd13a6337c4dd47318e6220cc22c8a1a906720cc56a8cdf166520ce2568ec106fe0c8c49f473196822c7c56c84590ea910ae3988465216628243bf86310e9e1c8c4d0842b085a0dfc50387cd14091cc65208a3514b2284c6518cde83af42a4419873108ca075c0ab895f0e661f344e98829210e26ea398ce9d0832242c2338965095a136c3a383230e623364481496595aa421c599490b90ae222443a845919bd20ce485846503ae055c50488330f9a281466f8a30906711945148833140e105c649837f1ec9202e2188e5904ca42a44b2880b146d28e62358fbc946f0c8c4a84965944a285c50c882f1326106c2568c9319b20b043be495f88ca18c44d080f3059a076c811837f220a1f34498c3231261075e0eb8cc90c520b3407989a09017257c40589649217290452c890b1425286e1918960942318ec089903a9413265c3e68994928f18ec4a349a38646240a4d0c4650ca21dfc3918e67085e106488149739cce3bcc58f480b88d6324c3c38749064630cc4a24455942e0c8c4a14431a19a099409e8163063a33241908fef20f60d3c1a682c7059a008c07980fd12b610544058cd50942297c2628d7f1aba199474385b5057e3eb412085631fe229ec22a8431155d202e4ad841504ca058c7f78cc9058e0b3407e80f320f6008c1908cd5063a0d341a784a1219a268c33289a1095613146bf8d5d1d0e3eb415f82410ac63fc44058973085e1ca43c38653137a28cc4f3480b901639b4217480b93de257c40587810e62324c66c8af69347128409e899d8b6a19924b9c99312cb0c8c47a481f8646207a4b1c82f12bf0c8c409495b82c60c7477486731c65255631f9040928f044c181457386fe29c222ac37f14d10c0e22a848484cb15cc181813d04ca24be4b98323148909962b982650606443a47dd07d05d520fe191896484cb15cc1324489a0c2122241ac02d217109967308ce904ca0c0c41a83231033259449a8819128d20d641a8a1a9033255c40c845d19bd20d6515882508ba20d2412ca3919be2822410cce9125d2076186865c84cb058c132908c903739f4091802d20f5202e3a384da8cdf0c4c849463788b24072181c3030ae70c2413284d982da0b22181c13d211a0c0c7f08e1119d213642b9832312fe24dc4bd895b103515ce5268a53145a293c50588370756404420d866f20d623ec32082f920690c0e26c8e110c6e0c0c6748825095e255441f8323102a207c410841b07563c3c835873d103a1e6431f85731f62196c17c880a907f12bc191895b12ba106c337846119b2136c41f88fe92b712bc1d5906b12c63ec44b6895f11ee256c32082f9208125b62308e6b18e1258e3c987990e6e1d2463884db12be40dc4ad495599d22554191881092ab12bc1918931083619bc2308cd909b623cc41fd0d50e852096891883f0646209241fc83f095a118426d83230e8a261c39b8f04907f0c8c4b1482d88ce136a40bc4351f2e1cbe079872d83b60b32181c63719d238448468ead0e5a1cbc399864106060be41a482c7059203e4090873b85de086c32d4733864623e2397cfb10f320c8c881874919da205a396c4b1220518de3968ce909b24234708883f095e18dc52b8a311072106c3378cd906022672337c635095e1cbc39987370f3235347fb866e8c6f1cb4708908d107e12bc67484d909e620b41d5906b121618dc4c7864106060be41a482c901f2041c0908c8b143d18de257906b19d24234168863712aa129c083900702ae121c39d873d0eba1e642c58e770cdd242e4858cde92ab298450f81570c7e075a416cce9105a28444aa830113212556502841b095e0b4466c8b850e66055c3cc8e4f063920fe6748a15146e296c41f90bb0756106c256810720320b2439c82f90e6233644d1472da11a13647088a07147e0c044cb8a43213e33a44198a2908c2398450c841706fe1cb466c44d99c2242344b68ce9211a38447188955095e0c8c732893b12ba207c1ff84d91a85399625785bb1cea0eac408893108c218d4732495586462552718cead064625044c389631c62209285dca151486296c41f8a27210f119c66f496d99d242fc84f90c3217633a42fb8a31107225b486384d988c213640ab8743210e0c7285dcce91cea0eac50290c7061a42ea85fca15146e290c52d883f1c630ffc20d83ab095a118471850bba17e0b1a1d6c1db075936263a78ea69a8718d46a6873d0f323ec46a1866b065616ec18188fe92ab362440b8955217625aa86ad0870605431e31a841b1a9a1ce439e87310f32350c335832b0b760c0c4ce8cd91071430e84f8a29147a20cc85dc63508c216ec732ce650cd536262578d88a13f12bc84f4fdb9fb642862798586a11b3844674908c9dd33ba483d508f8942058c7198499212a430a846c1630642332452f82c7212a0be47264e61820e3982829c323129124be31e830d125d29865308a18a07b33841fc8fc4a07712b46a68455a11a11527f0ca3b0646259a7eeca2d064625627e1c563186d3b0687f8ec09f3715f432c4eed894e058c7764efd862e1e7a773c41720d138ae191897a9c23)))) (q (q (ReplayFast.packedGroup 6 0x2a9c39288030e4a21ec0eb87d1099204f4218826711121c94132910110f211dc40d88192022302441b8ceb0f2a1e043fd8c9312ee217a41bc32b05a60c6c66a8c2290332ca459f8883095a352c63d47d182c620dc392c7250fa11ffe08391208fa31f441338431027a1ffc40c8fe1064625244bb897e8e4b1c941338431027a041c1668cc902ae21aa444d00d08be2bba43cc9c513ae25dc4f04819943a294c4bb8a3a8fff1f441338431027a3f743ff845f12920f344bf47ff886204f47ee832308be28741e68a528ff7275c64988788fa3433440c81d7094e099c2188265027a041c16482cd1992055c3ff87c30ff61f423ffc10705920b3425387ff0fa121ae7f087c31fb920660eb841d12b5099e2188265027a099c08382c912fa0c8c1828a50900b14147c044318e8610c226cc4d9058d10c621891088f9f12dc3e74803820e121a400c4190f9f1dfc3be873718fa40cc24247cd8c563f923e2c8190a291eee17d904a8e67117c23289428e4b058c18e841d1f0a423c3398ee888631eec133872508621d0c39947bb820e0b2418287ba8f7f078c0f782f521811eee72c810705920b3466481570f7e1f1425390cd04ca0bd43dd47c388be1f323ddc7c303de078c40087cd0f7622223e1c1ef03c620043e787cd0f862222400c45708be11ac22187a518e91f3e318865106461dfc39b8d4d0f9e22223e2ce590f7e041c1668cc902c60b2443582f5020e0b3466481630592129c866826503c607bc11887c50c62200440188889003041c328877f0e9e0b34664816302ba076c2538835219a0f2c75385670ad60df4223841f18ea43044028c3d10011f163e287d090d7117c235886a8f7f041c16483050f7d1f4618588888f7f041c16682c9094e4334132830b0fa21efc44447d1820e0b2418582cd04ca129c866888906461f42444c1ef03c631d441fc47b08851d460f181ef00651cce23283cd12ee441a1e6c62b02c60c74664832b059a03cc328877f0efa1c8c63e842f079a33d2218c7431d3e1d44133872508623ebc399846b12c51cce31587330796202e0ed89028e6718ac2b38733064641fc4a247339f5e20d450f864705ea084447d82ef06920482218c73308d610c41918e5910251cce88584af0e66242447a8fd91f611cce8858733095e0c8c6a5880a8ea3099c39281d7107e3a7c0b18cc9059a03f41638321048e18ac3a8909505ea39323a8c4a102c6125c51c83a91c2d1c963a187248e9b076c660474399820c1426cc4d919911c960eb910c8adf0d4414e82990ab510ae0b1890a84cf04f4132826716122d240eb8b5b085629442b78b3d095e440443d888113be119c3a8874309b515be1338265027a10ac41f8a5088570c8c4be4267885609941338b4f0ade20fc66081db1992055c56e90d30e9a3e5a2b7c2650ade099e133872510f7440441a89568e4b10ac133883f2202075c13288910e4a2d044f388890ea21c844b74751895e31f439a8e8319d51c9613281d70856099c41f8891220221ec66081db1992055c77587390ea21c947cb885712df3bcc079848690f709940eb842b04ce20fc44889d9090e440443d80f312e62c7c39084b1082e3c0a4b2c37f20523e5a448cb65168e4404448908715d1121e18282c884cf10ac13281d7090e3ebc1338985104625944b79087127d25967d7826502c6128418e9007065603cc4c1426784ca099c758832304ca29047d7883d08ce12bc48581571cd63baa485ccc912070bd416342679f5e09940b184a1063a401c19580f30646099a243c42b03ae09942438965131a25bc48a8903095e0cbc7d8890b0f26055c3918cc9059a03cc07e8ef310452596132912e921712bc7758d4719d5121e0b1831d19920cac16680f31316099a215c42b04ca2c140eb8b19106a44044858aff090e27244abce7105e633548654487962225940ab848706560c6c1238ad3075638ea243c157095e33ac3c9873712ae121a4b2c4af16220c74190832b048e33ac3c987611c16255e1d58ad2921710ac41fc163106f3324660442b84ca3aaa1e6c4ab082a38ca0ebc13d03ae255c2158b03027a20dc662833f2202058c0ae831b10fa2ce41e681d1058e0b3417980f31dee276a41bc13d125d10ae4ab81d7027a10ac662816302ba20dc232833f06360f340e882c7059a0bcc079883f0e521e1c328862f0c62273a41fc42f1cce106458d4837827a075c2158cc502c62bf40ae8157067e255c18d83cd2202074442f82c708d60bcc4e286311c262bba215c95703ae04f44af8837027a10ac23288fd14461dfc3918737107e259c4858958907f058c664883f12b120de4ab813d03ae257c191813d085611944cd863112ca28ec7078739106e33240ab8d4d145920de16680f301fa33e441b496588ca058c6648a2d059a03cc7f1495fa0a62872215c34b0c8a10aa4abc1d704ca04f4584813d04ca2d244ab8cc5067e44040ab816302ba0c6c4408b3d079a119c20c81d1058e0bcc4ef8a11164d255e09e8265126b25f41918a509217399c6a680f302ae3324166483f859a20ce0798e66904b1754791860f1b96183240cc7531edd202e64984308dc709dc37147338646264a218ce59105d10ae17a88fa83af075c662815d02c60cfc18d83cd03a233021e5c64d191a3bea0ebc43103ae0994215856f0e66202c07e883f059a) (q (ReplayFast.packedGroup 6 0x167a51ec32b14792cfe1db8492866706241998b3e97df0c1472d4bdd9f662e143a7832b0ee23c025c2cfd31a423eca5a7c2f305912d0617982c6967f032c1eb8d04967701544b94a4388b6290c6774b39831601f406d8d249667015c6ab438387860e0a597c07f052602f2592c3db06ca0e4a590c1871b51103606b84e108192c7e2cd8fb89633173c3074b13982a0b4c61d4b018e9212ac26d4a3f865628fa57ec5031475297e3ee8a5f09b92bee3d284dc95d7188c0b18e151c6507f60fe853695d312846a94adb87c6071c3c44a618b360eea3d2c7b109621e9252fc7d909621fd252dc46520ed1a0601d86811bdd1a16342806a94af3a5c3264a4f8e9e1d8473490a103b6091c1364a498b620ae43074a458c4e10dc1664a439c821dfa51fc06300c20bc632382f0947b0a7c1ae4a3b8b5a38821c0c633070128e613e8e7e8f0312843c041e78b66079a51bc49f1c9504e607281389457016c6234a2980b2347a3c4c5350f12368250dc0531bbd28560298ccb0215284631784630c99283e31e8c788713014c1c44a0d81b634fa504c1db0a31281e2d78fd0940b0d744f4c2911da5279e5ee8b8f02562fd23c7c78f1e29278605b80b90be1277e2d7857903e20b34083852893b70bb410b82f093b3046c17749d78c4603c2290c4ff070a14824e9c5510c4d26ee323855c83cf14040f38522928f2c944a38b3a91f300cc0af831c8c7318e447c49ad93de116c4f849a18756342a4cbc385083e111a294c52909fe148a4c6c07d00fe0c824c5cc29185a09845e94973810225ca294c52903ee0e224c3ccb30ab5260e14582910b4125fe1958c828327064c0904975832603ac08f497386d600ca1bbc377077125c61778d9905d520de053883692df0a742fa496b934e26b423289b692d342f485b496385de03b431349618a4613fc28082cd12b703e401947338e6624824abc0a9015617d2206c3eb0819254e7b5884308d629ea49ec62b12791a463158690928f12c458f493995d624e240bc81d102d251607e82ce928327fc49dc9ef08ca27d249ccaed096e2bea38acfc10e2924ce3248626926329042578a48921703a4313480d8156203247cc62d165d23d67eb8f0891e70cbc67f488b8676373243dc4a50cc920c643d89ee902f205c512481d903a116c40e8469106121ee415845d13e121e67198fa7106b108c1dd435586aa320a411c46310c9207650b8463105d20464088a8090332a14428845d1529205e51a845d1079205640b845b08d2205240bc94308c6204a408c84d08ba2a42405c3230f6d1f2e31e881c8f7f386c18d47bd92a2258422e88228f7327c44c7811310551e060b18498834306840b68e4c8e7b0da41d14485880e1024752442b848635ac11f41d783ae041c164830503ae041c16484850e7a04f408385dd020e0b241668231027a33240ae90cd0e4a10aa39ec2f5027a129408382cd199205741648835219a0c3410b82310f7e009420f84471a5a0da4324855b0bae17640d645dd9f2a188c640442b8bba101c20484e10f0202f21e6c4b70e79075e09e81af03ad0c0e0898bf483af0c0c0eb842b1d3e1ee44c3893b0c560dfc1e68cf712d51ee61918a5b141e18ac1bf83cd19ee28f2215c1d7090a0c0c2158e068f3318ac3bf87931dfe1932215c7b908561ef47d783230f96337c4a0879910211f2e4b889330c5619443bf874f10163e5a3dec3230f7a337c48c47bd92661ef447c47b9906a4334215881713e6337c50a87cb0c56383c3b1879505ea39e41638a0d0f721d4240bc879132e281c3dec63106fe19443bf874f0e46205a3dcc5050c8e08442ba90f483af12140eb830284cf0d2c5e141d783ae04f4866826710f631ac3dc9127064624ec47f837f21bd1ee640d87bd0832337c19188f30f72288c3bf872f0ace0d3449c47bd90360c8c49987bd06fe3c944b4834d9e462f0c2ba8819069a383240ccf230baa20645e1487b93de27ec0eb89f310f3337c4f648198982184c1a69044890b121409e47d18ea20b1a3ccd1251ca51d5620c841714511cf620d8cd68c770df479244bf86fe29ca242c4a5133910b625e8e32860704f43e88303035e3aac2158eaf1c8e337c762442b82c610b42158e4c885b04f425280b9097e38bc7d34303827a06bc181911b02c605740ab883519d204841c3890b225210b48318f790e421cd441d841b090a12dc44589e908ab044c43d442d90f22c4a181d11b02c605740ab883519d20484485842d0eaa0c0c22a8cdf12622812181c4b708360c0c66f88188607106c25b84850e7a1e641818fb10c7623d2181c41b0606264a3aad10b128a1d5449949458646281c18682c9058e03cc0ed89648eab0eb43aa442da236058c216895319be29d2485c64105f2196c163889184360bba216cadb16422c041bf8417085a1c9c3a983ad1f2d21ee1868bee90f32bcc4e38863096e106c4a3486b8646247241bc0ab09a5206e1a7815d063920664d2894710811fee1bf8a668fa304f40d787d08bbb04f486682c9059a08a42ee86128fa31f4461c87fb12a2261466f893e8ff730e476187d118723aa466f8cdc8c770c8c4c98a1719d20c0e31d8303022620ba3e8c1d718723aba3c0c34d06360a5c33e47258f6e10c619187c684cf3ebc8544265869a42ac18d41d7827a129425e8fa71f56199209ec431027a) (ReplayFast.packedGroup 6 0x26347848eff0a222e9c06585ff091e14cc5d1829b0ada0e4c36583f31762100c38d83828d97035402f8d01017a2e740c890548adb144402083610e021b2c1c18bb10e121a7438386f11dea2da47848eff07e62e9c2ff8ef30ad93bd6064806a9de714b45dd853317460a6c03187090d3a34cc4c683d500ba032c6fc8ef516d2035405e817d031e34d426bc27b1755123e7798394829f053c5d440c5931a035402f83d500ba3c0c006801306ca2ec4784848f07e63c3c2998ba3053602f40be8191031e2edc5d584d7018a3c02787c0d500be0f541cc844f08962e745db818d0282064c65d89e9195e2e7c14d8ba7175606045d180cb1e8d3c0e7818f0997761b947804f0381aa0f542478395072614cc227844b17462e745db829b031a05041fc8cba891f263406a805f07aa1c1c6998d0d0e3a3c0c77f8ba7091e3bda781cd330e3a0f541fc8bb709ae3bdc780cba71dff08d45d44ef7819617fc202448f89ae2edc0c880bd04ea0a5c14d8ba5174607342998200877b0a5c1f9859b182e0eec1de8031091e3d7412c4ef58a5601d45cf8079176201dc5d286e50a662eec5d183f30b36305c1de8cd5091e3d72259c25d054d0d9e16e8ba880230f8c3b28d61073200445d884b306ce2eda779d0510ad90b6616c8ba88b8b199c055829504d23e3416185810bca17dc2e28bba9d0301dc7b1475b9ab61d6a6f8c53507c634cc69c83951b8b004c6d04d5b81960a1c6824d158bf614bc51c8d0380ee01d466fcba517fb0c645cf4a3984f2016c3c186a91a0607140e686fb04b62e942e383190b0241ea3b4c3ef00ca17ec29782791d0e2e9434586db0dee171c2c0901a8eb72da43abc22f17511c4e6598bae8ddb00040058bfc8b9314ac0c883f500ca154c5d18279131a17246bf80bd176603545b484cf00f20f4c35045c98aa62e8c13c852b052e17645d28077039a1e0c6528bb307a6133e6598bb0879f2e7474a8d1486cf0f541e787691a660e541af801306c20d9c5d643cf87e20204031817d04fa17f406583d50b8e172c2c08667079e0e54699871d080a135487484cf005e2e7c0c0817f17562e7414c82e3017a1d5c0d8811e879f0d7c874436784fa17f41ea8cdf21d212442c08b9f030205fc5d58b9d06ce2e8c29a85c71b8a08021b3c2e304bf36c45d4401186ca2ec41b08bad0022001c006827d0bfa032c1ea805d0d561a9c6ad871f0dee1b0c20284d504be17243338367176e337c267847f02b62e7a1b3c0cb0bfa101413e84d7176a367c5998b6884bf0d941b083670026032c1ea805d079e1c4c3ad858b04be1b8a372c6e514721b9413e85fd01963dca372c52d04fa17f406583d50dd21b943768d330e161c7c74083991be2172c202835f06ca12c42c08bb121d22eda774cba704fa032c6828ba31dd23bae10b8ba89dd32e9c13e85fd01962e8401d806b0d361bac153832305513b161128ba89d870f8c7948bba9b6305f46d84ec19cfa2e7a758cda1175d3ab611d8ba89d5326342fc85fb17662e9c14787668a7f14d41b083e3073514e629f85389d4f19141a586790b9e23ea581c2c7059201440854a1988d211ac5814a178b620adc7254a039432280c6928a1697bf3a9c5ef83c717653a9e1e483c317613a2613d8b328dfb032437e84038786100a141c2831d113a960b2831c984717346114e9f8642065418d45998b320c824c1c5a91306174c3074e9d86460c9444a4e97820e3a5a74dc21104853a5e25390b49d07105c22d842e9cff07c48134815902a0c8c40e4e75856e183a137c08100fe3cfa03dc2b700f601fc1374e6d84ba2e9a735cba10a222eb2015c4d1093a126200cc02b00320e2a732c76b1aef35dc7da4da98c86140c6d44e5f83d62512727d0751e3936ee2d9866481a301fc0408dba81170944200827101a2022a725c1eb04d9391e1bf8f1c9b4f0fcc6d34e4181aa35aa71dc479036a11ca718c491195538be0e382029c4306d47f84e1783a22cea70ac469109e15ac4244e1394fa15ac54142b1823e00b4109420d856208341214e1188d221b2050c0cb0141383627c85b90ad23a6a6f7c305209537960c58cc4940b0cfc81e8fc5140a33826e6c2eb05de06644b181209b730cfc1ae4dad9c863f226d4c5df0aad366600e8dac9adb16cc0fa8f548a4707b42d9852293d30fe44f445598c86177c2ac4d5780ae016402e8b7299af031c2ff8cd69aa712bc7844cd38c5e12b46694d4d893a12940b44d4788ca437a6a1c0530881349620d8ef49a43129c2234d1f8b9a37d2596c07f052e283222ecb2d110a11745874d0b850a08123c5c533050a1e2a682c3e31f5133de1f483a498cf15f472f4c1f81b613b260dcc67183614b460f4c678a6614bc6334cf58be236e42f9478987c61e22676c29d0be1337e1f88f3a99bb0f9c8514ad580363372050c27d01411b7e0e4825d0dbd26f656a811313793376017838a99b32eac5ce8ba31bca2e9266bc2770551064e0758192994703540e047418a5e3d0c36d87410ad93236702839519170034640c0130f0531e627d8fde86230c448254495893a12f424a4c478976405c2494c3b91160c6c6b6835c88070f4c2014c39806603dc16443798c4a125424c837921d130ce0838e448f7b20543de4bdd8b7e2f7251ecc83147a42723b9c5bf1f661dcc7ff4c238a061562604cfeb0ba2))) (q (q (ReplayFast.packedGroup 6 0x358c5d4822300462eac13d8b690f161a6c3758191176e1a5c02b82dd042e2e8465486bd0d5a1da45dd818b096a03841528f7704ba2ebc6438ba4804732a435682dd02fa06640ca8d09173a03845d78769022e2eec0118e8c896b05f40c6818b031e1d5c5ce8b9f01c22eac196811700ea056c25a8d349a1305f40cc8195033a2e740708f75176d32a6349878b1185123e13e848e8f171d04063806e85bb3bac5d082dd0e811d5e0c6818b173a346c5cf42dd80922da401d82d1018e2ea416e8b9d1a121e2a37bc2d9175514be1eb8b32872f0e5c5d64289851210460c68e948513326c2088bb900ae06340c58191031e2e745cf8bb717561da45d48ba3195208dc3ab82890cd201d40be80b90d561dbc37b84510b9637a45d7441182fa02e4053876917460a1c297818d173a3a540c58191031e2e7c5db8bab00ea19a416982050da21b6c06486f71766172c27585f70821358e0c68b9c99370f8c1ef8c9a99b311441cc4ca98172029c2fb8237174e17f46c98bb28ed3063c3b448c380922da23b4c0490ed201d43c5c18b173d1da65b48bab051205f45d4821d042e06445d38ba1176e031c01d83e516651d5e0638ba68e831b545d347059d8a2ee236ac21d1751123e2fd82a8889b36bc5d6438380ca263405e8e8704ea0a641478ba517462e9c0e688c304021b6c37b8dbf0b061da45d8402981922cca011c1d5174a073c5d0802900460e0c2a98dff091e2eba1c1c0311e822ebc19bc451089e0bfe5db8bb5046b0fe433a8d06844f154c7a0421f8332049a101c44f02a62ed20f0c2ff175105461108ba6829f087c1138ba70dca2ee2062c00f0093088c5d4400f9d5a2ee406a8ba30e8201245da81511b3e003c5d78ded195235ac5d2801f006a2e8473581cd1b09003e0248bb507062edc6cf8bad0e822e8c7568bb9131a035402f853306c20f841ca87071a66343438e868b174a0a5c0078b9d031a340450683f317662ec477f8ba7019617fc201400f97463ab45dc853300922ed46cf8bad06c20e0c5db83e1072a1c1c686868b174a1c1465b8741001e0b4c5d48bab045e08d40c78ba11ac62e9a007c203001e2c82024c74117463ab45dc898d01aa017c0248bad018a2ecc1f68e6d175e0d840a78ba51e2e0a5c5d58d7f1a022edc5ce83e105a61e2a0a7cba31d5a2ee47368baf0a661d040628bb300922eb44c680d500be078405b829d1756053c19b868b173a1b6c3848397089604940c98bb705a22e7c6ec83530da90cde1698d3d0db61c24227839683c32e8c0e6827f048e0fb45068d7f1a020cda062c0490e822e8c7568bb9131a035402f80c5175e0fdc6f68ba504fe07340f080bd1a02064419bc18f03162e745db8bab173e336422682d301c60cdc2c0852b0cce17d20f0c74117463ab45dc8291174e032c2ff8757039a09fc5d68ba11cd6010412e84b31ebe0782736cba30e8237b45d281cd1d5a2ee402480d5029e35ac0388ba11cd6007c01a8d859e8214ac34586d30d0e2ea40f082351cd91d063a08049829e01246c247419d5a2ee45d18bbb1e021d5c3a04f019d5a2ee42fd8f008e832e8473587409de708dc5d44ded87ee035402f807f1e2e0a5c5d580bd1a020a140c8818b173a2edc16980e11bda1ad46868f6d1a1d37b66f68bb51952007c84c4d63852e01fc06a805f165a2ecc0a080bc91872634299852f175e358c5dd4207830a016416988c31a6a34dc69c800f040d230e004800b118532fe2fe80cb04ea0a6414a8ba3174a1d6c5d0868b197e12ca359c275051a0a3c5d18bab039a0b4c071c2070d66038a771c5fd1fd93b065ce82e3175537fe6ff80d516d137fe0e481db0aa62ebc2a18bb90a5602fc055803b00d637fc349869517621b7406c8687174e097412581e10b02428c7354d119a2201aa748c11f17393a2613b8e908a2311442884d29830e060c5ce8b9f1a5200460088b689d0b1bfc16c8c8718e62ebc29583988057067433a859b0056134a71fcba9042e2e82687c757174132ee3828707196e343408b800f0401051e0a38bb4850301dc1408d349947050c5d44095812a02741ea83d307ae0f645d78bb1176e2eec040838f13d217245d34147828e2ea264dc4cf175d066e0a2819a8de334b4742440d97520b745ce43839b3e2eb40a884e30322328c64d8baf01aa10345d98d6b17420e0c3784c9b9b7a19bc23d471b85c62e8a378cead177105060e3827901960fe41f98bb7176201e41ea805d02821c1c6998d0d1a6a07fc0c3818305a22e746948b9e82830d940a082b1872a14cc5dc401180ba2e9c065803b00d61a4c68c8011174609e40e38d5b03fe2eec16883f907e62edc5d88ee3030e060c7608b9c80232e9c065803b00d61a7438f86930dfe0f44008852b1dd22eec1fc83f3176e2ec403c8b2508a2112c5ce8bb5028a0ac40c982e3173e2eac0c08e8880230f440658d6117620fcc5dd85fd00221012365c0d51d262da401d8ef48adb00ec6ff4511824e2e72247ccaf20a905061b283db164a0e540a08bbb0a6a089c5d14141891e14445ce818d0281144606a844f08a22ed45db81511b3e138c6c88cab08ea129c71f414181aa05040908193024a32ec00d8b9f05a20a4414e82970536326c5d38bab174a2e8c5d980cb039a343a247c0b907f22edc2258451176a2e740a88121003632a21c1c36107aa) (ReplayFast.packedGroup 6 0x3145b4805701d62e7c024829917560a4c5d284b5012e02a403a801501be003c1f186a91a2e1bac0b5811706a6375c5d44117896a1b7c2478116830312d429a8dfd1a1d05f60178367096a025c02d80eb173e01d400a8d35009202ec017839f1be22eba04bc049017602a40758b9f01da00540178021004e024404e818303022edc5d58caf018a0a645dd8b691746025c6828bae812f003c1c1853b17710126017817d00920e7c5d74049812e2eec0138021001e05f405e80491746005405f82b3818a34145b4409781d603b434c80970b32189a04bc57b02fa165c2f985f7001e03ac1cc8bab0d321a845d88027004202f405f8b9f002a037c173832106a20d4c1598ba705521b9c35f8fb5012d165e07580ed0d321a845d8852b0a92165c5d746a18b360c8234cc57b02fa0e645d580ed005e25bc2958549175e165c1dd8bb08b2f009c010800f02fa02f405f8049174600541ed80c50d062da22bdc0270042003c0be80bd017e0e645d580491746016c0758b9f00ea03b400a80df005e19c433a8627176e060c2cb8bb107ba15ea2cbc597077515ee35386c31f6905f62bd8049174603ac5cf80ed0822135c5d98bbb07d20fac1f38baf176e126c5d88535090203145b480c7174e05f454e457b87322eac2bd8ba905b636c22bdc3d100922e8c02d80eb173e01d400a86a70d5234d43618d0d1a6615ec5dd869907de2ebc29a8dc507a20e5234cc0eb173e01d400a83d100922e8c02d86a70d8615ec5dd8d351a66037c5d88fb5176e0fd45d785350c130d941ca457b81be0fe41f982b08aab060400a80df005e0734740868b02b60f6c369847f176234741e08581049915367a08bae89af0084013800f017e104405e83ed17650ec6640839a873303ac2bd436787b20f8c5d98c97175d01261b38048844f00ec59940d787c6053c5b48ee904421a242968bb8809303b4016821300922ebc04cc54d0aaa189a024c0ed005a084c11c8bbb0a5603ac5cf8015072202640248b69044e035c0c18bb707e20fac5d88bb300da3ba2113c3e301be10445d983e707d62ec45db83651aee0e5206bc23900922da45dd83e30a5601d4344409981da00b4109823917760084013800f017a02645b4814f01ae2eca04cc0270042003c05e80bf01da00b4109823917760f8c29580eb173e01d400a80990d11045e5dc809b84362e8204cc0270042003c05e8183176e3a4c049ced31dd100560168275002a0ec45dd84d70426024c5ce80ed0471024e01382750042003c04c83b1177600b400a84d70426178405e85df0a56089c5d7809f0136037c049858f022e044c1cc8ba90e12085c34e856d8d962e8208bc00f1eee15b408b458f801e2c8408c856d976e113c26884e31769024e13a809907622eec016801509ae084c2a1852b044e2ebc04f8093005e006c35b8cb70e121a641ca800706ca0d840358bb1175a2da42c7838b04323d5226bc0150daa2e9c13d86f680db2ebc10982150a5601b45d0856d16d1089e00a822707622eea113c02f044d0ec61d880148133005404c8bbb076309f43a042b1976e0a167da8bb084ff0ac408c4099802a09d406f802d01320fdc1fc83f3175e2edc5d8827f04260b441428b9d08a22c84158ccb916490a16016801504ea09fc10980eb05c60c7213fc09907ee2ebc1f98bb106ca0fe45db8015013e037c29583950e021afc7da823901de2e7a04cc02704ea008400780bd002a00b404c8239042617bc2fa82bf0696135c5d342398a96274a04cc02f002a09d406f802d001e03b421280ef173a0f045cf8bb1013214ac2a98baf063a39946d18bb68133084c7f785f4802b00840138ba3050a09e45d58ba7002a3b5a04bcbb7005719d4015842509a500565d1828717760fcc5d883f7175e0d941fc8bb704fe2e9413c8ba7050a2eac04f8099012e037c18c8b9f09023ed436086c71a661c441d885811f1a2e840e3801500762da411c82b08abf19dc310859e8a5f06246d882db17550f4e06c80bc81c70a1c228853501c50b8602c805b0e362e72144c2911a7d05f62db83911de6156a036c2392105008e6868f2e801f01b45d9800f07a62ec41448712801f01b45d9841105c2008c5d1817d001e062c0c78b69173e2eac03a82850d41104606482dc85c314ac1448baf01720e92144cd6300da2ecc1ea80231746003c0c58191031e2da45cf8bb717560324228876e80db01b416e418d976214ac1c740e19d5a2da2036c2e11ac601b45dc80b9014e038414484111b2a2eea070c02317460b4c3ab86b51a1a008c5d182d300da2ee40be855f1f12031c5d0822d174d01b60118ba3031a062c0c78b9d173e2eac16980e10eae32b465b80050d3201b2070c0e1018e2e9c05c80a7051210445dd84eb0c1103862978023174605f40708baf0a66323414282e1831e2eaa070c023174614bc0be8cb3176201e4070828908222eec0c78bab0d7a2e7484c802f05c22ea235ec28505a61b442958ed081c332cc5d88191176e14bc05c80e11a561132070c07900462e8c0be86930d2e1af47708bab033206545ce8b9f01c23cda297c191176e0f845d783dd099d008e0be8023018a062c0c8818f16d22e7c5db8bab051201d45dd8ba9043a085c5d38ba1018e09ec01d852f17661da45d783e116651da62a98cf680471d0401184b5818e0b760628b688047)) (q (ReplayFast.packedGroup 6 0x5fc0788ba303022e9c01584b50a56004c5db845107c21aac38483b0802703ac5d58181174e12d40ac802b00262eec078804902ae275c0768baf0cea038c1ed83d517622ecc761855d0c0e2c7c19040e380262eec0758bab0cea009c0c08ba701c6008400784b502b202f40248b9d02fe01d402c801501be1a8c35f815b08fe20da075c181174e03c45d18049173a0b4c075418180262eec0108027001e0a4426b83d302b3004c5dd8049173a05fc03a80ed175e016400a83d107e60fe43558bb1176e1c240ac402b80262eec0248b9d02fe01d40768baf00b200545d384b503021aac384802b07e60fe45d88bb702b30d9422883928057055c19080ed175e01245ce800f02ae004c5dd8ba701c605640788ba305a62eac0158bb708a2009c01080bd096a05fc00a807500b20604355873f0d461afc06f802f050a199c25c847f09022ec42cd83c0850b255c2cd82848057009c01080bd1e7a00ac190418180922e740788ba302b20b4c5d58ba701c6004c5dd815701da2ebc0108027001e0f441f083db017a2edc5d886a11e7905665d380e301da2ebc0108027001e0b9c5d380eb175612d40098bbb00922e740bf807501da2ebc00a80df066e34da075c0e3096a05640768baf0042009c00782e681c712d40098bbb01e22e8c0248b9d02fe03b45d7801501be00bc00780bb053a0a5c5d58ba505a603ac1a8815b07c20f6c23f8bb717620f042f384d2802703c45d18049173a05fc0768baf002a14d41f1801301c62e9c25a82b105a615245d540e3802602ec0768baf01e22e8c29a8049173a05fc06f800f05160a3c5d28bab039a1acc16980e3089e1db41588bb7176a1b4c20886bf176637ac0ad401381da2ebc0788ba30a6a01245ce80df0042009c0078013017e104405e8bb307d60f9c5db8e651761004e0768baf07c603c45d1853500922e740bf807500b2005435486ab1a1a1c241588335174e06046d08b69002600141cd81130ee90cd60248b9d01e22e8c5d480ed175e0f8c0bf801500ea01643548d0d0a6a08a47a18ba0856303b45d783e300922e740bf801500ea03c45d185350da105f60768baf00922e7406f8021004e003c05f8411017a2ecc1f583e7176e37ec5d840f181da2ebc0248b9d01be0084013802d001e05f407880bf082212d45d98ba7051a35bc1448d8104260f9c5dd8bb705a208845d88bb90a5a37ea078c2b100922e740bf807501da2ebc00a80f117762ea4112822317722da4296868881e301d40248b9d02fe005402c815702fa0ac43538cb701da2ebc06f802d001e0a6c10982d11a6e2c84078844f176e10945da83f909c6132a158c0ed175e0084013800f07c60f545dd8bb3053628320bec17d0e0905660768baf00922e7403a817f01be005469b844f176a11445db8a290252016435486d90d461afc19a82b102b10d460768baf00922e7403a817f01be005469b844f176a11445db8a290252016435486d90d461afc6e78d73056305ac1a98d8e82fb055c0768baf00920084013800f0ac605f414d82b105cf0f441ea8e9301790ac602480ed02ae158c0be829b09ae14ac0248b9d02fe01d40768baf002a2ea4111868916d105f64eb85570c4a03c2076c049173a016400a817d05ce14ac29d83511746154c2a38bbb177215345cf807502fe155435486eb0df603b45d586d5174e17ec247832f0b9503b60248b9d00b214ec1738351174615345cf817f002a01d42aa86a90df61a8c35f85471772154c5dd852b01be003c7548099084a056c2e585c701da1604661866709a60ac22aac2e706a22e8c1078021004e003c05f8411017a0fa45d9454d81de02621a8c049173a00bc1a881871b6a2eda1a8c02f004e01245ce817d05a62eac00a82e70a5614ec2a482d1001e2ea42a68ba706ae1d9c5d9841106a201647408ba506322e7c03a87830d52071c37d8ba10b8a0e7a2a6c54d07ee37022a6c015096a14ec173852b1d022e940248b9d02fa0b4c5d58bbb0a9a28e403a8bfc8a9b2eec01785fd192e2eca2a4c28f052a2e9c5d284b51d0114ee01783d1073d10165d58e87174903760248b9d0042009c0078dcb01ba2eac6b782d317450e9e2fb85fd1b662eea1d0c03d0dfa3cc45d8439986322e921b3c01518e62e9403b8b3285cf00bc1d1417d805e0e8c6e083f5176e01245ce83d1030e0fa45d9841101be00541f78bb100f234dc02c86ab0e3e1aa437d8d0d07ee2eec295817d1772151c1028ba282fb17e420284b10b95045e08b806a828737dc08bc00503fd03b61fa83ef176e12045d840eb8d8234e40e6809785a607fa024c02f022e2eec076854d1752050c024811717760a6c5d18097052e2e9469e82d1001e049204bc049022e2eec14d8ba300b603ac5cf8297174a07341488ba7096a025c05d8075002a037c01786d31a72347435f8d35049a056c1ed858102f903b6024811717760a6c5d18297174a07341488ba7096a0a745d580bb01d62e7c07680150a5615245d785550d8a080208bc049022e2e9c145828d174a2e8c17386d306ce14ac345436785ce1b4c0248117174e0a345d1828b174a0734758804901760e82173c0eb173e012408b8ba705162e941468ba3039a025c05d801501be00bc68e86bf049a056c2c0858302fb11fc1e08bb0822f045c5d7817d1746012405d802f041e0e9a08bc17d1746) (ReplayFast.packedGroup 6 0x3ac0068bb701c6024c0038ba301da2ebc0248b9d00b200540108027018a27a45b48ba70d4a035c38387091a1a1a740a1810f00dd035e0768baf00da2eec0068bb701260fe40098b9f005e2c94048c15b176101b6011800d176e03b45d780071746038c00a82b28047024c0038ba301da2ebc0248b9d002a01b401180d7177614d41038bab051e0a545d38ba5197e1a2c5d986db0e123b9429f8bb119322eb2011c0bb0126001c5d1800d176e03b45d78049173a037c0488411096a2ecc5d380dd05220a2c08c8bbb174a1ad429a802281af024c0038ba300922e7400a80df053a0a5c5d58ba5030a0b4c6bd406d8126001c5d1800d176e004c5cf8049173a005406f8491176201e403680d717760a745d581851ad1035e0368013173e00345db8491176211fc0498007174603b45d78049173a005429a82071ae22eac2c18295174901b605d8093001a2edc0248b9d01be024420884b517662e9c06e8291051604645dd8ba50d5e1c340364093800e2e8c0068bb701da2ebc0248b9d001e113c5da8093082212d40718bb3174e02ec27080dd05220a2c2658bbb174a14d47978f4900d9024e0768baf00922e742278bb5000e2e8c0068bb700262e7c0108027012606145d580c509c608d45b48bbb01ae35fc5d98d5b174e3b4c1ad880d04062ea206bc4e3015202ec6838cab068a05840df4093800e2e8c0768baf01e22eac049828f052a0a745d38ba5177601dc0e690d08127024c07580d71775024e0248b9d000e2e8c049811301e22eac0768baf00b2005469a8697029e001c5d18013173e00547408398829f14cc03780e181c22ee2049c0f1175603b45d78049173a113c5da800d176e024c11a8bba81e303b45d78049173a001c5d18059002a0b4c0498bbb01d634d434b8d3901e214cc5dc8f89022e03bc5d040f1802a001c3688ba281df08cc5b440938126001c5d180ed175e005429a86d101af03b45d78007174614d42db800d176e004c5cf802f0042009c007807700f21fa45d28bb107e212441e080bd106e16748014093800e2e8c0068bb700262e7c0768baf005e003c05d809300ee01e45d28bb1052e12441e08bbb09a6167429a90030fd1024e0038ba300922e7402c80151a6a34e40498bbb052e34f45d2409381da2ebc00a8535040901b60098b9f01da2ebc23f84910eee2ec2003c00705262e9403b8015051a2e9c25a8049173a016414c8bab030a1aac388829b177602ec0068bb700262e7c0768baf00da113c5da84e3030232ac5d8847f0eed01b60628b69000e0a345d384b500922e7414c8bab030a0a4c5d28077017602a40068bb700262e7c00a80df001e1c0c0948e951b22138c0b084ca800f00345db8013173e03bc0248b9d002a037c0108027005a003c071800700da2eec11c80eb07f2084c05e82d11a6e06145d5867502ce20da036c0f100da2da40768baf0daa3ba2003c0f1001a2edc0718013173e03b45d78049173a00542278bb5000e04440498bbb09c606045d8807901ad024e0248b9d000e0444089800d176e038c0098b9f01de03b45d78059002a037c0108027005a003c11c80eb07f2084c3a586a7017a1a4c65b858f0cea19144ed856c800f001c16e406d81da053c5d7400781da2ebc0248b9d089e2ed4078800d176e038c0098b9f002a037c016817d000e06145d584e303022ec411a8093015601b40b384c880db00345db84e300262e7c077802d001e19cc313806d04263ce40f081c080db2eec0768baf01e200345db80e3005a14f45dc82d90dca01b45d3409381da2ebc0248b9d089e2ed411a8bbb0042009c049418187e238c20bec00d176e004c5cf802f00f22ec41f8815b89220ee2003c05914521aac6a882d10e12001c109852b0ec903c60068bb70042009c6bf8bb281c70084013800f017e104405e83eb176500360718ba3001a12d43a0400d80262e7c00680f105a200b40718ba30532084c18c8ba500ee14ac0248b9d030e03b45d78059002a1aac3848cd881e3038c5d1800d053201245ce818701da2ebc2288013173e005406f80f11a6e01dc1cc40f181da2ebc25a84d702fa2e9c0ad8bba801b038c5d180ed175e0084013800f01e2003405f8411096a2ecc5d38289051a2eec0be815b8a5a08845dc400d9756056c0768baf01be01245ce80f116421adc38486b101c62e8c0c3845100b200540168d37050200345d2839b052614ac075821317760bb432286690ff9056e07880ed175e037c0248b9d16421adc38480e31746061c2288015043a2e9c1c984b5001a34da078c0e3174601245ce818701da2ebc228801505a21b545d38ba9096a088c10b8b69174200ec035869d06ce2ccc384852b1e25038e0ad8bbb01e22e9c0098b9f01da2ebc0248b9d01be057c071828f17560b4c6ac86f31641038e0788ba701b203b45d7815b177614d40248b9d030e11440098b9f002a008400780e3082205f45d982d316722eac5d48bb106ae1dac0dc81291975056e0788ba700922e740c380ed175e11440098b9f002a037c007829109ae03ac3818d3702520b4c5d5835b01b2057c0dc40eb80262e7c01780ea82b314d401540f1896a038e0248b9d030e03b45d78451002a00ac29980e3177103ae03b8079174a2ec41f9859b02ce0f02071cf71175100ae7028c8b0735004e0768baf00922e7402c801500ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac67b405d8022045c0068ba304f203145b484b500ae001c00787830da2001416882d30eea01745ce409397560fa40078189176e36f465284e517861342036c0030e2500460018baf00222eec1ef84ce802301b40088bb680db045c0068ba304f212d40628b69002a01b40498bab00062ebc032800f07ae0f941ee8bb317762ec414e8d2680db0f440018baf00ca003c64d8bbb00da2edc1eb83dd17662ec4693838f0bb2364a036cc9b1776004604e8003175e045c25a85c91da1000e003800f002202740018ca3024101a61688007001e04a40878e90802300445d980c516d2045c25a800d174609e40098682809304a4003800f022201b2009c5350a6601245dd400380222ecc08b800d174609e40628b69096a003c5ce8ba9002614ac0348bbb07da1a0c3bd83e117622edc272809b0006357c5d5400385a6342c36b8d19196e1a4c79580031bed026e0088bb309ca113c0668181176a122c0a9817b1b2101a60628b69022e00345d18279096a3412009cb9d022e00345d18279018a2da425a805700262eec29a83e302b21fa43c186d10e9600140898068802700445d98117001a2e8c0628b6900920fb429987e90ef23a2c5db40118722045c0068ba304f203145b484b5001e356c00883d517761a0c29585331772004c5d2807f052e02f40308b9d01361e6c056c0570e9634d459986a50d2634e4002806f022607fa04dc185015a2eaa009c00d174603145b4811704f20f5425a86830a662ee42958d5b17760e440088007039a004c5d5829d013602b45ce8ddb00fa2e7c0c18bb70cea066c4b780df0b021b8412640ad800e003c0bf8187173e2edc6d986050cca05bc2468168813700345d181cd00ee0f540628b69022e09e425a8057000e003c3a58d350d4a1a4c69c806f03fe04a4089806c802700345d181cd00ee0f540628b69022e09e425a8057000e003c009874b1a6a1a4c69c806f03fe04a4169806c802703145b48117001a2e8c13c84b5000e003c0c28b9d002607fc68c869300de04a40904013830a2e74168825e801b045c14f80c516d2004c14d8bbb01362ecc0068ee9175d00367628013022e0a4c5d28275096a03145b48bb9015a083c5d0838f001902b601d825d03923594035409b80260a4c5d2829b1776045c25a80c516d23b145dc85fb1dd62e84697814f0b02160c3748bb10d2e33746fc8bac801b073c08b80c516d2004c1498ba505362eec13a80bb015a018c0038bb10b0600346fc8bad00aa00cc1b4836f175e169c296820f1579004e031800f01d62ecc6938bb10136004c5d7409b81d62ecc031800f07d2026a009c0eb1766018c0078013176e0fac04dc98d0179004e1ed807901d62ecc0318117096a03145b48119177201245dd827d00262ccc01d809a802703145b48007001e03b40c4818717562e74009811f0d2604a40374119822e03145b4800f131a02f41f68bbb0a5a09f43bd80f1828e2ea2075c063022e0a7c0628b69001e3b145dc898d017a03ac0788baf0dca2eec08c83f907e6084c5db8bb105a203b4206845104fe2c9400187090d3a3bd2075c0c516d22ee408b84b5000e003c0a88baf0aa60fd41f78bbb176e2ec4108820b024e050407541518a560f440628b69022e17fc25a800f0dca2eec1f985e1176235843838d330e121bac38e869d1dee01bc26a812903820d4c66b82ab174a096c66a414f84ee12ca0a3c52f0283061c5ce411781ba2e9a077c3fd17be1bf41b18ef50b721a4c37c83ae81c338bc01d8d1081bb2ea411482cc80bb04a408f402386d20dc45d68403176100465d78ba300462e840088bbb1ab61b94070402384f2017420883d1000e003c3ad8bbb07e60fe45d88bb700f20d940118c8d0d521d2c69a85331a1a1a4c6998bb907261444168811701dd008e003800f030e2e74062802316d22c9438387091a1a1a74037811702520372008c29f0176003c0a0801082330a7c5dd83f9176e071402e841107a2073c0ea8ba1174a097437180bb001e03b469440f1974e17fc25a83f707de2eec5d880f1039e07545d08e8f174903c61f78bb107ea2edc1fb8bbb096a001c10980ed01d6230a076c18703123b02075c05700f209f41e88ee316663a8401a83691969038e003800f089e2e74171812681bf09e425a8007001e1a5c69c806f028604a474a80dd85a2047a06bcbb90a822eea049cb9d030a0f3a048cc9d1759016627e852680932ee40248ba700b22ea2036c1211739016606b8bb501b612d430383ed00da024c5d286930dba02445d1829b00b1035e06d860707da364a049c0c516d2001c007845700de04a40908e948123001c68c868b1a7a14ac1688d9b173a0b4c5d5829d0bde16046c1406d818a2da406d860707da003c03f8297165a34040328b9d175e1ea45da8e95089e01bc6bc8b251762305c2cd852b19ba0e5a02cc00f00c6150c597821b0bde2e945d08581049501267798bb88047001c007844b028e048200acca3000e003c09040138dba00540098ba4802b0f7c0a88079096a005463982e305c22e743a5817f17f9005637f852b0a8e18245d740138b060544125809a801b003c0318b2f174a1a6c37586930e16015c4c680bd1ade0a6c14c8ba717762eac25a85fb07be380c24783310505001e01780ed175e004c5cf800707a20f841ed8091176d001e011806d1776) (q (ReplayFast.packedGroup 6 0x15cc541414188c61f62098c7f319061fd2096c323101d049e32184c10bd219da08fc35d13d219e208ccbbf17f5045e1ba839e803b0074016810a822b041407c8804822316ec85040f1860e0b1a077c6430cf50136028804d02f503b61868e5a81d738a40fa802281c7039c0b440df809640aa06ec94716a50366296845281af0c2c4a240cd8b5a094413840c587fe1802033c10500cd02fe08282cc815b173c33c409f823a3fd204ec5cd15f9026e2d882b90c29025e2e98dc6812b0dfc289409385ee3b6a03ec65302661ae43c3404780a2011c0aa407781e638f2036c1eb120501a65a082f31a8a0d72033c1f30599017612081db0f890156256896c809305b4073818b02d100f64f3803d17b604c45b8403d825e04b45b74035883a18ac722844708ae0df4727402b81f238f2011c5b30a4d005620d87ce8027116c80e40118c46041c69082cd06fa2822007c19d09a1003608490710599002e0f98109059900260c582c901ce4222003c5b303da31e2002c29d1da9000e7678a4b1f162b2a000c001000603645d3827b175609dc5d2827d177609e45d1809f002a2e740028baf000e1a4c74280e308a20bfa003c00301b22e9c000827917461b2c71f4005800209ec5d58277174a09f45dd827917460b6464340018006029400080951d2500060008ba31752085c1664001818a2da40028ba1038e000c05f8001000e1a4c68c81ff00121b7406e8ba71d122e941008015173a340c18c8a2b02fe2e7a004c0051742071c00386931a3207fc0008003017e03145b4805700d2340c3a54007800a2e840628b6900760172002c003014a03145b4800700123a4c005869301222eb400286db1a723434384800d00ee01e45d28e17176100360628b69000600545ce8e9301222eb405f80571a6a3cd40248bb71b6e2ebc6d58ef4800b000c00a8b9d00123a4c0058693000a1c6406c8ba700022ea405f820103fe14ac03481130462003c5dc8baf1a2a17fc0118f41177500160628b69000a3bd2005c001018a2da400a8b9d0012000c05f80571a32340c3a5806902fe34f466f4009800200241ac8ba8801303745d38001002a2e7400180c516d2340c004817f030e2e7c5db8e9300161a4c68c800d175e356c5dd8d5d05a234f41cc400d800600545ce8e93030e2edc0bf8b9f000202ac05280a3018a2da4003800d175a0e842ff85fd01ae0e9a006c05506d200cc0e282010a561332005c003017e03140378b688013000c05f80c516d2015c3a5869300dd0006001800d000602fc0628b6900ae00545ce8bab030a000469a8d390e961a4c0048ba305a6050a004c009002a2e745d58185018a2da402b8003017e00043a5869300222eb4005803500762e840e780030152029405180c516d2001c109852b006625cc1b48bb10ef62eba005c015173a2eac0c280c516d2015c00180bf00021d2c349806680032eac00a8b9d00060294003807700f2002c5d28bb100022e840e88b3b175a00443498d19012e3bac5d14011800603145b480911d25000600a8b9d1756000c0008ba305a63e2468c86930d9500060018bab1d2603145b48001017e2ea41128bb90bfe01ac34d86eb1acd00265d580111746004c0158bad000e01dc5d281d500f22ec400180a516762e8403a8b9f001200041688015173a061405f80ab018a2da401e8e9500ce1a4c3568daf175e2c845db84e30301019e0628b6900bb000c05f806a807b045468980668057000c006801300f22ec403b8ba5001200545ce818500063a4c1688015173a000c05f80ab00561ab408a812917520b7c01e869b0d3a1bac38f8225177217fc77b82a9054e13541a9825b037a3e8c574859d06ee189a01ec0c501222da2015c0c516d21a4c0484013802a2e740c28003017e03145b480570e961a4c015801301222eb2015ce930005004e00a8b9d030a03145b48003017e0294051800717520b7c00982271741004e0e786f080230b4400a8b9d1756061400180bf015603145b48e9301b22e9c0088bad1b5e2ebc0568001001637746fb4011807a02445998693001634640ff400f800602fc0628b6900ae00ac0098bb30d4a000477a400d81b22e9a001c003175e017400683f501e22eda006c003175e045c0068ba300ba026c5ce818517560044007817f173e01f40328187176e32bc5dd8383177201b45d985fd1d0e2e9413c84b501261a6c37584b3175208c45d0409b80da2ecc0088003175e019408b800d174609e40628b69000e003c09382d101261a4c68c8d3d03fe08145d280050a5601fc1c784cd017a2ec45d6829701de2eea049c06d1766000c5d780c516d20244226405d8022000c5d78117001a2e8c13c80c516d212d402e8bad007a2ccc3768079031901760018baf06d2000c5d7839f00da2ecc0088003175e045c0068ba3096a0fdc1f78bbb176217f403c83a30a56017451c8baa812300f477a406d8022000c5d78065022e00345d18279018a2da425a8057001e0fa4036898d017a0a5c5d28077012634d474086970a5637e4048409380da000c5d7806507d2003c4c680bd053a024a036c003175e026c0368bb11776000c5d783e9001e019404e80931d0e2e942c1800d1746073408b82790f1a1a2a04ec06d176201e40018baf07d200440328117001a2e8c13c84b5001e0274740805d080902760018baf0137) (ReplayFast.packedGroup 6 0xfa423e84a5212e0f3c3f04025812201743f383d305ea1f0418687f308ae288c3f7877f0e9e0fa43d080b5014a018401280170fb211e408984a70cca0bc43f081f1016616ac1fb808d07761f4c207851b02310bc67d981db1c4904c61e9830d0fe6115c17a87c114461dfc3a783e902621fbc23c8e2503b607c47d987e08263188c1f480e188f211ec0838d2118b6395a059c5b31bc501761e9805d07e501960f58e2480bb1f64048845700ca018c02f8f670f0a1a34059855b0b6e10343fa8c3d0c861fbc7a5855d0fc213bc7ff856b053e0172059c52b0aea1fbc19b85630122115c7b387850d1a1dfc3b0862f0fc202cc3008131075e03843f641318ac6192c04884570f8e018c03087f5026223cc17840b3816614ac2ba87ef066e1f84325809107d211e42b184570f8e3d9c3be8c7d0efe1d3c03280630b6e3c843fa85bb06c21fb43348503190a0c9400887b286c31f1c03180611ec23ec4178c32b05e21f02059c7d30956192c04883e908f6158c22b8f670efa31f43bf8737016623d43fa83af097a1fb469287da816712ac2ba87ef0f8e019403185b701661fb41d785030fea15847d886470f8102ce25585bb1a4a0ff43fa4091816a02941f8840501661fbc3f38361081e02421b0c5770fe502461f880b3066e02443ec43378ae21f9a048c09101660f4c11b87ed046210c420087b6812302cc2b183d30c5e193c3bf874f046e0fc41f4806500c6017c3d087e108c63bec75983370b7a0dcc1b0839515b61c245bf8c210d3a024219bc0b30ac6193c3c2868d0c0202cc2b1864f0efe1d843f080e189e63acc19b87d2816710141f883e900ca018c030805f0822156c2db80b3075e190c7a583cd0f421fbc3ec87ed0fc2118c317856b0796302c6128b9b0426044c06380e0879b104420280b30cb21fca059c3cd0fe602cc03280630ab602d467a8623084a1f641f4846308b61e8c70483e4884b10343fa441187e21f9a202c3f10822101461e87e6882315d43f3440587e210143fa83f107d21fcc3d087e70282103603180650ab616dc3e38331127a28fc3e0440599b61f9a1f8c3f107a60fce18687f287e30fc41f987ef0fc210141fb81ed0e490fde2b4806300be3e6412083f70fd910161e9823704621f8431685690c9e10c43db85b30efe1d841368247218a10043f643f7853e0fba1f9c3f107e61f841fb84038b5e327a1fbc5790fc10fce1f98c5b0faa395c1fb43fd897a1f6a1fbc3e91ea50fce2148f588497118c12543cf879e3c921f8c63b0f8e40843bf874f09e2159c2878513079e0c943d98393820e0e4a1f7c62d0b72084a1f4c30b07a50f963e383250f390f8e5898bf487c3076c6a087e087bf03cc74143dd864a1eca1edc7d908b61f521ecc5631ead0f560ed82c687a71f1c16381eb10150f3e75187d4879b02d4059806500c618fc67843c1894613b21d8c5b90c010ebe03280630a06177c80143a789e2159428943a182c638e21cdc36304ae0c821ccc62f0c6223dc19388b0872f0c1c6724393894e11221c8c5b9066e18021c7c0f51d050e0e8458b59201e2d8a050c3d901410dde2398ff118ad01e649c8a2680e701cc03c8bc686e731a42fe8c34857318bc15c437198ea111a1b3c62f07950d963138363884a108c019435998b217f46164119977e04645e083c91805080e33d820309d90976327877f0ec2084c12e8586854316e431684f30ad63c9415083578c5a3832150cc8f042601040e482a103ba244c1244351881218421a2c45b10450a6e1f98a60810b0a6c34f8084818303046824343895e12b454b43378786161219ac33f06350cc65118c7f20150c5e399892a862b000c2bf8c5685ff0f6477142f78646205a0dfc969155e1184428419b837e066a08fcf1906860bcc08f42e7883e10843a88e24812b0dfc814809485c725a454a42e1822e158216fc41914ad0b762328ef085b315d414442d3983e06e2168cad5088d00de5eb8c531726313401b83c507b21c3a15cc6310c562752159c947168d080e06d8202856318d482742ab893a311a154c5a91811075e28781d685130a245e1429b87aa372214bc30b1cbd0a56281855885270fcc58f42858c960a12148c49f1c4d0a3e2d58dd481a716a468f404f81a6013a146c63507990a2661e8824850b18ac31c4187830e2062141c4c71b150a061b48373088d09fe5448aa509622a6213dc59f0b4a0fdc7d04277852e166c70d41e189e2159c22d81e084eb1cb428c427186fe11946d642618ace2af212fc4f10c6e15948028094849b16c46f1424b822601f211ec113180d08d66a58f6683c3078466642278c5e296a0c8c1910de9088e18b8a0e844319147f7834b2001084e74c864e840f0fe42f842058c7e0c52101c3ed000907fe231830283c3401428941d581ea1a3c74141cf82262ef20e6cc1f081e13b20e2c16f18e60c6a0e0cc2b17b2098461841bf837e2d7c2e08b62837f16ec2df8b5c83372d845b385b916c9063605e84c50bca0634331855e831b125c24986230c4a19fc18c85a6831712840b180ce83132be42348876830f061c231846914ed061e421845b1089061638a887114f5060e12b81d882fb058c83d417b847a05be14c821282cf0c24163416188da19820adc34300d101662d5805882b3246c22c891c82a310cc0a7c37f14e9051e2b58ace8287))) (q (q (ReplayFast.packedGroup 6 0x3de44698727013a0a243a9900911a90a862528f7f1c92061c0eb429d8852031425282239eba3ae2062c0c513de088c132882114fa39645418a850ad629ec7be86530f0e1d244cf8a628447031411189ef04cb0c944644223818a27bc11180ed18d5088e06284a514fa298c3328a8513de2a0c191891b0b5a2a04191891b0ad61f5c03689a70c620a843278a7f0efe1cdc14e84ab097a29e46928a76818b0bb411189f513fa27dc1328387081627b417c8efd1f8e158c06242f993ea27b41ff837f1056119c23a8c60826304c44fd422385da27f413289f71f86088c41582f9069e0dfc4f6434f869e1c9c3a983ad0a310d3e45b80f51dde27c217cc34f044627dc7e1887b13e220c41c389ed082e0dfc80e8a330e4e27ec3a982f9074e1ee409289f90aee3002218c0ed07b90d3e1a781971f890bb617683dd01da0992176c2ed04c90be61a590910b223382176c63d19d20bb440d8ce906460be41c3812501da246448e88f1101e0dfc22a42f9864603b449142ed86960be47f7819305d910461858e5a880b076c75b43fd85c628ea14dc1eb052e01b41668849225626ba132c26508220994229847e84cb0994252829a87430c9446b426584ca0e842398ff107fa11fc2028431081911fe21489f68743099414dc47f08e63fc41fe829b080a0e842408a71155a18dc39487871cb231ec42744818c5e105c2b583db0c9a1cc453743fd88160e1c1cacacb14e60e541fe8aae87430c8c1d08a7112522ab4138813100050e86317856b07b6193453489190efe38e472183a102ae1f0c3fd447f9fe22ae45468aa714d62adc2308747133d1186317845b1c1d0f7674e88b7064e2412132c26507ba1044229c44d0863116c218444d93fe10ce19288d8886318bc21883f907de0c947e6443193da10b619288c685372a4c1ed8a6484cb099425e8aeb02c610b47d3829b064109961ee826515122a5454989f114ca15ac2198a9108621992219c37f0832112c83444318b5a21aa132c01707ba263433284330862190c0938265035910c620b8387000615fc2188a7314de29b422d872f209910c6218844b8352061a219c5ad0866045e32181270bbe140c08b8da90ac2089410d82c688670e1c001857f0866116c75f4433a22e10c61bf901d18ca1c9c23c875301fa09d21eecab913ee2a341ee8429864a23421eeca6b08b618bc20b8ab70fca199470787390ec60c8c49180670b5a2ad41ee8a9b097a01821eecd25075632242558f0d02ae2acc1908f21048e0f721ddc57d0775109625e8495106a125a208c9f1081b0c94465436d86da27b2101c49d097a080a1edc56b07b5080e10181cd0c460aaa202c9ed13fe25041f7827113e90db600989f0818b0dfc72187450ee23e7c1b680c484e30dfc13886170c323c1c28943fd87fe31821fcd05b1f910fde2be8c3682b719140ad43f383b6035a1f8c9b50ad626da1f7c9fd0ad627fa1f4c50301a6328483240ad802e16a42e7860d00fa37442af859f1b96188405643e5a1f629ea08fc0170c8a047a1f0c1eb056a0c14167804504890f762db8c90853b005c3218f21024e19ec14e81ac87b7416c7fc43d98b2219921e9c48115110f3e1fc84d0801b003408383a103150136250804c879b138c61943bd81e60b32026c01702c60134719810507350eee32c8fbf0f3d0ebe1918928872b2a1425f8ab8819f005c1b18b3f006501361668163009a38e406743739f4e3d442ca8fa485c7005c2854203802e12f477c820302310a6e211829b023106fe07b80b08263177c57e4119897a19da077c06700c102c600b87d0814b005c0f187510a120d92042c1bf05c501f62d48b1880c74294311833f01de19f418d8cc5093a0ef42494061802e3e94719824f06c5017e2288084804b005c082895a802f00940318309058e00940318313002d00862b28bdc802f018c00b80a5023202c4030802100be01f401e81070376198432e86231caa147c793407d802e046403180b1014a11b416481070375008601280170232018c010846d0fba137425590ad0f49008608c8063194e008457d87dc8043009403186610ac6197431f8623194e005c08c81db1caa147c633807c802f046409880250042005c0d7828782160b22098c06308ea04c208cc11906c2009208cc063023204c66538a5f00c501f601287ad0f621eac5ee87ae80c700941b981af004a0c1409887a100fa00941ad81310fba1fcc235806100c60ba43e0847b00c601841f140c1850e0302098c13106e701f401287b3056a0f320a0c1f504e501f603e8487004901f63f98373004a01f40da81410f4101f60798373004a018c02f81b5075e090c1ae8563072a1e847a7807c872b0ce40124373804a0c141dd837300c2017c1e7847b07290f3e1cb8024879b0c9c3db43bb86e602c40528107020606ea1b9c7f3075e0dcc07983bb0fba0f6c031805f0faa1f64121862f07b2399a1ddc0250042005c0d781b502150ebe182802486e7018402f8373075e11cc0aa43af86e6018402f847d072b00f43d0437380c2017c08c87a1007a3f540124361860e0cde0a682c885e3392409e4131834e009208cc1b5004903860838d20816b17047ed40918b7243c2046c56907dd01760f582cc804b1f1c1ee83d3061a1fcc02e87e701220fa40988025011a129c0708625212e0f84522408d8fe6) (ReplayFast.packedGroup 6 0xbc674b82e685a7041c74b82e71f290b4617384428517112c7f84283934e11a4413424d9c2a384a101c3f1135d051e0318abb028e2b320e7c64f1a9240520cfc9a7136a0f6c4d24125870e0dea08bc8db11b2233446584b70f1d02762f085e30179018e08b83f7022e049404e8063033e073a0f2c923064e2342031c4a300c633146f281af18ee05a407182d083c30a7422b8312839f0e5c062412d8106073a092c12d024a0a0c428412d825a0494141882a825b0b4c0968125022e02740f0828b07b907864c68117013a16c4126800b0406040c1668f1b03b607941d383251a82078445588d30c62190c8178c8e84070c9410142d3824a0a0c424428b894e0bc2096c117013a128c7ae812d03520f72096c117013a128c7ae81250259080e08b809d033e201a0c6c2e720e50496092816b025206f404e84a3024a05ac08b8f5d07b904960928129022e02740cf88d911a222dc0c688cf040622ac64983230f0e22543a485b10cae23345e288ca8407080c32285630ace234c17a85d51e462f0c108855b033a0bbc1fa8dc28407194c3c38b01203d067e2538e4902633d7409e4125822e02742518f5d07ba045c04e84a31eba0c4c22b829d1d75045e098809d072e04c408b80c5824a0312098c1310f960274673819f13ee0fbc4ff8117026202740de882b0946080c33289f113e6284420d877f07ba1cdc3b085ad13da27ec64483ab09e6055c82f858a833f067c141cce70139067e09887cb022e06f408b8131013a10a4192819e84070a0c25e82d2833f128c33288d9100e232c63d877f0e6e1d841ee85ad118e080c46a88cd0756382c20d8488831b2364403846b119d04c608b809d033e27dc0c689fd07de04c20dcc0a511f504c64ff84570ca61dfc3a781b907ba040c16681db1a823bec09889f8837311ec4ff84570ca6128c3c2868d0efe1d843a787c907ba19942d6805d13da27ec21b810901f613cc78e8391037227e20cfc19f022e10c20cfc325022e0d3c08b819f013a11ec7e788d711b2232c31784a308ae194c3c2868d0efe1d843da83dd0cca231c00585ad00ba235421b80fb09e63acc1c888d30373190c2598626833f045c214418d88de11b40de4181815602e40dc4117813a045c0c6828b094e06bc0cf818102da33120c0c4430c4606020c6c117067e0c7c0c68117066b06bc0d3847a85430a8419a83c507862f3219acc3f07922f3a150cbd118960f1c6204117822e398404e428b9e5a3bb208bce590516045c1d789fc822f027414582a113ee27fc41583ef1c4a076c6a089f9022e27d42358334822f129c33281170b690a8614582a1010a027475c8ebd0ad60cd6329877f0e9e129c0838e2503b614641be847b08910c4e08385dc85c321242318a8c8543027475c84a70cca16d408b8e2503b60c8c4958d4112490a2e032809c85133cb4148426984163d120e8c45f151d047e31282e0813b027419f831f023e063618984b8803b00741664181867e429c852404786c2011a08fc289030202742398047867e0c7c08f8335063a0c1c0788e7d1b720b24134804703a20a2c0d181b101ee01240198259076e0632144c18105120274062c33f060a03146dc8ea5057606ea144c09d067e3d6c0624181813a04960628063897a018a062c33f063a0c14004409d818a049422b8f9b024a027453e80c503023fc2133cf2309860d320c0c9ef05420992092c289013a099c53d80c514fa27bc54281250efe1cdc53183250646232448d85b103023d4453b8a811e0a29e2133c0c5013a29f44f7829d04c90496511902d134e099c53f409d824a02741cd428987ee0312092c125013a25044ff89f7018a27b44fa87c904e2158c2b389f9051216a42d884c1827a0f721ddcef10ff5049604e812507370eec0624017802e0e6a1b8c01706e10d9600b836486c7005c1b142e7802e0b9a13dc01704f5063600b818c8973005c50244b5802e35f2075c01701d512ce00b8804822b005c08a4097802e025a24ec0171a4d125e00b86f0800b005c0024495802e38a2249c0171419123e00b8c3a891b005c61c448b802e23e2243c01712c1121600b89728907005c445434d802e0d32240c017090911fe00b875088cf005c7c14455802e361a229c0171e2d114600b8e00835b005c0d643e9802e36921d6c017192902f600b80bc8067005c01943a7802e31d217cc325119d07862b185670512234a0c0c5cf147609443108dd30642060433b412583c202741c384731fe2031409282239cb20d3a092c1bd1036088c0928a95151629944d4837f0c623c9452d90dd151d088e322834b203e3d6c2ed8678824b206c092822314e629a442089a508c2044c3a38bc509b62ffc3fd84ab101a0dcc43c422386fe40745ff87290e461e1c3a2822309563d9c557882d10a1088e7918c6308a2317c40683a483c302747f880c515722a9c5468a6b0852118439c81e1109218bc20b82231f5e12844d78a9b1a8e12b424183c319a107860ea823511a212b411184a11535027606283f7018a02744fb89ff13da0dfc4f8836d03c21c844fc87350c8617547918119095627cc69283e913f50a860d482a0813b0be404e834f88220f7217cc1a901390a762528f7f1c92075a04ec0c5053a0a844c6809d05db0c94403409d853a03141ee83250b623d7446c88c7093a11a41bf88cd1e4a)) (q (ReplayFast.packedGroup 6 0x217a18bc1d1022e0a6c036897885f70c9447142db864e243a0e8c1170ace2b0c08b85671552074467787870e92045c2b38aa9151e12c426d42d78a5a38b214dc1b9051b0ce43dd428b82420bba053c0a721d909d611c861282a70df4666414582a60514177424d868e0d2405e412185b63edc090423584421152115cf5d20f9054608481508443350c22142138cc6183a0d6c5d70bb206b20c4c18908b6118c4344203917a0c9c48641cf8c8e35d20dcc64b022e000a0cec4b1046900160d9800482a303ec019414f88c6116c42f411785ea045a0a3c3410241050e19c82fb206104b6322834b0372088208bc2c703de26342b1864704220bbc7db80b109660dd44dd409383de024a088c4b108be1a4207ec3251156233c84288ca81e30d544c7400d801a080c0a3801101fa0c141648cc103de2fbc2b5892914e22a4c0788397020e213c6cb88d7011e04b2078c56b1c26050c521400d80c6073c3bf874f028e004400680f1029e2b12078c00d00c603f40e7877f033a051c315801101e2045c088815082cb26346608305199205940db848e82231df463e877f0ec2044473b8e50822f129c4ce40f18e9e1d0c08b80f103b63bec0a8c927064e235208bc743006f330418281ef19920b2400ac0e70215003603180fd039e1df4160877f0e9e06740a38011002a26d4494803715060e5c4278117094e3894083800d03b62a8428c837d08922a4c22b828c806f00dc234884f2202045e19388d6806f18ac1fc8a70802b03f40ce8147002200542058037131a330418281ef03c6076c6a08151072e0e9c0cf847b010a045a0cfc8d3064e24920a8ccc1060a11cc0a885b70426315c0cf8732842708b40c68317033f0c9c1a6418d86b2313a08bcc57189e08b429c8358806f004407e862b028e0054880840b19820c140ed82c9191e03cc083861b12a611f452b8c4f07ca298a00ac06301fa073c3be86ef033a051c0088015035e05442df84d5131a18ac660830503de078c0ed82c9011e3adc647837d09de187427a84f7036a063425183a701f619942208457022e0cac18d835d0b2a08ac11684eb006d045e7b084ab019e045c193880f05ae24720c6c2c90216039c485831d06560b543c48479030e315c0c685451889005631588f1064e22ac0cf800d135600544d4419d97de00420c6ca7f07b629b20a3c147135e03f400887e50c562fbc491832711a20c148808cc1059221240f781e301e6041c53e824d19f233bc54d82130942058c1b18e3682a30c1451e414780c603f40e789af156e00440c68a7d028e248c193880311a1051e3be8c7d0efe1d8431581511566051c55a85bb1ca243ac19584ab0636091c2c483a905222a3425b8a9a831b018c07e81cf135e00440c68923064e234410984ab033a1d0a109c77d18fa33ac1958f5b10022a6a0cec7e5009a2a6c4bb81af154d063603180fd039e1df463e87850d1a26bc55b87e30fbe18ac008835304b605445598147156a16ec72890eb0c060ccc300414784a2051c57e41518efa31f43bf87611fa639e41958e1f1569051e2db897f063503f60318147039e1dfc3a7815111b62aec0088327125a06340318011157626e40a381cf01fa0e5c429877d0dde18c43a68c8f0c3a0b5c54b418d86560c6c1288ac9029f1d3477d40fd80c62a1c56689b90c622aec00880fd10a603c40ed814f1d6d0546008880300c62b348808853157603f6543846907b629d2008c011042618c40a8818d13ee0fbc4fe83dd1a921dfc3b080fd06560c6c1238251022227ea0c6c011085206341928fce831b084c008815107420cbc64185b70b7e16ec1918325112a234c57e88d482a3004403188db064a280207ecd490efa31f46418fd31ca216dc4fc8afd13f500460c68063131a00440b1834f04e900460c68151131a084c07e84a7020e00442b583ef05ce2a84197844308ae1f3425b8a92802303f471281db020e06344c682130c6200440ce89fc8023054407e8e2503b6041c164818d131a084c31880111542067675b837d05ce3482008cd490efa31f47d884b7152635243be86ef18fa1dfc3a781db020e18c47b48eb70022323c1be84ef0c3a34846678231083e07e484d8a8e81fb06340a880fd0ad63964550824d19de005454940fd831a05441098d4901fa27cc00a89f081fb35243be8c7d0efe1d3c4c6900b0b6e0a2c5508a8301fa0b340ed8efb158a0ebc033819c81fb03cc07e8e53109d0a2e3be8c7d201616dc19786311ed239441458a9d153e2bf4191891e851718c4197877d18fa394480585b71f62263425b8323123a019c548819d9c72057c1fe418d82a2084c4fb832f00c626340ce84a7020e0d3c54d828b031a1f32145c4b7151906760a8821313ee2adc031898d14fa0a6c54d81631eb63934145819d066201342dd8ab485370c8c14d892282a3084c31880631576051c0a884a7159a26340838e2503b63adc1be82e7088d054654381cf0efe26340a88aa502c609d67ad82831c9a0a2c0ce804d03ad0546391874f083229d40a8837f01e609d21aac32511550d3e20e8f85079a423a141c1631eb603bc0ce8e4c8427018c4dc89b5135e0fc4315898f064623c4141835504250a0e2db85bf0b7626c457e89b2833f269c4da819f134a0a0c1bf80fd080a0b321a6d04911910cfe1db859e863f09fc25784b71515) (ReplayFast.packedGroup 6 0xb9c08881d503ae054c19181e902db15c427d81f102da41720f4c1d7129224dc47e8959144611843bf87390e463a0c07982cd03de33240c5815706e1054e00981e9216229345108a3102a619320f4c32311fe25744bd894d1446054e2b884fb0efe4174391815283ab0b9c00983f7071603642b884fb03e207a482e82cd05b607521c5c405071642c41fc841792120c9c45d438b8a1e0c8c192889b1f0e3b9c44c42e78c8e084417a82eb05de04861a481208223128c4c680df082e0b9c712810703e207bc66482c91a42057c11882170716119c14081111c3a156a20bc0df07b9101620288b9064e241a202c323064a225a1fbc3f712220c9c46043f786460c9445040df83d60b341fb85b10aea0adc7bf80de87ef001c1fb43fd8b62395a1fbc06d07eb192c00643f186f6188c2ae43ef9d3e41b21f2c18708f2315a06dc5750376035406d827504850f3623d8c5686cf004c5648abb06ce2a5a1e3c1af006d0ece0f78053059d0ebe3258ff119ce25a2130ce9704c10d36185834c81630c14210841f01610ad615a8244875b3f2c50f433d84160cf2030c4ab00c10e864a4832711b90e6e5168e8314390d6626d81330956044c0778aef1de22c6a1aac3bd1d0507a60f4801c824f049c212434d891a00b405841bf861606fc164434583de3b7219ec24f03b109a613483a686670d1457a846910e50cc646e8e8311c10bee17d8a2e84d3093c1344197832e39320f9c1f302020b3218dcdb91bca348a189ca031441020e3168082833f03d40cf42db83e241ec07382cc85af0b5c44f8323117d0b5e19282da85a32864199429b857a091412185ed05320d72130c10705a1089e16381e3004a0b2207ac32501e9067e4628327122d03d619188a6809f0cf418d40138c9626342b18013033e000c07a8631044e16cc0f38f4d0a46327c18584ff06fa0b5c71e80f302a2013c2348fe8844f004c0cf864b0006089c2b4834d064633f44fe4227924a2afc11383230535089e3258cfd0005067e0098355033e0d64252909700c6089c13081a9035e07842b38923157627dc2e0833108ae0e6c1898a7c83c3129484b8ab3109607840eb846914fd0d660cf801306aa04f20f2c925064627e20cfc19f00260d5467e83dc833f004c1aa819f0ace07921aac04d0ac608fe2d88a1703d60adc6398273048208fc1858042810718bc31889d08003020c0004261809a26bc2b389b0844f004c1308ab481eb01344d885691369013e53f85691505004e00980f500ca03d4009804d0c96158c6b6800b001a16c472b898d08220adc50b81eb04e6093c7888043074e12cc120847b0c4e15441098613009e110207ac013009a192c07a800d2192089c1ee42b9894e041c4cb8e25088610841d64227809a192c07a8cfd001903d673f801301ea089c22b83130571089e11382b903ae3aea15cc3dd044f004c07a8563072e06561828cc1032a0b240248cc8832b0af46f7830502ca0d640d284810bae184a07ac13d07ba004c3258063027a0e5c23d8def060a32f40c78cc119920b24007828901c5035e0f880d68027004c003801303e203d4009856321c205b686b82cd02da41ea07ac19507b9000607a800083ab014c085419599fa004a088c31b199206542b7409b816e0cf43df401380c60134325800d0c96004c0c384110c963fc40c381b5135a31ac22d886a802701341aa85b100262aec54689af013627dc19787cd096e2a6c1928f5111a1026e4c685631492026c2db85d902222a9c0d2849280270d542d8804d131a158c1d081d500262a1c1d789ee8027013415c8227152e19443bf8723002629d2113c98d009a0d541d081d505721044328877d18fa0ecc1418f7f063e3ec44f8822713e90ece328877f0e460ecc206801308590ece4f888b7071e20aa1d7c3310b6e39d20eac9b9134e26a420881eb059a209c07981d51ca622ac14189aa87432fbc1aac35512460c9c46887431d750d560eb8355006e0f721aac1d706160b1c66483dd131a0c1c16382c900a203dc2598def01620d540248423073a0ecc09240df84e6037c30a439b88d20c8c4154371a1b2259a1b0c47f05990d66054820f08550d560d88482869f11141b884a308f50d362b48928862f064c4ed42d79f1e213a161c0ab05850b06485810a853715a44fc404d833a0132101c14d09d905062d9814083a3054471e41b9804a44820cec1f11205047608e834905d1045e21a89ee809b06743ff8117009a067425181b905363d7406c4117809a06e408b81d10352159c547884b08c60a7206cc0d90405053e0a78e1115dd0ac61588af108c62182158c46908b621ba0cec29b033a27dc0368eb8833b06e4026829b022e159c4fc8a7f151e116c0ce84a505ea44841638e4901e6076c55e896514d9074608b8567053627e40cec32511a50136031804d0ffe0d3c0e8806d01b30c94191889c809b074455381d1056201344418b0b165231ec3bf91210e4620ca026c1d111120b040e8831711120364316898d033a0bd4036832514b623842559011009a136206cc29b143a28b417a80d885630ac47d781d10536294c19288e885630744444834d05620b060ce8aee85633ebc18b81d1064a0b5c47040d9882e12c431682c901e6118473387950e420ac416080d885af12c420b82d702210d3e0e8834d853627da199c87d08ca)))) (q (q (ReplayFast.packedGroup 6 0xe40f8864b08f2213412d80130226054c0b68237047608946a78b7517c62fb45f380c700763b7c343869500d5018657982cd01e60182046c32511c900e6059802b001a004c041864d0efe1d3c01c808d01220fdc0eb8e2a8123004c326877f0e4620e45188a4d071e075c460408d80262c1c4318af3161a39a40ed82cd01e6092a01cc02b152202cc015800d1502004c041864d0efe07ac3918354805702cc00980cb00560034041864d0efe1c8c01c81f1011a06544d3408d8072004c00680830c9a1dfc3b0802b0b6601ec4d889b5011a431414f82471c9501ee2bc823e8073004c00680830c9a1dfc01583f500f600e4078407b8b620adc4d88063135e293c2e089b88073075c4d7402b8196004c03d800d00560c8c492880f123a00e4494402b828616cc04886310056327c1be80771fd100ae0658325012201ec00681430056288c3bf87231e9a16cc0f8823704da091c1aa88e706ae0bea015c63103e2021c7a682370055021e6f085b302ad00ae0158141010e03ac1be83bd1fd1050e1fa807b8122032c511877f0e4602cc03d81430af207c4201837d02d60c941918ccd113505ae2d78528828701ec1ee81cb00f700340658a23047e15e403d83250efa31f43bf876100c6236c73c88d280f707ac006823f0af201ec0488a230efe1c8c0318283059a03cc7418ef1151102460658a230f0a1a343bf87610e9e02cc3258479002600340b9816b0286044c0a9816d046208ec11b82250afe071c4a783230122252a0e3c25b0b66392c1238d4f17c62fb45f38b75038e09e476f80c70d921b3468c86e904020d5c1534173819602cc0e48135039205cc0e481cb819602cc19181e88393003406580b3047e15e413285b114461df463e887b14ee29ec8428063150d0246048891a832b0c8c16683df11ed062e19288ae82d72bd457884f901220d5c0468943048e0a7c7258ad10b660e4478e8aee8287218443284f901220d5c0468813048e0a7c72588550b660e4478e885e826b0c9419188988073044c51187870d721e1434687590c6213e40a1809106ae16e41d8853703f60924370824b026a1a5c01c8ef48197263c03289f1105602cc85880130c9611e4089815302da08c40b5857f0a1e27e4858864d0f0a1a343ac89fd01960b346cb8be282d715e40b5416d9a9e302a0b5c64d0efa31f43bf876113f2018c73c8a0082cb16bc0abc1f7090d032e27c814306ae16e404683b10392097406582a51ebe077a0a9cd4f03fd051e19283231125038617880e0828713e42e181fc8167050c06f80b3094e020c009864d0efa31f43bf87610c960bc408390c908860fd423d81d703c22ad473c80748167050c325814701660fd20a3c4a705e2041c1fe883e82870f740a183fd0379050e1fa800b83da002c71e843f1b75002e788800b01d504de6f085b30a42079c0e840c5808e0312088c46504e1043e74b82b880eb018c55d407380ea01ca086c27d05fd03f64c6848e811716b404540ef85621172075cde101d5037e032814301be019403383970c96388206fc06700ca44040338065072e0c140098bef058e0b2467e839903b603cc326877f0e46037c1e580fd064e249a06fc3a106623a0c193895880f3084417782c901ca051c175406780ca263403c8067060a0b1c66480df078e254a06fc305058e0b2404d81ef03c6115c08380b101c6127c22a8291075e12ec0b240c99b2e0b2203cc06700ca1d0c0328067006e0c1416482c71992026c071849f00f215d467e899c80f3004c0328067006e0c1416482c71992026c071849f0c960f3467e8665032a16d2033cbef00cb088c00640418ae24382006c00d01be1302014c8a9064e23ba006c0df12d207ac16680f3131a01b4003825b01be004c329877f0efa1d3c39187370ec200340b58065022a00a4858839b02a60ca478e8efb09e61b3c02081dd0392072c705861f075210543c086270eaa0c4c3218078805301b40068065002607ac32987870e921ae43bf8723059a03cc00380df0052019c741885f04962712033c98d10da2c8c1ac89ce805307ac166898d001a045419e80df00da019403380130ca61e1c3a4877f0e461d3c07980290c5e3a0c0308f1d0192270c2098bc5095603bc4e040c98ca61dfc3918e830efa31f439b824b10ba4214434864306ca216c6698c7107862152030c013138e092c431402983d60b344c6800d00da019403380130ca61e1c3a4877f0e4603cc06f8a91005227344df882905ba20b403089ca805307ac329877f0e9e3c743b08e191df60b344c68115067a00941af806d00ca1c8c07980290e5e3bc420a86270c860a0c54440298c62010432987870e921ae43be86ef15da1fe442c841309be04cc09b80c907ae043c08680290d021a1419681cb05a9003600981eb0ca61dfc39182cd01e601b4006811113e23a0c4c9824b105d054e5238a211cce28c2088c723064a103474188af0496202207ec8df1d062392006c0df002603f40f582cd00da365c003864b0222192c006411188f61ee460540fd8026037c4c681eb001609a478884b30ca601b407e400d8aea003207ec6270c860c943be8c7d01fa236a06fc0df0222115c40a82d307b9044617380df002604440ea81d702a60b6c858864d0efe1c8c39b816d141628741cd80f3059a07bc664818b02ae43647f042db81be) (q (ReplayFast.packedGroup 6 0x536311850906f60ed424140f18c4600bc10f850906f60edc1da8cb108a6017a048c0911da1011e1fa8144808b050c62a40378b42168c04082e2802700dc0098305008a0b3a009c013006e00745a08047060a0af4122857501e1052617e829a806f004c0f5803681bf13a4698408d860e05241644013811a037c1838e5b036a05343308ff102a6004c0a240df860e0b22048d0990a9e0dd2018c031073d023618382c9058e07ac0ed80470afa15e4188832b036a3fc42ba856301e6018c0a28091050a0d9c1e58cff0b822aca023c0df07c200dc0da8305058e011c046815708e6037c0f8838302a5055e06f8095860a025206fc305058e0d4c02381f101bd02ce17980b281bf037c0064153860a315a00fc02f003e042a03bc01318ad011e0238076829702a405b81ba80bf262c5fa8c5517a63114627805f1885011e18382c703e20c1c02380130c96037c0da837681bf192c06f857e828f191c17583410c8e0a2a0a2c8d9064e24aa0a1c31f04fe0d0c5584111900e0c9c407410989ce11d2081ccf30c820512041cf9301050406121816f06b903fe0da840a81e305ec1ae40ed9ad601c408482ce807710f41644035872e0c2407684571cf6059c32e8661194e032431f803b0bd608cc01a8f93172a2fe40978853108a211c258844f18ba36f462440ed86120e5c07880ed0cba329c31f85eb18b23e4c01acaad159a2a4c7f9803481e311b401d40ed97de436c18482c90876267206bc1510591011e0238076818f214454a80c9060626da059cb4f1606191c48540798c8e01e204dcaf702262722041cff31599011e0da830701063fc4239804715962b3c54a8aaf0b7612c462c8c5513c20f3a041c3070f4e059c653820503b6020c5568aa9119e2ac40108aa703ea0c9c4904083860e1e9c0b382c9194e08142f5866101063e4c62c8101060e06c40f5822d011205640a58cc70381020e1838205194e2b345418ff321fa3162028c2c7059201440e140358962064462e400d801a00d40418397036a02365488a8108b22aaa041c08d11d61044041408d872e0c1c0468095866e1982048ca9115022b247318aaa811b023418382c90202059c09481b101da08b410d823303c60224616814b182a2e3c5e98d3b20f230a2046c47121b62aac5488a8100c62b2473780f3061d00d60068035158e115c184866102ce329c32e88110c4600ec1648bef03c608b41ae8191031e06ec0548e1b0642012424f8235052100d6006803511d62fbc041c327130900d6041806906122cc401a8b4d110e03244f28113197a36345f98ed915c5020e01a8309010619840b38ca70cba18fc2f5822d031a32f46c6406985fa19045a0830900d20d0410d828a8107020c1f0830900ee0b2421d866521b616d2041c083061200d418d408397de436c32a830900ee00d44c682c70592332404d843701f604240b4862703a612cc2868191052101de5f78036806b0c2401a8ca70cba18fc2f58c5900d73e44564403b8612197431181670cc2128c72a86650a3e2fbc2da4035958a0314236803507c200da01ac66f0bd60c242368035019213ac548803b00d626cc089884c80d72fe45f985fd17d500ee11682c6806b0c245a08b4f0c822c0c17e80e5112100360068a58805315942788094801b03b41fb400b801600d44d9400b80d6002c0418035002600a401d8077001a18bc0a14077a162023403b899480d701ac041400b8106024401a800b035203fa046c99308b62652041c091006a002c041899b064a06a445a4083811a00d40058013010602cc317800d216102ce014864f1d661dfc3a780c701660c941bf88ac8107002c009808309e60fcc64740c79322391c4c9408d8122002c01a808d035200a2059c993064a0a5c457409181e200d4325896b0026194c0488035001602cc4cc832501ae22ca059c77f0e4603c40488035001602cc01480c7007503c60488035001603c407fc103005103c600580ff1c7a04f2041c065010502460598035002603c4048802881e303c419288b3115a22d408888ae81e326644c8899b0222264a059c13d052e002a01ac0b3006a03c41fb414388b601de7ab80768207040c71e4035816603c474e803481e3396400540eb891600e401940cb8616388a03bc0771d0500d601a80b307b9031e0fa81f3059a03cc07b8fe706fa03aa059c41100150246005808d82060c2c67d4035806a06a400540358016035c01a406b81ae002a01ac0130c6200d449d864d0efe27dc391836d13dd00d663789f5002600d44ef806a806b002c0468631002619343bf8737094e03fc4f889f713da280425880351a4a27ca046c4a70026018c84b806b8c6219343c3874913fa267c4f6403b8316264a006c3251161002e005803b102a003201dc00d08ae01841ee800b8076002c03582ec807720ac005c00b001a11a4035826500162074006400b80160234251803a811b0034235806b05f2003423589f480d7192c0068457030e0186253826080773d741fa403982be43ca014c147005100ae0f88a0709fe16bc2bc8c9f07120b32006c02b136600ac006883b001a00e401580b313f6207c0f880130c96044c23c815302da15e411b8927158a0b341518d9717d9003601c81f100260034041802b0c9a1dfc39180b30b66018401d8a31059a03cc7788b1d1ea2023201dc0b30056) (ReplayFast.packedGroup 6 0xe4c0d381870026009c01783f5009a0bcc62b402f88160e52013c01300060e4c0d381870afe0c1403c83f5018d00865658a7307fe2aba00cc4a7070d004e0098e49000606bc098401380060c140bb82c880070c14001400d874e0d3a001c013072e000c06a80ec8007004c1cb8003001a16a415e8def1cae195c0c78cbd0f22132c30a90430afa173c23d808500890036163898d001a004c01a81e3004e090c0f880210032035c023802f0092125a013c2bb042a078c01a8019001a000c0098027131a035c01783690076031432484968077156c164809d087e0f640274035858e0034001801303b607bc0f180350076040412181f9051e056c01e8b4f01f602c4171862700930b941ae403b801a00d4001828f0042006474d8046806b078c0068003051e00640098215055e0aec01a80810162035c28483b5017a018c01d8933004f004c1cb8215004d00ee03189870526013a01ac2bb055e08540f180190006004c01a898d0162035c284803b018a24ca01dc50906f60e5c1ce80bd0076198c22081a508f500ee0488df4806b0e5c013cffd0672064c174402183d60ad200cc00d0006004c1cb816702c2196c7858067004e19940f186230c4202bc03780d7055e0aec00c8595076a013c05e401986f632f41d2400d858e07ac0098019072e003200cc16700d20ecc86d801300062b5400c80b11b321214337873d072e0d4c0ed81eb043608b401a808f06ba03246ab803b194e0b2421f866500be06dc24182ab009201cc190859100ae0084060805b07d62e345c18b7b172a01ac5b8405b96fa016c0898b9116f60f4c5c5405b96ee2dcc02d8b788043213c42588490042214a035c17f0141017e0a58cbd032217cc144805e80d30b1c0348013072e07ac006c1f1001a011a034c2c70026000c337839703d607bc0f1821b006a263404783a70192035c2848069146e395432e8ca7029632f465885f3074a017e0a1805f01822e42034c6550c4d009e013866080cf00ec330405f901e210482b8806806b0e5c0344003858e004c00184a3006a017c4c681e31bde0af405880d700d6019c121857d0aea182c04183c11a5a19cc3244083802600ec0354067834a0af46f781e305321204033406b8006004c01a8def057a06dc72b81a500be26340f180d7016207c472a846d09c613ac03382430c0a15d4031864901fa189c1ba850d07f5019e10d827502dd017e1468034807f0a845398a7501121e3a01ec7e50fe21fdc1c087ea806b004c0018bef03e2128c4ce400d8afe086c0a34003858e004c1cb800303e237bc15e814b197a063c3c881bb014602c4006861300c6036c2fa400d8026078c00183971bde063c0dd80a301ae00d41b780b1001a07c42ba803d00c624ca01ec0031bde2fbc6638e70806b004c00183971bde063c0dd80a30162003423d8cbd0f220af40f884410cc6036c308806312dd003600189550afa0522001c013072e00fc01a800d03e2000c2bf803c80af26c44dc89af004226d201fcbef00260e5c03380350cbe051201ac013072e11ec006c64b00260d4c01a800c807b018c04285eb18da020c035402788760b22009c305058e004c720808d00270c14009805700a2030c01f85a91c9237bc163832b031e07c40f781eb01be042408186150c22319c2b185750ba2174c2e78ed1030e1144059803d0216039c0748027012e06dc05384a9093609dc02f40b39086214c424884110a2416c3cc403f860a0b1c05980c3060a015c02881db03e207bc0f181eb01fe040c031810d019e023c088812900d20d740b780950542369c060812f171a2e245c3803f16d504be5cb8b6d07922e6204ac063012904a602b80b303e20c140678128824b132402240cf821a004c182805703de078c06180b301fe11e423a806f036e0d744c6818f09c61954084833b019d043602b810d060a07c40f781eb0166023c20581b7081e32941f681250253061c18a412581860c141ae81f100ae07bc0f181eb00c602cc07f805100d2338c0b78623055604440608b7d17122e545c8805b8a6a016a060c125025204bc5f88bbd01822fe2094cbd3188a030462c4125982a04bc5f2410d89d611d207fc0ff0745033e0868593019d043605e83fb0b1a033a059c305058e015c33780130a0602cc67e81eb008d040e1c680ff805e0a1a067c2c10591030e18282c703de0c1402b82c90216039c1ad831c812b29d45388a6d004229aa044ca7514ce12dc532405b95862a3c25b8a9c80af0c14163801300ae068c0d881b5057a16a41a28305059203dc4c6809705c6410c154879080af078c0f88345060a004c02b805b036a090c03784731fe202244c681b103460d341ae8509053205bc05e809d073a0ed42ab86230249022618281e300de07c474d808880df0bf4337810080b7015c0f88305042a016c03781b506b63fc41648139012a0f8c1fa89b6812b07c40e780898006054a037ce3b00b7025402bc1eb03e20c1410d80570afe0b2409c9047008d015e182822d036a086c0f581e303e20d1400980ff0cde040c0d8835d131a0d343d38ce3070e329c017821f0a1202240d18129029a32cc1d28dbd1da209ec1e885a70cc60c64067814318a2015c02d80c317222f2c03740c38d2e30445ea8bf718ba30bc0bf80c280af01cc6098c1d17022f246078be9184e0f1402b817f0219))) (q (q (ReplayFast.packedGroup 6 0x3cc166822f172e04ac4284025886a3b34393872109e21d4c63e851300de14c403540238ca21dfc39183ad1fd23bc405d401d801e000c02380110b5221ec00080c30616007407982cd03b6008c6a081e48047030403a401d93c619443bf8723016a381c1dd8fe88037011c00885a910f6003c00d82c5046208a401c86130a121e441f3859e803700442d48001001e263418682cd017e03e406282e30b3e1924799400da0f601c407140018022000400681eb056e16c4166817504e5003600080110046263409e81ad002215d400180230146156c000813d094a003c1868e7f00160c2c00682c500720a04050400d827a06841664001802215d44c6800f0616000400681eb056e16c413982cd0086012c12085510472152c13482c0801b000c011800f061a002c0444001802215d400082b704263d72000c023002215d44c6800f06160c3400180a30ab6009402480011cae16bc048801d0062393403c804501c600b400d8ad5001901e614884bb09c212d43094031817200c4038401d894639541108d54800300442ba80030046028c2ad800b001e0c2c186801d058a40e40004071816e096474f40498006003c18581bc803b0b3400e801f00f20e7a012c0110aea261a011c00f002215d42e680d3130e08741098e488023008c007830d00060124005801114ba2d9c4f58b6303362d7c80584f90f261d8476390e70151008e06480708023000c024800b001e0c3456780490006003c18680c7019200440f880bf131a0b3407c84950166008c04180ab01320092041c003001e0c3400881f10092263405980c7017e0b3407c84950192008c005819b0bd6020c06781f1017e0b3407c90c90006002c18690d7071202340e2817d090a0da460d8ac714e60eac55140238016066c01a80230ac63b2c04680cf865e268a064c01103e24324024800f06160c340018c790082001c33190d7027a41ec03c817d02ba11e426981cc818f02cc00180490016003c18684328157093c054408d9fa61e5c34690f11255020e0058ecc80e300440f882cd0092003c18580030ae201040038053142a028c1c28f11010610e4867855b015601c404640b380060124005800f061a27fa024c003001e0c3400980c71d92031c00881f1059a03cc0018049001e0c2c4f189fd0166223c06480c321922d1467c8b1681930c9447640b38006004402c81f1059a13f405980c70092278c7cc85630c9e27f43be8c7d00260c8c029890120160c942db88a31c6a03e424240c781920c8c001800f061a00440248059002607c416684fd01660c2c7cc8563018e24aa064c003001e0c341858011009201640f88f990ac6004c16684fd016627fc063c05313c6193c3c2868d018e280406484851c6a16dc878892c819303e407a40c793c6193c3be8c7d0f0a1a3406480c721e2402c47840c98c9e1dfc391805301e60df406880c719060cac18e80e700660e1440e8116818f014c2db85bf1c6a121407c82d6815307ac166800307de0c8405482ad04d605c46f340c5931a003c00182c5020a03e401282e30165030e0b1819706e503064af8fe112ee24ba01cc2cd03de078c4c6800308fe00e424540bb86fe2b5a05ac2d100ed004e00181eb04a2004c20040b38306095c10483ee80771dfc3af80d900760b5a058c9751c9a066418e40af8a0e0cf2053c00b1269020e04189e11ff6081c14880448147083c66a83ee813b26340128503013902663248d2c80270ab41f74011813207ac16680110006068400940a1830e075c49a4099801e0c3400183f51d7d01e605d807920b102361b48003131a023404c84b3073e076412982c3048102761058182812b0c34001844c8123188c0c0811e811f002c226405580aa2232044d12f114a0c9448a40138026003c185830d01120046007830d00060042046c98d02a20d82009c00f061a0c2c7be847d0025022623d8060809307c42b88f98801f0b2402480030342003a042c3230f79020e05d8ced207d02060b184a108460edc24c400f8092396c09e82c91cba37cc0018475030a42bc03c800f06e6049203cc0bb202501de4af8ef11fc101660f8805880e714141f8406f95862b3c2b3807480d719b43359081126212bc80589dc80d30edc1bd406785461dca02fc75f01b210141ed8135082d016e17b87bc80af0cac06c819f0ebe2e1416b405593d6044c59a401180221132027c6330169012672d804780060f72022c1691c9900f643a887f10ce2204442885704be2232013cf7d08ee1324013402f805e2d4201dc74f1f6500860108ae4805f2c1456e8b4900522d2a013cc55128e037415984ad166d00865888b5d00522d6200ccb3516a201545a1400191b229cc5428851000224aa009c387005d000e00181af000600640d38309002637cc23a401980260cd4001401380060084184866102ce0b24009851d1ce5004e01083090cba19840b380130cbe08b4164800302ee0d743328175035639ec4c683e903d606bc0d38107030a076c00c840b0b6a03c465982a1012900860138003003207c401380030032043c66581a7030e00ec0098b411f32048c18281af004100ee0018305004e006428d851f000639cc1674019803209841c34021881601dc0108850806b1494166850109fe0092013ccfd004d008654a89b7004208f2017c3f5005d009e00181af0006) (ReplayFast.packedGroup 6 0xb8c01f85a900fa02b42e78983057e1274306403f802a00ac0198005061a006c162803b020e0c2c7be80f30006002c014c0291d8d00ee7cc8087027900ae00a803305ea0b1400d80010056021c031403595fe026c5698b0f075615942dc8c0520ce3032016cb0915be2c9c4408b5916aa2cf41d58eef09f21c9c390875d0e6a162c83090d8805700b400a8033020e0bd4000802b006a12f45758fa51f4e305c08c4035802a00cc162801b131a00d41be81071f3200ac17a8d9d01e60c2c186800500060efc02d8047008620f452a8a131482296401f803a808f2b9c5af805513122d0c58a8b63086a0eac27c872717c21c5c3ae826280873aac7668eaf064610d449f8985007f1c9c1d58fba80730adc01c403b946a3bbc512403783e2018a019c2cd03e200b200ac02d002a00cc00d85b30a4604dc64f8621143500ce02e80148017002c52e401b9ee200cc01b8231046e006c01ccf5d0b6205e4139401b861a15fc7b88037006608dc00d8140806f001404a4033800a0c340018ebe806300140444029864624fc4c08951005225f2011c00502890056002830d0289002e528881714aa284c0148a24800b000c002806d001607ac00a82cd003f38e40b880cc802b0014001806d001607ac00a808b0096033200dc1791b75005602e8005800a067400281f10006002c27e8f9900b2034400082c701960b341128053030600546658a151bbe121471a8671215d00561c28150801334b47bd4005800600b400280090aea01942e685a904de0b6400786470422308a004c02d00360014753828500120b1c0f1898d03de076c0268003002a37cc67283a7003e008c22b82e11caa0df475a402381b219343bf874f079639a455e401f800a006c004802d1d4e0b1c164898d03de078c00a8df3001a339424f83a7050a076c026864b0006008c23d864d08821dfc1be80d91b120fda00ac009005a1364016801b000a3a9c00482c703c601c41648cc901ce26340f7803303b601340018015001a0d8c1c3801f1a9a00c43058409080e093405e822b05d204ec10640319992039c6a682031b7a124425d837b0c4223ec0d9824c803f0a143258ff1003e0362011cce512d1007e326877f0e461d3c1e58e6916562b8480e8b0c8013002400285a9005a000c01c802d00360024026864b030e11e462b803b005a006c0188023006e00240f78005000608b400f403b8c9600b400d8031004600240c382c901e60a140ed80050b520134001887b008a19343bf874f0e46012405a401f8c96061c1c382c90b52013481c801f002a014418e82ef06560d241a38621037a120481282a9077200fa01bc009000a16a40168003006e00e66f98e57037900de011821b0012006c026802d0c960f92004c02d19ca008c00d8faf03de078c0188005005a192c01d80f7001226340df811d05c600dc04b8ed1070e392402381b3095100de171811d0b5200e401b859f04aa0ed405e84b506a23fc42398124801300ec07b8023003607bc0f18005005a085410d80430ba203dc4c682e3037e3ebc2d48e490c2a3b441c3804709521024004824d0639011e1b18068808707bc4c682e3037e078c00285a9005a00e42cf8f3305ca002418e4039806e01fc171833f006500c6002801b005a3a9a011c02d058d001601680051be6011a002c023003600b400180310c8e084403285031b9a000c03282110c8e140c4b182eb0c962634163847f06ea3fc42b085e1000900c6011802d000600c402183d5009d00c6018802300062052018c01b0c8a008c22b802d1f5e024c01c80f700620b2a027c64b0312053c40b87bd0666019c0774045931a020411340438006006c7d783dc807700b416440318236276410c81548047006c0168003004600c4323821100ca140c6728dcc806300b401182c703b6006c6f9804d000600ea011c01b005a00c47d780230c8e0844823812105d5008e00d802d00620b1c0f181db224203cc7d78003131a06e4022804d0046075c0be80430efe1c8c03b4023809a0204142802280931454734861b0e4610bc1d640458c8a3fbc1a5831680873c5478f8b56807700ec31682d6807700ec3264039858e263409640238046257c16f8fe0804719443bf874f1cd2008a018c00300bd00b617a801a804b263408280f905c60b1432185df013a0dd480182250aad006e0318000802f142432185df06ea400c10d855680272bac0b180170c4d00461188217052900060088001003601ec007830d0002006c009800300162634012828303d6004415b85b104e60b340b8831d065600b450b8247159e2b1c0278ac0805b2d6456f8b5516b6268459e40258036000c009800f061a023a00dc98d0022011c00d81f10af2059200dc0470002003c186801b020e038404c803880370044023801b027a000c007830d014e0a7418581868037011c0008003001e2634008830d0b52030c43d801b1c4a038403081db03c607bc075837d06de34b41b584570c52167c2db8025126a00b43c9806b159d00b63a7851709e23b32012c6510efa31f40128d41158627e480589b0804b19443be8c7d00ea3f846a9892e8037011c00885a910f6003c185830d1efa006a00ecef1086a0dfc56c401b803a003c18680470006030c00885a910f6000418580b108fa0e1c00d85b70ba63aac1f78c73126a12fc5ff8c19004a)) (q (ReplayFast.packedGroup 4 0x2634133887b002207c400b85b48023002c43d898d04ce0b1c02080250b69003e000800b0046001e0038062801b002c0008643131a0b2416681e303d600441188217199200340af847f092e0dd47998072801b000c16681eb0061002e00a800d058e0b2472c80f90016007c00c800e8017005472d800d09b2005400f800d1be60b1c0f880051cb60b240798e590006011400585a910f6009a005c00b010a00a200cc6410cb6086c4b8400d802a007c0078e5b000a000c00c8015058e396c006801f001e07c40ed800500060224320805711f500661808088801b007400a801f001e0b1c0f7898d001a0b2400d8641014a03dc00c401d802a0b1c0f781e30592001472d801d0289003600a82c71cb60b240f881db0006006c00f800f06021904006809f01c6015c18e400d803e0054163801b0592078c0f78e5b001a007400c800e803f005401b82c6803b263407d83a705c6189c837863d0001006e00a8e5b0045006632080510e75005600d82f500020c2c1868005002a00cc07982c51b3a041c082898d005600ec01f801f003a00e400c401d89422bac0b1832106f2093c1b240199efa00bc01e802d003a2b9c5a18b630756006200ec021006a007439587230d761d14099899f137900fe01582f500020054019881b131a03e4082801b027a) (ReplayFast.packedGroup 2 0xc002800b000201b417a86470422411c16480e512e23ebc09f865f011100060058001000e0c347ce400780160004321898d001a003c08a8105000e058c250801306ca078c05781270279001e00580010c8600344c6800f022a189c07c81070012109c0038015002204f200ac00b004a005c16340118016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26163 : (runProg 6 (evenMask 217) (s26163,get4 s26163 0) p26163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h90 h93 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26163 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4630,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R Z5597 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2052 u36 36),Z7270,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4892,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5668 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,Z3317⟩,⟨⟨(R u90 Z480 90),Z5219,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u84 Z1429 84),Z5767,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2542 121),Z3644⟩,⟨⟨(R u7 Z719 7),Z5305,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u36 36),Z6815,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2719,Z3860⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4781,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1003 84),Z5613,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2119 121),Z7623,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z317 7),Z4933,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1191,(R (R Z5684 u36 36) u100 100),Z1191,Z1191⟩,(R u126 Z2384 126),Z3382⟩,⟨⟨(R Z541 u107 107),(R (R Z5251 u36 36) u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5795 u107 107),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R Z2607 u122 122),Z3707⟩,⟨⟨(R u80 Z788 80),Z5441,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1814 u100 100),Z6887,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2767 u125 125),(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4838 u36 36) u100 100) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),Z5630,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2183 u122 122),(R Z7743 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),Z4987,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,(R (R Z5700 u36 36) u100 100),Z1228,Z1228⟩,Z2435,Z3445⟩,⟨⟨(R u80 Z577 80),(R Z5267 u102 102),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1585,Z5833,Z1585,Z1585⟩,Z2645,Z3757⟩,⟨⟨(R u80 Z809 80),Z5465,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1923,Z6911,Z1923,Z1923⟩,Z2836,(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5652,Z1079,Z1079⟩,⟨Z2249,Z7808,Z2249,Z2249⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5023 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z5743 u102 102),Z1377,Z1377⟩,Z2485,Z3521⟩,⟨⟨Z632,(R Z5283 u107 107),Z632,Z632⟩,⟨(R u1 Z1663 1),Z5868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,Z3803⟩,⟨⟨(R Z887 u20 20),Z5498,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),Z7209,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2863,(R (R Z4490 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z944 84),(R Z5601 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2076,Z7287,Z2076,Z2076⟩,Z2914⟩,⟨⟨Z294,Z4899,Z294,Z294⟩,⟨(R u7 Z1149 7),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2320 u46 46) u61 61),Z3322⟩,⟨⟨(R u90 Z486 90),Z5237,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1433 90),Z5777,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u121 Z2550 121),Z3651⟩,⟨⟨(R u7 Z725 7),Z5310,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6841 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z2743 u54 54) u61 61),Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4804 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1007 84),(R Z5617 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2136,(R Z7648 u28 28),Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u71 Z321 71),Z4953,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R (R Z5688 u36 36) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2396 u102 102),Z3388⟩,⟨⟨Z546,(R (R Z5255 u36 36) u100 100),Z546,Z546⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R Z5806 u107 107),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,(R Z2612 u122 122),Z3713⟩,⟨⟨(R u80 Z797 80),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1871,(R Z6891 u28 28),Z1871,Z1871⟩,(R u126 Z2800 126),Z4022⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4843 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),Z5636,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2188 u122 122),(R Z7753 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u7 Z341 7),(R (R Z4992 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5704 u36 36) u100 100),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R Z2448 u107 107),Z3488⟩,⟨⟨(R u80 Z583 80),Z5271,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u93 Z1591 93),Z5841,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2651,Z3762⟩,⟨⟨(R u1 Z817 1),Z5471,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,Z6968,Z1937,Z1937⟩,Z2849,(R (R Z4424 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4867,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1103,(R (R (R Z5656 u36 36) u100 100) u102 102),Z1103,Z1103⟩,⟨Z2258,Z7823,Z2258,Z2258⟩,Z3231⟩,⟨⟨(R u65 Z422 65),Z5046,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u89 89),(R Z5752 u102 102),(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u80 Z2495 80),Z3547⟩,⟨⟨Z647,Z5287,Z647,Z647⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2671,Z3821⟩,⟨⟨(R u90 Z899 90),Z5505,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2010 71),Z7224,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2868,(R (R Z4495 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4773 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R Z5605 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2081 u100 100),(R Z7359 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z304 7),Z4903,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3341⟩,⟨⟨Z500,Z5243,Z500,Z500⟩,⟨(R u84 Z1437 84),Z5784,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2576,Z3670⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5432 u102 102),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1765,(R Z6845 u28 28),Z1765,Z1765⟩,Z2749,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4829 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1011 84),(R Z5621 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2160 u58 58),(R Z7696 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z327 71),(R Z4957 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1215 84),(R (R Z5692 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2407,Z3425⟩,⟨⟨Z561,(R (R Z5259 u102 102) u107 107),Z561,Z561⟩,⟨Z1563,(R Z5811 u107 107),Z1563,Z1563⟩,Z2622,Z3719⟩,⟨⟨(R u80 Z801 80),(R (R Z5449 u36 36) u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1897,Z6895,Z1897,Z1897⟩,(R u126 Z2813 126),Z4046⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4847 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),Z5641,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2207,(R Z7760 u28 28),Z2207,Z2207⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4996 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5708 u102 102) u107 107),Z1341,Z1341⟩,(R Z2452 u107 107),Z3498⟩,⟨⟨(R u80 Z590 80),Z5275,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1604,Z5850,Z1604,Z1604⟩,Z2657,Z3778⟩,⟨⟨(R u65 Z843 65),(R Z5476 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z6996 u28 28),Z1977,Z1977⟩,Z2854,Z4462⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4872 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1127 u94 94),(R (R (R Z5660 u36 36) u100 100) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2287,Z3255⟩,⟨⟨(R Z436 u89 89),(R (R Z5210 u36 36) u100 100),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1393 u89 89),(R Z5756 u107 107),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u57 Z2509 57),Z3602⟩,⟨⟨Z683,Z5291,Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z6754 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u84 Z2696 84),Z3827⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u71 Z2018 71),(R Z7250 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2875,(R (R Z4504 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4777,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),Z5609,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2089 57),Z7608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z312 7),Z4927,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R (R Z5680 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2346 u125 125),Z3355⟩,⟨⟨Z519,(R (R (R Z5247 u36 36) u100 100) u102 102),Z519,Z519⟩,⟨(R u93 Z1487 93),Z5788,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2586 u54 54) u58 58),Z3689⟩,⟨⟨(R u71 Z748 71),Z5436,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),Z6874,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2758,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4834,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1015 84),Z5625,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2171,Z7723,Z2171,Z2171⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z331 71),(R Z4980 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1223,(R (R Z5696 u36 36) u100 100),Z1223,Z1223⟩,Z2427,Z3437⟩,⟨⟨(R u80 Z573 80),(R Z5263 u102 102),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u93 Z1580 93),Z5817,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2640,Z3737⟩,⟨⟨(R u80 Z805 80),(R (R Z5453 u36 36) u100 100),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1919 u102 102),Z6899,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2826,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4859 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,Z5648,Z1072,Z1072⟩,⟨Z2243,(R Z7765 u28 28),Z2243,Z2243⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5000 u36 36) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1372,(R Z5730 u102 102),Z1372,Z1372⟩,(R (R Z2475 u46 46) u64 64),Z3505⟩,⟨⟨(R Z620 u29 29),(R Z5279 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u80 Z1638 80),Z5858,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2661,Z3789⟩,⟨⟨(R Z859 u89 89),Z5486,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1987 7),(R Z7000 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2858,(R (R (R Z4478 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5664 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2292 u100 100) u107 107),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u90 Z472 90),Z5214,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),(R Z5760 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u57 Z2518 57),Z3620⟩,⟨⟨Z696,Z5298,Z696,Z696⟩,⟨(R u65 Z1704 65),Z6763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u84 Z2705 84),Z3833⟩,⟨⟨Z917,(R (R Z5593 u36 36) u100 100),Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z7256 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2884,(R Z4553 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4634,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R Z5598 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2053 u36 36),Z7278,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z267,Z4893,Z267,Z267⟩,⟨(R u7 Z1145 7),(R (R Z5669 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2316 u46 46) u61 61),Z3318⟩,⟨⟨(R u90 Z482 90),Z5220,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1430,Z5768,Z1430,Z1430⟩,(R u121 Z2544 121),Z3645⟩,⟨⟨(R u7 Z720 7),Z5307,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u36 36),(R Z6829 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2735,Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),Z5614,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2126 121),Z7627,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z318 71),Z4934,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R (R Z5685 u36 36) u100 100),Z1197,Z1197⟩,(R u126 Z2386 126),Z3384⟩,⟨⟨(R Z543 u107 107),(R (R Z5252 u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5796 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R Z2608 u122 122),Z3708⟩,⟨⟨(R u80 Z790 80),Z5442,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6888,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z2769 u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4839 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1021 84),Z5631,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2185 u122 122),(R Z7744 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z337 7),Z4988,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,(R (R Z5701 u36 36) u100 100),Z1232,Z1232⟩,Z2437,Z3446⟩,⟨⟨(R u80 Z578 80),(R Z5268 u107 107),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1586,Z5835,Z1586,Z1586⟩,Z2646,Z3758⟩,⟨⟨(R u80 Z810 80),Z5466,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1925,Z6912,Z1925,Z1925⟩,Z2838,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R (R Z5653 u36 36) u100 100) u102 102),Z1082,Z1082⟩,⟨Z2252,Z7812,Z2252,Z2252⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z398 1),(R Z5024 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5747 u102 102),Z1384,Z1384⟩,(R u80 Z2487 80),Z3524⟩,⟨⟨(R u93 Z635 93),(R Z5284 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1666 1),Z5869,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,Z3805⟩,⟨⟨(R u90 (R u84 Z892 84) 90),Z5502,(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R u7 Z1996 7),Z7211,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2864,(R (R Z4491 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4769,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R Z5602 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7288,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2916⟩,⟨⟨(R Z295 u102 102),Z4900,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2323,Z3326⟩,⟨⟨Z488,(R Z5238 u107 107),Z488,Z488⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5778,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,(R u121 Z2551 121),Z3661⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5311,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6842 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z2744 u54 54) u61 61),Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4826 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R Z5618 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2145,(R Z7651 u28 28),Z2145,Z2145⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4954 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1208 u20 20),(R (R Z5689 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2401,Z3390⟩,⟨⟨Z548,(R (R Z5256 u36 36) u100 100),Z548,Z548⟩,⟨Z1553,(R Z5807 u107 107),Z1553,Z1553⟩,Z2613,Z3715⟩,⟨⟨(R u80 Z798 80),(R (R Z5446 u36 36) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1879,Z6892,Z1879,Z1879⟩,(R u126 Z2803 126),Z4026⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4844 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5638,Z1046,Z1046⟩,⟨Z2194,(R Z7754 u28 28),Z2194,Z2194⟩,Z3071⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5705 u36 36) u100 100),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,(R Z2449 u107 107),Z3489⟩,⟨⟨(R u80 Z584 80),Z5272,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u93 Z1592 93),Z5845,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2652,Z3763⟩,⟨⟨(R u1 Z819 1),(R Z5473 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6987,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2850,(R Z4426 u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4868 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1123 u94 94),(R (R (R Z5657 u36 36) u100 100) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2261,Z7837,Z2261,Z2261⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),Z5052,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u89 89),(R Z5753 u107 107),(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R u80 Z2498 80),Z3550⟩,⟨⟨Z652,Z5288,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z6721 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2677,Z3823⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z5506,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u71 Z2012 71),(R Z7238 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2872,(R (R Z4496 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4774,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z5606 u102 102),Z969,Z969⟩,⟨(R (R Z2082 u100 100) u102 102),Z7585,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z305 7),Z4922,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2342 u125 125),Z3351⟩,⟨⟨Z503,Z5244,Z503,Z503⟩,⟨(R u84 Z1438 84),Z5785,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2581 u54 54) u58 58),Z3671⟩,⟨⟨(R u71 Z742 71),Z5433,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u36 36),(R Z6846 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2751,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1012 84),(R Z5622 u107 107),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7708,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z328 71),Z4959,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,(R (R Z5693 u36 36) u100 100),Z1217,Z1217⟩,Z2408,Z3427⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5260 u102 102),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1571,(R Z5812 u107 107),Z1571,Z1571⟩,Z2623,Z3722⟩,⟨⟨(R u80 Z802 80),(R (R Z5450 u36 36) u100 100),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1908,Z6896,Z1908,Z1908⟩,(R u126 Z2816 126),(R (R Z4074 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4848 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),Z5642,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2210,(R Z7761 u28 28),Z2210,Z2210⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4997 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5715 u102 102),Z1358,Z1358⟩,(R Z2453 u107 107),Z3500⟩,⟨⟨(R u80 Z591 80),Z5276,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1606,Z5852,Z1606,Z1606⟩,Z2658,Z3780⟩,⟨⟨(R u65 Z847 65),(R Z5477 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z6997 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2855,(R (R (R Z4470 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4873 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5661 u36 36) u100 100) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2289 u100 100) u107 107),Z3256⟩,⟨⟨Z440,(R Z5211 u102 102),Z440,Z440⟩,⟨(R u90 Z1421 90),(R Z5757 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u57 Z2512 57),Z3609⟩,⟨⟨Z685,Z5292,Z685,Z685⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2697,Z3828⟩,⟨⟨(R u90 Z907 90),(R (R Z5590 u36 36) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2019 71),(R Z7252 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2876,(R (R Z4506 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1000 84),Z5610,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2095 57),Z7612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z314 7),(R Z4928 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5681 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2347 u125 125),Z3357⟩,⟨⟨Z522,(R (R Z5248 u36 36) u100 100),Z522,Z522⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5790 u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2598,Z3690⟩,⟨⟨(R u71 Z749 71),Z5437,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z6879,Z1791,Z1791⟩,Z2761,(R (R Z3927 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1016 84),Z5626,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2175,(R Z7737 u28 28),Z2175,Z2175⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),Z4981,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),(R (R Z5697 u36 36) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2429,Z3439⟩,⟨⟨Z574,(R Z5264 u102 102),Z574,Z574⟩,⟨(R u93 Z1581 93),Z5821,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2642,Z3738⟩,⟨⟨(R u80 Z806 80),(R (R Z5455 u102 102) u107 107),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1920 u102 102),Z6900,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2827,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5649,Z1076,Z1076⟩,⟨Z2245,(R Z7766 u28 28),Z2245,Z2245⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5001 u36 36) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1373,(R Z5731 u102 102),Z1373,Z1373⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3506⟩,⟨⟨(R Z625 u29 29),(R Z5280 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u80 Z1640 80),Z5862,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2662,Z3799⟩,⟨⟨Z864,Z5488,Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7043 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2859,(R (R Z4482 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5665 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2293 u100 100) u107 107),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u90 Z476 90),Z5215,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u84 Z1425 84),Z5761,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2535 121),Z3633⟩,⟨⟨(R Z703 u94 94),Z5299,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,(R Z6769 u28 28),Z1706,Z1706⟩,(R u84 Z2707 84),Z3854⟩,⟨⟨Z932,(R (R Z5594 u36 36) u100 100),Z932,Z932⟩,⟨Z2024,Z7266,Z2024,Z2024⟩,Z2885,(R Z4598 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4638,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5599 u102 102) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2055 u36 36),Z7281,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2905⟩,⟨⟨Z270,Z4896,Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R Z5670 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2318 u46 46) u61 61),Z3319⟩,⟨⟨(R u90 Z483 90),(R (R Z5235 u36 36) u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5772,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,(R u121 Z2547 121),Z3647⟩,⟨⟨(R u7 Z722 7),Z5308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z6835,Z1746,Z1746⟩,(R (R Z2740 u54 54) u61 61),Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1005 84),Z5615,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u121 Z2128 121),Z7628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R (R Z5686 u36 36) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u126 Z2390 126),Z3385⟩,⟨⟨(R Z544 u107 107),(R (R Z5253 u36 36) u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5800 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R Z2610 u122 122),Z3710⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6889,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R Z2770 u125 125),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1022 84),Z5632,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2186 u122 122),(R Z7750 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z338 7),Z4990,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1328 90),(R (R Z5702 u36 36) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2441,Z3447⟩,⟨⟨(R u80 Z579 80),Z5269,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1588,Z5836,Z1588,Z1588⟩,Z2647,Z3759⟩,⟨⟨Z811,Z5467,Z811,Z811⟩,⟨Z1928,Z6913,Z1928,Z1928⟩,Z2847,Z4338⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4865,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1084 30),(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2254,Z7813,Z2254,Z2254⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z5025 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R Z5748 u102 102),Z1385,Z1385⟩,(R u80 Z2489 80),Z3545⟩,⟨⟨(R u93 Z641 93),Z5285,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1672 1),Z5871,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2667,Z3806⟩,⟨⟨(R u90 Z895 90),Z5503,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1997 7),(R Z7217 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2865,(R (R Z4492 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4771,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R Z5603 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7292,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R Z2925 u128 128)⟩,⟨⟨(R Z296 u102 102),Z4901,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2325,Z3335⟩,⟨⟨Z496,Z5241,Z496,Z496⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5779,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,Z2556,Z3663⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5312,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1762 u100 100),(R Z6843 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2746,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4827 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1009 84),(R Z5619 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7693 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z325 71),(R Z4955 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R (R Z5690 u36 36) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2402,Z3422⟩,⟨⟨Z550,(R (R Z5257 u36 36) u100 100),Z550,Z550⟩,⟨Z1558,(R Z5809 u107 107),Z1558,Z1558⟩,Z2619,Z3716⟩,⟨⟨(R u80 Z799 80),(R (R Z5447 u36 36) u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,(R u126 Z2807 126),Z4030⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4845 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u29 29),Z5639,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2196,(R Z7757 u28 28),Z2196,Z2196⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z4994 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5706 u36 36) u100 100),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,(R Z2450 u107 107),Z3491⟩,⟨⟨(R u80 Z585 80),Z5273,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u93 Z1594 93),Z5847,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2655,Z3775⟩,⟨⟨(R u1 Z823 1),(R Z5474 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6993 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2852,Z4430⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4870 u107 107),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1124 u94 94),(R (R (R Z5658 u36 36) u100 100) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2280,Z7851,Z2280,Z2280⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),Z5055,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u89 89),(R Z5754 u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R Z2501 u128 128),Z3551⟩,⟨⟨(R u80 Z679 80),Z5289,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1694 65),Z6727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2689 u20 20) u36 36),Z3824⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5587 u36 36) u100 100) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2013 71),Z7244,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2873,(R (R Z4498 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4775 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R Z5607 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,(R Z7593 u28 28),Z2083,Z2083⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z306 7),(R (R Z4925 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2344 u125 125),Z3352⟩,⟨⟨Z514,Z5245,Z514,Z514⟩,⟨Z1439,Z5786,Z1439,Z1439⟩,(R (R Z2582 u54 54) u58 58),Z3672⟩,⟨⟨(R u71 Z745 71),(R Z5434 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),(R Z6847 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2755,Z3883⟩⟩,⟨⟨⟨Z35,Z4831,Z35,Z35⟩,⟨(R u84 Z1013 84),(R Z5623 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7714,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z329 71),Z4960,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R (R Z5694 u36 36) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2412,Z3428⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5261 u102 102),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1574 u29 29),(R Z5814 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2632,Z3733⟩,⟨⟨(R u80 Z803 80),(R (R Z5451 u36 36) u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1909,Z6897,Z1909,Z1909⟩,(R Z2821 u102 102),(R (R Z4076 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4849 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),Z5645,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2212,(R Z7763 u28 28),Z2212,Z2212⟩,Z3105⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4998 u36 36) u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1363 u28 28),(R (R Z5723 u102 102) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2454,Z3501⟩,⟨⟨Z596,(R Z5277 u107 107),Z596,Z596⟩,⟨(R u30 Z1608 30),Z5855,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2659,Z3782⟩,⟨⟨(R u65 Z849 65),(R Z5480 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z6998 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2856,(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4874 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R (R Z5662 u36 36) u100 100) u102 102),Z1129,Z1129⟩,(R (R Z2290 u100 100) u107 107),Z3257⟩,⟨⟨Z453,Z5212,Z453,Z453⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5758 u107 107),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,(R u57 Z2515 57),Z3611⟩,⟨⟨(R u80 Z689 80),Z5294,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),Z6760,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u84 Z2699 84),Z3829⟩,⟨⟨(R u90 Z908 90),(R (R Z5591 u36 36) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2021 71),(R Z7253 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2877,(R (R Z4510 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4779,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),Z5611,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2115 121),Z7620,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),Z4931,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5682 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2377 126),Z3359⟩,⟨⟨Z525,(R (R (R Z5249 u36 36) u100 100) u107 107),Z525,Z525⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5792 u107 107),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2599,Z3691⟩,⟨⟨(R u71 Z751 71),Z5439,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1803,Z6884,Z1803,Z1803⟩,Z2764,Z3974⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z5628,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2177,(R Z7738 u28 28),Z2177,Z2177⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z333 71),Z4985,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1226 84),(R (R Z5698 u36 36) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2430,Z3441⟩,⟨⟨Z575,(R Z5265 u102 102),Z575,Z575⟩,⟨(R u93 Z1582 93),Z5826,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2643,Z3739⟩,⟨⟨(R u80 Z807 80),(R Z5462 u102 102),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1921 u102 102),(R Z6907 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2828,Z4222⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5650,Z1077,Z1077⟩,⟨Z2246,(R Z7767 u28 28),Z2246,Z2246⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),Z5015,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R Z5736 u102 102),Z1375,Z1375⟩,(R (R Z2479 u16 16) u64 64),Z3517⟩,⟨⟨(R u93 Z628 93),(R Z5281 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5864,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2663,Z3800⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5492,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1992 7),(R Z7133 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2860,(R (R Z4486 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5666 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2294 u100 100),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u90 Z478 90),Z5216,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1427,Z5762,Z1427,Z1427⟩,(R u121 Z2538 121),Z3635⟩,⟨⟨Z705,Z5301,Z705,Z705⟩,⟨Z1712,(R Z6808 u28 28),Z1712,Z1712⟩,(R u84 Z2710 84),Z3858⟩,⟨⟨Z935,(R (R Z5595 u36 36) u100 100),Z935,Z935⟩,⟨Z2030,Z7267,Z2030,Z2030⟩,Z2888,(R Z4619 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4739 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5600 u102 102),Z943,Z943⟩,⟨Z2064,Z7283,Z2064,Z2064⟩,Z2910⟩,⟨⟨Z290,Z4898,Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5671 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2319 u46 46) u61 61),Z3321⟩,⟨⟨(R u90 Z485 90),(R Z5236 u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1432 90),Z5775,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u121 Z2548 121),Z3649⟩,⟨⟨(R u7 Z723 7),Z5309,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6840 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z2741 u54 54) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4801 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),Z5616,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2131 u107 107),Z7631,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z320 71),Z4936,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),(R (R Z5687 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u126 Z2393 126),Z3386⟩,⟨⟨(R Z545 u107 107),(R (R Z5254 u36 36) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5805 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2611 u122 122),Z3712⟩,⟨⟨(R u80 Z796 80),(R (R Z5444 u36 36) u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1817 u107 107),Z6890,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2771 u125 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4842 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5634,Z1023,Z1023⟩,⟨(R Z2187 u122 122),(R Z7751 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4991 u36 36) u100 100) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5703 u36 36) u100 100),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,Z2443,Z3449⟩,⟨⟨Z582,Z5270,Z582,Z582⟩,⟨(R u93 Z1590 93),Z5837,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2649,Z3760⟩,⟨⟨(R u1 Z814 1),Z5469,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,Z2848,(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1093 30),(R (R (R Z5655 u36 36) u100 100) u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2255,Z7822,Z2255,Z2255⟩,Z3211⟩,⟨⟨(R u65 Z418 65),(R Z5026 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5750 u102 102),Z1386,Z1386⟩,(R u80 Z2493 80),Z3546⟩,⟨⟨(R u93 Z644 93),Z5286,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1675 1),Z5872,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2668,Z3818⟩,⟨⟨Z897,Z5504,Z897,Z897⟩,⟨(R u71 Z2007 71),Z7223,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2866,(R (R Z4494 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4772 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5604 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7329,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z2926 u128 128)⟩,⟨⟨(R Z298 u102 102),Z4902,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2330,Z3337⟩,⟨⟨Z499,Z5242,Z499,Z499⟩,⟨(R u90 Z1436 90),Z5781,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2560,Z3665⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5431 u36 36) u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6844 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z2748,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),(R Z5620 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7694 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z326 71),Z4956,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),(R (R Z5691 u36 36) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2404,Z3424⟩,⟨⟨Z555,(R Z5258 u102 102),Z555,Z555⟩,⟨Z1560,(R Z5810 u107 107),Z1560,Z1560⟩,Z2620,Z3718⟩,⟨⟨(R u80 Z800 80),(R (R Z5448 u36 36) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,(R u126 Z2809 126),Z4038⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4846 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),Z5640,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2198,(R Z7759 u28 28),Z2198,Z2198⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4995 u36 36) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5707 u36 36) u100 100),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2451,Z3493⟩,⟨⟨(R u80 Z589 80),Z5274,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u93 Z1595 93),Z5848,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2656,Z3776⟩,⟨⟨(R u65 Z840 65),(R Z5475 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6995 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2853,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4871 u107 107),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1126 u94 94),(R (R (R Z5659 u36 36) u100 100) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2284,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5209,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1391 u89 89),(R Z5755 u107 107),(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2507,Z3572⟩,⟨⟨(R u80 Z682 80),Z5290,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1695 65),(R Z6738 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2693,Z3825⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R (R Z5588 u36 36) u100 100),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u71 Z2016 71),(R Z7249 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2874,(R (R Z4502 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),(R Z5608 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2086 57),(R Z7594 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z309 7),(R Z4926 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5679 u36 36) u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2345 u125 125),Z3353⟩,⟨⟨Z515,Z5246,Z515,Z515⟩,⟨(R u84 Z1440 84),Z5787,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2585 u54 54) u58 58),Z3675⟩,⟨⟨(R u71 Z746 71),Z5435,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u36 36),Z6859,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2757,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1014 84),(R Z5624 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2166,Z7719,Z2166,Z2166⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4979 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1221 84),(R (R Z5695 u36 36) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2413,Z3430⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5262 u102 102),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1579 u29 29),(R Z5816 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2635,Z3735⟩,⟨⟨(R u80 Z804 80),(R (R Z5452 u36 36) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1914,Z6898,Z1914,Z1914⟩,Z2825,(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4857 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1067 93),Z5647,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2242,(R Z7764 u28 28),Z2242,Z2242⟩,Z3117⟩,⟨⟨(R u71 Z367 71),(R (R Z4999 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R Z5727 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2459,Z3503⟩,⟨⟨Z599,(R Z5278 u107 107),Z599,Z599⟩,⟨Z1637,Z5856,Z1637,Z1637⟩,Z2660,Z3784⟩,⟨⟨(R u65 Z856 65),Z5482,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z6999 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2857,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4875 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2291 u107 107),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u90 Z469 90),(R Z5213 u107 107),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1423 90),(R Z5759 u107 107),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u57 Z2516 57),Z3613⟩,⟨⟨(R u80 Z691 80),Z5296,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1703 65),Z6761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u84 Z2701 84),Z3830⟩,⟨⟨(R u90 Z910 90),(R (R Z5592 u36 36) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2022 71),(R Z7254 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2878,(R (R Z4512 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z5612,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2117 121),Z7622,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z316 7),Z4932,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5683 u36 36) u100 100),Z1182,Z1182⟩,(R u126 Z2380 126),Z3373⟩,⟨⟨Z540,(R (R Z5250 u36 36) u100 100),Z540,Z540⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5794 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2602,Z3696⟩,⟨⟨(R u80 Z787 80),Z5440,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6885,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z2766 u125 125),Z3990⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),Z5629,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2180,(R Z7742 u28 28),Z2180,Z2180⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,Z4986,Z334,Z334⟩,⟨(R u84 Z1227 84),(R (R Z5699 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2431,Z3443⟩,⟨⟨Z576,(R Z5266 u102 102),Z576,Z576⟩,⟨(R u93 Z1583 93),Z5827,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2644,Z3756⟩,⟨⟨(R u80 Z808 80),(R Z5464 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1922 u102 102),Z6909,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2830,Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1078 30),Z5651,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2248,Z7799,Z2248,Z2248⟩,(R Z3121 u122 122)⟩,⟨⟨Z387,Z5017,Z387,Z387⟩,⟨Z1376,(R Z5741 u102 102),Z1376,Z1376⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3519⟩,⟨⟨(R u93 Z631 93),(R Z5282 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1659,Z5866,Z1659,Z1659⟩,Z2664,Z3801⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5497,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2862,(R (R Z4489 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4887,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5667 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2295,(R Z3263 u125 125)⟩,⟨⟨Z479,Z5218,Z479,Z479⟩,⟨(R u84 Z1428 84),Z5766,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2541 121),Z3642⟩,⟨⟨(R u7 Z716 7),Z5302,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z6814,Z1729,Z1729⟩,(R Z2713 u100 100),Z3859⟩,⟨⟨(R Z938 u20 20),(R (R Z5596 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2044,Z7268,Z2044,Z2044⟩,Z2897,Z4626⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26163 ok26163)
