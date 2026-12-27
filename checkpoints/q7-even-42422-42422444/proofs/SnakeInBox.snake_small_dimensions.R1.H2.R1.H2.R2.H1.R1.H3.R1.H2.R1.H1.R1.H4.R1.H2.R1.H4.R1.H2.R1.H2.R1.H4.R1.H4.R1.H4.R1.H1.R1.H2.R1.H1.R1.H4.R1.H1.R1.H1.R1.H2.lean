import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25960 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150620972045170425880) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (lf 16040730831) (lf 132507192090855)) (node (node (lf 113261375897744) (lf 126455112319016) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449485359) (lf 8855491120846208843872) (lf 7449485359) (lf 7449485359)) (lf 135804250415303) (lf 2040049)) (node (node (lf 10256777031044749778962) (lf 131953475846196) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 8120623157) (lf 7010555458514021908492) (lf 8120623157) (lf 8120623157)) (lf 105784551419033653416149022) (lf 3326257)) (node (node (lf 15944730714125) (lf 1671244) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 8781650066171335786528) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407143526599) (lf 3506547))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 131956831289446) (lf 7046766631) (lf 7046766631)) (lf 132505178595533) (lf 7584161873)) (node (node (lf 11879587985) (lf 116559775957036) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 7969669054559328321544) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 53332287348821) (lf 3244301)) (node (node (lf 963870386419851410) (lf 8634058110177997701172) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015911276715) (lf 8781370836397368541204) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457315872) (lf 3227975)) (node (node (lf 6375612447) (lf 128656551526476) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 7674728344649111994430) (lf 1663051) (lf 1663051)) (lf 13282160193960349040680) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 8412724189696705167388) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 9150639015030982262860) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 2023635)) (node (node (lf 12013756563) (lf 8855355984270085161004) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 972852292208607240) (lf 12282405043) (lf 12282405043)) (lf 136903762043033) (lf 3244315)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015844192414) (lf 7010483406417541988374) (lf 105015844192414) (lf 105015844192414)) (lf 15369789603) (lf 3490133)) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (lf 1053962173398221003) (lf 1925227) (lf 8264916047727113371672))) (node (node (node (lf 918820095555379332) (lf 1376296) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064422562) (lf 9150666041026793046100) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117112082825364) (lf 16712130743)) (node (node (lf 99516071190661) (lf 8855491092258906521644) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482900) (lf 7453151215494289850380) (lf 1482900) (lf 1482900)) (lf 122610245066907) (lf 3162407)) (node (node (lf 87421711769747) (lf 125356808634426) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 720660605190799386) (lf 15235375299) (lf 15235375299)) (lf 127558718603460) (lf 3211625)) (node (node (lf 1008894837821505680) (lf 136355146301546) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 112713499443340) (lf 876621) (lf 112160387203096)))) (node (node (node (node (lf 548883) (lf 8855193845887406506012) (lf 548883) (lf 548883)) (node (lf 10847144912192706764834) (lf 126458467762266) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 14966972615) (lf 131407411994831)) (node (node (lf 3288473609) (lf 8412634124301227360296) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 9150639029324633423974) (lf 4228243495) (lf 4228243495)) (lf 118211661586583) (lf 3162371)) (node (node (lf 87421443301523) (lf 128654940913716) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557105689) (lf 5903633724897170210836) (lf 3557105689) (lf 3557105689)) (lf 122610245099727) (lf 3440955)) (node (node (lf 88521223397517) (lf 1835104) (lf 88521223397517) (lf 88521223397517)) (node (lf 1468229558850871362) (lf 855780690384781348) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1071984270166999238) (lf 3408249))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 136355548954736) (lf 57727649128485) (lf 57727649128485)) (lf 132506252353681) (lf 132507192074417)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 720650709586149384) (lf 97318390276241) (lf 97318390276241)) (lf 53332287348761) (lf 3260687)) (node (node (lf 2214797335) (lf 9150593965840568942644) (lf 2214797335) (lf 2214797335)) (node (lf 104466155454634) (lf 8560145015501272629268) (lf 104466155454634) (lf 104466155454634)) (lf 123710025179297) (lf 3162443)) (node (node (lf 4228112407) (lf 119860995244116) (lf 4228112407) (lf 4228112407)) (node (lf 12175328519692063703115) (lf 8781541996272953114686) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 136904835916005) (lf 85772107743256))) (node (node (node (lf 92369178402948) (lf 8855464061865049227292) (lf 92369178402948) (lf 92369178402948)) (node (lf 10994736881380318601250) (lf 8855419056655101018196) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14430134419) (lf 1728691)) (node (node (lf 29139004497941) (lf 8265105209906579554348) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 8781505937789120135176) (lf 12550856883) (lf 12550856883)) (lf 136904298930329) (lf 3375389)) (node (node (lf 119307817394325) (lf 136351656640566) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 765694402843934742) (lf 1597507) (lf 1597507)) (lf 15772442819) (lf 3359067)) (node (node (lf 53328528777241) (lf 136354072559706) (lf 53328528777241) (lf 53328528777241)) (lf 44535388921925) (lf 13355938164155175485482) (lf 8855247886883911794712))) (node (node (node (lf 385041) (lf 119858042454056) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8412724221582542372950) (lf 24741897609229) (lf 24741897609229)) (lf 52232775720983) (lf 1117028512710705334)) (node (node (lf 117108525670533) (lf 8264961099116549947444) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 8559955859918876213260) (lf 3691307031) (lf 3691307031)) (lf 122060489244826) (lf 3309863)) (node (node (lf 120407060603027) (lf 112162668904506) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953940561512599404548) (lf 8191327230915257237530) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273482311) (lf 3391851)) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (lf 5436465223) (lf 925741) (lf 125354526933016)))) (node (node (node (node (lf 1335429) (lf 8855247889082935050268) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 128657893703776) (lf 26940786663461) (lf 26940786663461)) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 5436219409) (lf 8634058103580927934504) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 5682227753418909384712) (lf 16040468655) (lf 16040468655)) (lf 135804116066455) (lf 3350935)) (node (node (lf 118208171548823) (lf 8412670159695316156468) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405152774043533336) (lf 7010456383720266088468) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 1008928926708908190) (lf 3277119)) (node (node (lf 87971467575444) (lf 1966192) (lf 87971467575444) (lf 87971467575444)) (node (lf 118211393151171) (lf 972874282441244710) (lf 118211393151171) (lf 118211393151171)) (lf 1908841) (lf 3187075))) (node (node (node (lf 13221666949) (lf 8855355975473992138780) (lf 13221666949) (lf 13221666949)) (node (lf 7046832169) (lf 8634058123372137234508) (lf 7046832169) (lf 7046832169)) (lf 1080987069898670224) (lf 16175145137)) (node (node (lf 82814444134824463330082835) (lf 125355869110316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080961229026328744) (lf 8191075019440519381000) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 66526426865689) (lf 3162391)) (node (node (lf 5972893719) (lf 9150620987438333214772) (lf 5972893719) (lf 5972893719)) (node (lf 855786745484361882) (lf 8191291198819703324692) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101272225) (lf 3178833)) (node (node (lf 10805829783) (lf 128657088397396) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 8781587032269226901566) (lf 120410282221763) (lf 120410282221763)) (lf 136904835915945) (lf 9150287705672744402968))) (node (node (node (lf 95118293082253) (lf 9150666010240467468316) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 8486529211176512684116) (lf 102815948431523) (lf 102815948431523)) (lf 48933972254741) (lf 8121147495)) (node (node (lf 86321931657363) (lf 8855419034664868462636) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 5903624713299868942348) (lf 12550824083) (lf 12550824083)) (lf 1117015867454570648) (lf 3522845)) (node (node (lf 972865490711134356) (lf 136351656640566) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13356277955) (lf 6494019608349008805910) (lf 13356277955) (lf 13356277955)) (lf 57731139264549) (lf 3277151)) (node (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (lf 5436448781) (lf 129207851638955) (lf 1245208))) (node (node (node (lf 647215) (lf 128654135607336) (lf 647215) (lf 647215)) (node (lf 11812577450) (lf 8855491115348650704982) (lf 11812577450) (lf 11812577450)) (lf 52232641372183) (lf 16712130793)) (node (node (lf 7822122132367603810436) (lf 112162266251316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465887019158) (lf 6493929530858903093260) (lf 104465887019158) (lf 104465887019158)) (lf 1826911) (lf 3244331)) (node (node (lf 120409073868947) (lf 8412670162993851039802) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182403) (lf 7674701306558673305632) (lf 125908377182403) (lf 125908377182403)) (lf 56631493189671) (lf 3162479)) (node (node (lf 15235113123) (lf 131955086458956) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 1957999) (lf 8043735262827291246616)))) (node (node (node (node (lf 1597603) (lf 8412553052910864777244) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 128658162139236) (lf 3288670247) (lf 3288670247)) (lf 12396716465226540220432) (lf 1974385)) (node (node (lf 14026940557) (lf 7896017206044386557996) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 5903624711100845686792) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3227913)) (node (node (lf 819742003801809042) (lf 9150539922645040398388) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 34638576050203) (lf 7010483405318030360596) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3195205)) (node (node (lf 1302559) (lf 119860458373196) (lf 1302559) (lf 1302559)) (node (lf 126457663250626) (lf 8191210146121038413866) (lf 126457663250626) (lf 126457663250626)) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 1188972292932182020) (lf 8855392004271011168284) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11812544648) (lf 9150611993433217990732) (lf 11812544648) (lf 11812544648)) (lf 6107603027) (lf 974931)) (node (node (lf 14161191059) (lf 8043699245025388494892) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 936823494652755976) (lf 1466419) (lf 1466419)) (lf 136903762043093) (lf 3293463)) (node (node (lf 48930482233353) (lf 1490998) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911309487) (lf 8781650059574266019860) (lf 105015911309487) (lf 105015911309487)) (lf 7181492323) (lf 3342673)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (node (lf 129206509461699) (lf 8781695118660283990078) (lf 129206509461699) (lf 129206509461699)) (lf 1117024664621465828) (lf 6862963498122637312024))) (node (node (node (lf 112710479093893) (lf 8633850937998068514856) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 8855473099850629562452) (lf 129205167022243) (lf 129205167022243)) (lf 119311307415701) (lf 974935)) (node (node (lf 117110136283283) (lf 9150593961442522431532) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 6493920523659648335884) (lf 3557187605) (lf 3557187605)) (lf 1558297154224275530) (lf 3293473)) (node (node (lf 1269787) (lf 8634112154473037873206) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 7674701301061115166742) (lf 13624729795) (lf 13624729795)) (lf 57731139018789) (lf 3408225)) (node (node (lf 123705863905425) (lf 131956697071716) (lf 123705863905425) (lf 123705863905425)) (lf 114912724033677) (lf 129207784521898) (lf 125354526933016))) (node (node (node (lf 1695889) (lf 116559507521576) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150639022727563657306) (lf 1433647) (lf 1433647)) (lf 119311441748119) (lf 7449862207)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (node (lf 135252682399894) (lf 720652908609404940) (lf 135252682399894) (lf 135252682399894)) (lf 6510338135) (lf 3211569)) (node (node (lf 981886983952621714) (lf 8486511182484352008250) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377182341) (lf 7674728328156437577760) (lf 125908377182341) (lf 125908377182341)) (lf 128108608643271) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 128657088397396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7449862223) (lf 7584210991) (lf 8265105198911463276568))))) (node (node (node (node (node (lf 286725) (lf 9150638986443679940632) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 125358687682646) (lf 56628540203047) (lf 56628540203047)) (lf 13893198023) (lf 132507192090831)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8855491123045232099428) (lf 3154468903) (lf 3154468903)) (lf 119311441649815) (lf 2040033)) (node (node (lf 10256777044238889312274) (lf 136351522422836) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 3691323417) (lf 8191210129628363997196) (lf 3691323417) (lf 3691323417)) (lf 123710025195735) (lf 3277113)) (node (node (lf 18143888187405) (lf 1736788) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 96760244781092) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 135805726941383) (lf 3539315))) (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 136354877866086) (lf 57727112241161) (lf 57727112241161)) (lf 132506252353741) (lf 62129454063665)) (node (node (lf 14027071633) (lf 119858310889516) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526761) (lf 8191029983444245594120) (lf 97318524526761) (lf 97318524526761)) (lf 66526426882133) (lf 3162383)) (node (node (lf 1253401) (lf 8412724202890844700724) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 999880487445233684) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401054597152) (lf 3260743)) (node (node (lf 2080595991) (lf 131955086458956) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 8191237178713918963774) (lf 58829979623499) (lf 58829979623499)) (lf 13282196222757368004648) (lf 6198808653873847435288))) (node (node (node (lf 756688309946753156) (lf 8486511165991677591580) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 58827831877675) (lf 8043744303011894837332) (lf 58827831877675) (lf 58827831877675)) (lf 14295916691) (lf 2023603)) (node (node (lf 14161240211) (lf 9150503889449974857772) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 999873890375483400) (lf 12550840499) (lf 12550840499)) (lf 136904298930389) (lf 3277083)) (node (node (lf 88520954929289) (lf 125356540198966) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015844126878) (lf 7969714098252183502870) (lf 105015844126878) (lf 105015844126878)) (lf 15772475619) (lf 3359063)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1053962173263995074) (lf 7449960547) (lf 9150359763266782461976))) (node (node (node (lf 918828891648401540) (lf 112161460944936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417261) (lf 8412697199984778100822) (lf 1417261) (lf 1417261)) (lf 118761551593620) (lf 16577781975)) (node (node (lf 117108257235077) (lf 9150638997438796218412) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 7674512144379207122956) (lf 1499191) (lf 1499191)) (lf 122610245001371) (lf 3211559)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (node (lf 8338874188302428700867) (lf 720660605325017114) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369781444) (lf 3228009)) (node (node (lf 1008894837821472912) (lf 136355548954736) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 114362968211596) (lf 876589) (lf 116558433779736)))) (node (node (node (node (lf 548899) (lf 7527046286976412385308) (lf 548899) (lf 548899)) (node (lf 10847144912193109426215) (lf 128657491050586) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 16040714439) (lf 131407411994799)) (node (node (lf 5435957257) (lf 8486421100596199784488) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 9150666050922397696102) (lf 7449468967) (lf 7449468967)) (lf 135804653068487) (lf 3187075)) (node (node (lf 100615582834835) (lf 136351522422836) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120606761) (lf 8781325800401094754324) (lf 8120606761) (lf 8120606761)) (lf 1008928926708973774) (lf 3473723)) (node (node (lf 86322065875085) (lf 1867876) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229559387742274) (lf 999903577189629988) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1108013067185963206) (lf 3424633))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 8634031101774372962380) (lf 2751766537) (lf 2751766537)) (lf 1080987069898670284) (lf 16175194289)) (node (node (lf 1543675923) (lf 128654404042796) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 720650709720367112) (lf 132503030833321) (lf 132503030833321)) (lf 66526426882073) (lf 3293455)) (node (node (lf 48930482233367) (lf 8634103146174271488052) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 8781541973183208931348) (lf 104466155454618) (lf 104466155454618)) (lf 123710025113761) (lf 3195211)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (node (lf 12175328519692063694914) (lf 8781560010671462629438) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 128108608659625) (lf 8043483061248158040088))) (node (node (node (lf 92369178460297) (lf 9150611967044938924060) (lf 92369178460297) (lf 92369178460297)) (node (lf 96218878664867) (lf 8412724220483030745172) (lf 96218878664867) (lf 96218878664867)) (lf 14698569923) (lf 135255098540210)) (node (node (lf 46731190542357) (lf 8855401020266358947884) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 8781623031379431981064) (lf 12282388643) (lf 12282388643)) (lf 1117015867454570708) (lf 3440925)) (node (node (lf 119307280490633) (lf 112162400469046) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 792716001010810902) (lf 4765294659) (lf 4765294659)) (lf 15772442787) (lf 3391835)) (node (node (lf 10625473221738958618640) (lf 125359358771296) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 44535388921869) (lf 131407411962059) (lf 100065759117336))) (node (node (node (lf 647185) (lf 123156577386536) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 9150593984532266614870) (lf 26941055082509) (lf 26941055082509)) (lf 48934106488855) (lf 2039929)) (node (node (lf 117110136348821) (lf 7822257255745224917044) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 8781316788803793485836) (lf 34638307581975) (lf 34638307581975)) (lf 122060489179290) (lf 3326247)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953940565910645915652) (lf 87963480653856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 61029942616135) (lf 3441003)) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (lf 6376005711) (lf 827469) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 8264961085922410414108) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 131956428636256) (lf 2751782949) (lf 2751782949)) (lf 62128917192783) (lf 1080995317913600174)) (node (node (lf 9731940489) (lf 8486511172588747358248) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 5903588682303826657288) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571270) (lf 3514795)) (node (node (lf 118209782161559) (lf 8486457135990288580660) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511308763640348606488) (lf 8781343814799604269076) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 1008928926440472734) (lf 3309887)) (node (node (lf 87971467575436) (lf 2031736) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023044291) (lf 909831583300042790) (lf 127008023044291) (lf 127008023044291)) (lf 62129454243941) (lf 3219847))) (node (node (node (lf 1122313) (lf 8043735265026314502172) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 8634085144969901506636) (lf 57727649128457) (lf 57727649128457)) (lf 1080987069898653840) (lf 132506789224625)) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 8560009900915381501960) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66526963769369) (lf 3211543)) (node (node (lf 1677893641) (lf 8855491096656953032756) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 8781587009179482718228) (lf 1564735) (lf 1564735)) (lf 15101206689) (lf 3211601)) (node (node (lf 12819112095) (lf 131955623329876) (lf 12819112095) (lf 12819112095)) (node (lf 129206375243971) (lf 8191327250706466537534) (lf 129206375243971) (lf 129206375243971)) (lf 136905372803301) (lf 92369177608216))) (node (node (node (lf 112710479126669) (lf 94569274638376) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 8634103163766457532500) (lf 129204227498147) (lf 129204227498147)) (lf 1531272257522516036) (lf 8121147479)) (node (node (lf 99516071190675) (lf 8412724198492798189612) (lf 99516071190675) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 666609713080860684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1117015867454554264) (lf 3178785)) (node (node (lf 972861642219094152) (lf 8412634131997808754742) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624713411) (lf 7010555464011580047382) (lf 13624713411) (lf 13624713411)) (lf 6778806341) (lf 3318163)) (node (node (lf 88521223381137) (lf 136354475212896) (lf 88521223381137) (lf 88521223381137)) (lf 114912724082885) (lf 130857656139978) (lf 112160387203096))) (node (node (node (lf 1216014783430770704) (lf 131952670539816) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 96768634470540) (lf 8412724223781565628506) (lf 96768634470540) (lf 96768634470540)) (lf 65426780905495) (lf 16712130777)) (node (node (lf 7822230218758660702340) (lf 116560312827956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135252682399922) (lf 693631310845132812) (lf 135252682399922) (lf 135252682399922)) (lf 53332690034775) (lf 3260715)) (node (node (lf 837756402579759250) (lf 8634031091878768312378) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125908377247941) (lf 7969849211738563002400) (lf 125908377247941) (lf 125908377247941)) (lf 61029808136231) (lf 3285391)) (node (node (lf 124256760709283) (lf 136353133035596) (lf 124256760709283) (lf 124256760709283)) (lf 7449731147) (lf 62129856929895) (lf 8634031073187070640152)))) (node (node (node (node (lf 106663500726404) (lf 8855274910680699322396) (lf 106663500726404) (lf 106663500726404)) (node (lf 26940786663433) (lf 131956697071716) (lf 26940786663433) (lf 26940786663433)) (lf 101553901350691461298487312) (lf 62129856913489)) (node (node (lf 10805715081) (lf 8855247897879028072492) (lf 10805715081) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 7969660047360073564168) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9076798002144061472918) (lf 3260681)) (node (node (lf 963857191877664914) (lf 8855401024664405458996) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1414164371814629418) (lf 7674566191972782178324) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690018337) (lf 3227973)) (node (node (lf 2214846491) (lf 123158993305676) (lf 2214846491) (lf 2214846491)) (node (lf 126458200121538) (lf 8781505956480817807402) (lf 126458200121538) (lf 126458200121538)) (lf 66528037642341) (lf 3408255))) (node (node (node (lf 1188972293469052932) (lf 8634040082585348653084) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15570698409) (lf 8634112166567665778764) (lf 15570698409) (lf 15570698409)) (lf 6107619411) (lf 679987)) (node (node (lf 10403111059) (lf 8265060173910305767468) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 999873890375467016) (lf 3691421747) (lf 3691421747)) (lf 119311441764505) (lf 3326231)) (node (node (lf 5972959257) (lf 112162400469046) (lf 5972959257) (lf 5972959257)) (node (lf 105015911309471) (lf 8781695095570539806740) (lf 105015911309471) (lf 105015911309471)) (lf 15504023779) (lf 3375445)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (node (lf 129207314768067) (lf 8191291225207982391364) (lf 129207314768067) (lf 129207314768067)) (lf 1080992019110461608) (lf 94568200896536))) (node (node (node (lf 112711552835717) (lf 98967321215016) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 9150621005030519259220) (lf 837765199746654370) (lf 837765199746654370)) (lf 118761551708356) (lf 974903)) (node (node (lf 86321931657349) (lf 8634103141776224976940) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482930) (lf 7010429357724455305228) (lf 1482930) (lf 1482930)) (lf 1558297154224275482) (lf 3178789)) (node (node (lf 50031738724379) (lf 8855491097756464660534) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 7969849206241004863510) (lf 14161600707) (lf 14161600707)) (lf 128108474425541) (lf 3490145)) (node (node (lf 725166411895472272) (lf 136354743648356) (lf 725166411895472272) (lf 725166411895472272)) (lf 114362968260804) (lf 1071985919098699946) (lf 128653061865496))) (node (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 9150612004428334268512) (lf 3288719403) (lf 3288719403)) (lf 122610110881991) (lf 210014640652382)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161174) (lf 720652908743622668) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510338079) (lf 3244337)) (node (node (lf 1286173) (lf 8634085135074296856634) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 7969876233336327274528) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135805726957799) (lf 3359091)) (node (node (lf 88255274378863047984037892) (lf 131955623329876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14027448523) (lf 7449960551) (lf 8265123213309972791320))))) (node (node (node (node (node (lf 548869) (lf 92369446043676) (lf 548869) (lf 548869)) (node (lf 10846928735012546469922) (lf 128657222615126) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 14966972619) (lf 132507192090799)) (node (node (lf 1140957193) (lf 7822338313941447966760) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9150639028225121796196) (lf 4228243499) (lf 4228243499)) (lf 122609976631495) (lf 1974497)) (node (node (lf 10256777044239291973655) (lf 116560312827956) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8120623145) (lf 8781505939988143390732) (lf 8120623145) (lf 8120623145)) (lf 123710025162959) (lf 3359035)) (node (node (lf 1279039888305635340) (lf 1753174) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 114354578309156) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (node (lf 3288670245) (lf 131957099724906) (lf 3288670245) (lf 3288670245)) (lf 123709085556881) (lf 16175194345)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 8559964864919107715080) (lf 132503030849709) (lf 132503030849709)) (lf 48934106603545) (lf 3211535)) (node (node (lf 1677910037) (lf 8486511179185817124916) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 1071938082556903444) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179345) (lf 3293511)) (node (node (lf 4228112411) (lf 136353133035596) (lf 4228112411) (lf 4228112411)) (node (lf 12175256455500821782594) (lf 8781532989073698357310) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 13282196226605860044840) (lf 6346382606463792283672))) (node (node (node (lf 83572548509828) (lf 8634085118581622439964) (lf 83572548509828) (lf 83572548509828)) (node (lf 10994520702001000833058) (lf 8634040113371674230868) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14698602707) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 8634031084182186917932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 7969786148149640167432) (lf 12148170915) (lf 12148170915)) (lf 123709622493337) (lf 3293467)) (node (node (lf 119307817394327) (lf 128655075131446) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015575691422) (lf 8191075027137100775446) (lf 105015575691422) (lf 105015575691422)) (lf 15504007363) (lf 3490135)) (node (node (lf 1318945) (lf 128657491050586) (lf 1318945) (lf 1318945)) (lf 1053962173398212802) (lf 7181262891) (lf 98966247473176))) (node (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 8855419057754612645974) (lf 26941055131685) (lf 26941055131685)) (lf 1761367) (lf 16577781943)) (node (node (lf 117110136316053) (lf 9150666019036560490540) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309031) (lf 7969660049559096819724) (lf 4228309031) (lf 4228309031)) (lf 120410684874907) (lf 3227943)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 7010483408616565243930) (lf 1613893) (lf 1613893)) (lf 15571132612) (lf 3309929)) (node (node (lf 1008894837687255184) (lf 116561923440716) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1695823) (lf 925797) (lf 117657945423896)))) (node (node (node (node (lf 1161964990027153412) (lf 7895981168451274506268) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10847144912193109418018) (lf 131956025983066) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16040845519) (lf 1080995317913796814)) (node (node (lf 3288604689) (lf 8633995053186144632872) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 9150666053121420951658) (lf 11879702699) (lf 11879702699)) (lf 122609976533143) (lf 3227907)) (node (node (lf 118207768879251) (lf 8855355988668131672116) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120606745) (lf 693635708891643924) (lf 8120606745) (lf 8120606745)) (lf 8265145767599913156766) (lf 3506491)) (node (node (lf 88521223348365) (lf 1884262) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229559387799623) (lf 1071961172301299748) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1108016365787996358) (lf 3449251))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (node (lf 7046766629) (lf 8855392030659290234956) (lf 7046766629) (lf 7046766629)) (lf 1008921229322190992) (lf 132507191877809)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 7010483398720960593928) (lf 132503030833297) (lf 132503030833297)) (lf 66526963769429) (lf 3326223)) (node (node (lf 1677910025) (lf 8855464075059188760628) (lf 1677910025) (lf 1677910025)) (node (lf 104466155389082) (lf 7674755343157132083220) (lf 104466155389082) (lf 104466155389082)) (lf 15101272273) (lf 3244363)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (node (lf 113813212455107) (lf 7969930293024530235454) (lf 113813212455107) (lf 113813212455107)) (lf 136905372803303) (lf 8633778871607937433624))) (node (node (node (lf 1155085) (lf 8855473069064303984668) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 8634085149367948017748) (lf 102816082665643) (lf 102816082665643)) (lf 14698569875) (lf 2023543)) (node (node (lf 46732801155093) (lf 8412697176895033917484) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 5534689831825006821388) (lf 12282388627) (lf 12282388627)) (lf 1008925627905638552) (lf 3473693)) (node (node (lf 119307817394313) (lf 117659958689846) (lf 119307817394313) (lf 119307817394313)) (node (lf 5033730115) (lf 909809593067290646) (lf 5033730115) (lf 5033730115)) (lf 1876069) (lf 3440987)) (node (node (lf 10625756950164884619280) (lf 126458870415456) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 42336231399437) (lf 131407411962027) (lf 8264961083723387158552))) (node (node (node (lf 385055) (lf 125355600674856) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 8855473100950141190230) (lf 97318390292621) (lf 97318390292621)) (lf 52232641470535) (lf 8121032793)) (node (node (lf 117110136283269) (lf 8264979113515059462196) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 675616912335618060) (lf 105015642841239) (lf 105015642841239)) (lf 120410617757850) (lf 3162411)) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 7010555469509138186272) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616103) (lf 3457387)) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 827437) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 8855256896282189807644) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 136354475212896) (lf 22542605918217) (lf 22542605918217)) (lf 62128917192781) (lf 1080995317645164718)) (node (node (lf 10805715085) (lf 8855473075661373751336) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 5534689829625983565832) (lf 16040452267) (lf 16040452267)) (lf 8191327264458147414166) (lf 3178761)) (node (node (lf 118209782145171) (lf 8634031088580233429044) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405189058061467672) (lf 720657306655916052) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 1004422578034032798) (lf 3350935)) (node (node (lf 86321998758028) (lf 116561923440716) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023109831) (lf 999903577189629990) (lf 127008023109831) (lf 127008023109831)) (lf 66527500755045) (lf 3416479))) (node (node (node (lf 9740061028098951421956) (lf 8412670146501176623132) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7046766601) (lf 8634103159368411021388) (lf 7046766601) (lf 7046766601)) (lf 1728595) (lf 16174948529)) (node (node (lf 10403094675) (lf 7822338316140471222316) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 74769341120520) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12691900407449987498008) (lf 3227927)) (node (node (lf 5972893717) (lf 9150639001836842729524) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 8191327227616722354196) (lf 4228341815) (lf 4228341815)) (lf 1013431976446263456) (lf 3244369)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (node (lf 129207314784459) (lf 8781623061066245931070) (lf 129207314784459) (lf 129207314784459)) (lf 132506789388457) (lf 92369177608216))) (node (node (node (lf 112711552868493) (lf 94569274638376) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 8855464092651374805076) (lf 129205167038635) (lf 129205167038635)) (lf 1531272257522515988) (lf 8121147447)) (node (node (lf 117108257235091) (lf 8634085127377715462188) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 666609713215078412) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3244321)) (node (node (lf 972865490711134344) (lf 8634031089679745056822) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161584323) (lf 7305766419586253045782) (lf 14161584323) (lf 14161584323)) (lf 7047258181) (lf 3342687)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 114912724082829) (lf 130857656139946) (lf 116558433779736))) (node (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (node (lf 11611226252) (lf 9150593986731289870426) (lf 11611226252) (lf 11611226252)) (lf 103367511432038939215151126) (lf 16712016089)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 693631310979350540) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510338139) (lf 3309867)) (node (node (lf 981871590655615122) (lf 8855392020763685584954) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 117111747289221) (lf 8191210140623480274976) (lf 117111747289221) (lf 117111747289221)) (lf 65427854647335) (lf 3309935)) (node (node (lf 55528894308389) (lf 117661971955796) (lf 55528894308389) (lf 55528894308389)) (lf 6375989319) (lf 7584211051) (lf 8855392002071987912728)))) (node (node (node (node (lf 1089541) (lf 1277980) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 136354743648356) (lf 57727649128487) (lf 57727649128487)) (lf 12396716473473078771728) (lf 62129856913457)) (node (node (lf 11879456905) (lf 1409068) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126824) (lf 5903633718300100444168) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 9076798001593970114710) (lf 3293449)) (node (node (lf 963870386017198226) (lf 9150548929844295155764) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414164371814629402) (lf 7969714097152671875092) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332689952801) (lf 3162439)) (node (node (lf 2214846487) (lf 125358016593996) (lf 2214846487) (lf 2214846487)) (node (lf 126458200178887) (lf 8191327239711350259754) (lf 126458200178887) (lf 126458200178887)) (lf 66527500738601) (lf 3441023))) (node (node (node (lf 1188972293469110281) (lf 8855401011470265925660) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 15570641032) (lf 8855473095452583051340) (lf 15570641032) (lf 15570641032)) (lf 14430150867) (lf 1666396739890462770)) (node (node (lf 12013723795) (lf 8412634126500250615852) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 792708304429432840) (lf 3959857203) (lf 3959857203)) (lf 136904298930391) (lf 3162395)) (node (node (lf 5972893705) (lf 116560447045686) (lf 5972893705) (lf 5972893705)) (node (lf 860289795624386718) (lf 5903651740395191353366) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772459235) (lf 3391829)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (node (lf 981897982156300482) (lf 8191327254005001420868) (lf 981897982156300482) (lf 981897982156300482)) (lf 1117024664621465768) (lf 94568200896536))) (node (node (node (lf 112711552966797) (lf 100066832859176) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053937981860438178) (lf 8855491114249139077204) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118761551708308) (lf 16712130791)) (node (node (lf 99516339658901) (lf 8855464070661142249516) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148162708) (lf 7231790286609372577804) (lf 12148162708) (lf 12148162708)) (lf 1558297154224209946) (lf 3195173)) (node (node (lf 50031738740763) (lf 1523770) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 8191210135125922136086) (lf 15235342531) (lf 15235342531)) (lf 127558718603460) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 136354877866086) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 936861435992506508) (lf 925803) (lf 131951596797976))) (node (node (node (lf 1695903) (lf 123156577386536) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 8634112177562782056544) (lf 3288719399) (lf 3288719399)) (lf 135804653084887) (lf 210014640652350)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421737) (lf 7010483400919983849484) (lf 3691421737) (lf 3691421737)) (lf 6376087639) (lf 3260721)) (node (node (lf 18143888236565) (lf 8855464078357723643962) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8191237162221244547104) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407277777095) (lf 3391859)) (node (node (lf 88255274414891845003001860) (lf 136353669906516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14027448519) (lf 7449960527) (lf 8486484142194890063896))))) (node (node (node (node (node (lf 286739) (lf 8412471988117571960860) (lf 286739) (lf 286739)) (node (lf 10847144907794660253730) (lf 136353804124246) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 16040714443) (lf 132507192058031)) (node (node (lf 2214731785) (lf 7896125290236420390952) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8855491124144743727206) (lf 7449468971) (lf 7449468971)) (lf 122609976631447) (lf 16644964576)) (node (node (lf 10256777044239291965458) (lf 123157382692916) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8120623129) (lf 8781623033578455236620) (lf 8120623129) (lf 8120623129)) (lf 123710025162911) (lf 3391803)) (node (node (lf 1279038238836817932) (lf 1785946) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1468220762757849154) (lf 122052099227684) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1108016365787996386) (lf 3375481))) (node (node (node (lf 9463472261) (lf 128653330300956) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 136355146301546) (lf 26940786647049) (lf 26940786647049)) (lf 132505178579089) (lf 132507192074449)) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849705) (lf 5903651732698609958920) (lf 132503030849705) (lf 132503030849705)) (lf 66526963769431) (lf 3244303)) (node (node (lf 18143619768329) (lf 8634085131775761973300) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 1071938082556919828) (lf 102816351084699) (lf 102816351084699)) (lf 15101321433) (lf 3342663)) (node (node (lf 6375596059) (lf 117661971955796) (lf 6375596059) (lf 6375596059)) (node (lf 12175328513094859710530) (lf 8191246185913173721150) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 132506789404901) (lf 6715317487938654404632))) (node (node (node (lf 92368641532036) (lf 8486529180390187106332) (lf 92368641532036) (lf 92368641532036)) (node (lf 10994736874783114616866) (lf 8855401042256591503444) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14430134467) (lf 1859763)) (node (node (lf 1220629) (lf 8855392013067104190508) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7969849198544423469064) (lf 12148170899) (lf 12148170899)) (lf 136903762026649) (lf 3326235)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (node (lf 860289795624386718) (lf 8560009908611962896406) (lf 860289795624386718) (lf 860289795624386718)) (lf 15504007331) (lf 3277145)) (node (node (lf 18143888220177) (lf 131956025983066) (lf 18143888220177) (lf 18143888220177)) (lf 1679437) (lf 61030076604459) (lf 8043591147639215128600))) (node (node (node (lf 253969) (lf 117659019165736) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 9150566962934502342742) (lf 26941055131661) (lf 26941055131661)) (lf 52232775721031) (lf 16577650871)) (node (node (lf 99516339626117) (lf 7822239241346715402292) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 8191020978444014092300) (lf 4228309015) (lf 4228309015)) (lf 122060489244874) (lf 3260711)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 855768595756793882) (lf 55531042086981) (lf 55531042086981)) (lf 1892455) (lf 3342697)) (node (node (lf 1335331) (lf 117661435084876) (lf 1335331) (lf 1335331)) (lf 5436465227) (lf 925773) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 8043591149838238384156) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 8781650092566125297862) (lf 1080995317913796782)) (node (node (lf 5436088337) (lf 8412670153098246389800) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 5460866824533992112136) (lf 12819243183) (lf 12819243183)) (lf 135804653068439) (lf 3318163)) (node (node (lf 100615985504407) (lf 8043735278220454035508) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120508441) (lf 693635709025861652) (lf 8120508441) (lf 8120508441)) (lf 1008928926708973726) (lf 3244351)) (node (node (lf 720662262378037388) (lf 1917034) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 999906875724562468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1108016365720846534) (lf 3506553))) (node (node (node (lf 13221601413) (lf 8633995046589074866204) (lf 13221601413) (lf 13221601413)) (node (lf 3288670217) (lf 8855401037858544992332) (lf 3288670217) (lf 3288670217)) (lf 1080978823360118928) (lf 16175145169)) (node (node (lf 3422740499) (lf 112161729380396) (lf 3422740499) (lf 3422740499)) (node (lf 797232803100295312) (lf 7969714090555602108424) (lf 797232803100295312) (lf 797232803100295312)) (lf 53332287332377) (lf 3522835)) (node (node (lf 48929945346057) (lf 9150611980239078457396) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816283967642) (lf 7969930269934786052116) (lf 102816283967642) (lf 102816283967642)) (lf 123709622460577) (lf 3342667)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (node (lf 120410416455883) (lf 8191291221909447508030) (lf 120410416455883) (lf 120410416455883)) (lf 132506789404841) (lf 8855139800492854706200))) (node (node (node (lf 9887652997286160605188) (lf 8855491083462813499420) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129204361732267) (lf 8855446078252865290324) (lf 129204361732267) (lf 129204361732267)) (lf 8043744303020015894674) (lf 991351)) (node (node (lf 46732801187861) (lf 8634058105779951190060) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 5682263784414951669772) (lf 12550824099) (lf 12550824099)) (lf 9150593986187843240088) (lf 3490077)) (node (node (lf 720660063086346376) (lf 131953610063926) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 999881586956877846) (lf 5033746499) (lf 5033746499)) (lf 7047258211) (lf 3490139)) (node (node (lf 88521357631641) (lf 128657893703776) (lf 88521357631641) (lf 88521357631641)) (lf 44535388872717) (lf 131407411765419) (lf 102264782405656))) (node (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (node (lf 96768634470540) (lf 9150621006130030886998) (lf 96768634470540) (lf 96768634470540)) (lf 47834326425623) (lf 1693419988264484952)) (node (node (lf 6641530511650192507012) (lf 1474612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 6272568601973985820684) (lf 135802505322647) (lf 135802505322647)) (lf 999919527894007962) (lf 3195179)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840311491) (lf 7674638256163890004000) (lf 125907840311491) (lf 125907840311491)) (lf 57731273252903) (lf 3539307)) (node (node (lf 12013887651) (lf 128656551526476) (lf 12013887651) (lf 12013887651)) (lf 5302214727) (lf 630829) (lf 8633995044390051610648)))) (node (node (node (node (lf 1597587) (lf 8264979100320919928860) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 126459138850916) (lf 57727112241189) (lf 57727112241189)) (lf 12396644407632502292496) (lf 1076488969238724782)) (node (node (lf 11879456909) (lf 7527082324569524437036) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 5682263782215928414216) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571222) (lf 3211529)) (node (node (lf 118209782210711) (lf 8855392017465150701620) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 720657306790133780) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3547567)) (node (node (lf 87971467526284) (lf 117661435084876) (lf 87971467526284) (lf 87971467526284)) (node (lf 117661570228418) (lf 1071961172301299750) (lf 117661570228418) (lf 117661570228418)) (lf 66528037642343) (lf 3359103))) (node (node (node (lf 1188963496839159812) (lf 8634031075386093895708) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 128104984289417) (lf 8855464088253328293964) (lf 128104984289417) (lf 128104984289417)) (lf 5839167571) (lf 1085498367650955440)) (node (node (lf 12013707411) (lf 7896125292435443646508) (lf 12013707411) (lf 12013707411)) (node (lf 1080961228892078224) (lf 792708304429416456) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123709622509781) (lf 3277079)) (node (node (lf 2214797321) (lf 8633913996089433210934) (lf 2214797321) (lf 2214797321)) (node (lf 11732412989545260630046) (lf 8560289130689348747284) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1859683) (lf 3293521)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (node (lf 120410416439491) (lf 8781650082664010203198) (lf 120410416439491) (lf 120410416439491)) (lf 136904835899561) (lf 6715389545532692463640))) (node (node (node (lf 95118293049477) (lf 7527046293573482151976) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 9150611997831264501844) (lf 102816082649251) (lf 102816082649251)) (lf 1531272257522401300) (lf 974951)) (node (node (lf 117108525670547) (lf 8855446056262632734764) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187621) (lf 6272559594774731063308) (lf 3557187621) (lf 3557187621)) (lf 52232909840411) (lf 3277089)) (node (node (lf 972865490711117960) (lf 8855392018564662329398) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235326147) (lf 7453340372176197894166) (lf 15235326147) (lf 15235326147)) (lf 7047258149) (lf 3375457)) (node (node (lf 123705863938193) (lf 128658162139236) (lf 123705863938193) (lf 123705863938193)) (lf 112713566560397) (lf 130857655943338) (lf 123155503644696))) (node (node (node (lf 1433745) (lf 112161460944936) (lf 1433745) (lf 1433745)) (node (lf 11812577420) (lf 8855491117547673960538) (lf 11812577420) (lf 11812577420)) (lf 122610110882003) (lf 136905708339416)) (node (node (lf 7822230220957885309060) (lf 119858847760436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135252212596886) (lf 7010456379322219577356) (lf 135252212596886) (lf 135252212596886)) (lf 53332690034719) (lf 3178801)) (node (node (lf 981886983818403986) (lf 8412724206189379584058) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907840311429) (lf 8781505950983259668512) (lf 125907840311429) (lf 125907840311429)) (lf 131407277777123) (lf 3342703)) (node (node (lf 55528894275589) (lf 123159530176596) (lf 55528894275589) (lf 55528894275589)) (lf 7449731143) (lf 7584211047) (lf 8043744270026546003992)))) (node (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 128658296356966) (lf 2751782921) (lf 2751782921)) (lf 123709085573325) (lf 62129856716849)) (node (node (lf 14026940553) (lf 112161729380396) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 7010438362724686807048) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1777753) (lf 3326217)) (node (node (lf 963870386419859607) (lf 8412697181293080428596) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1414162721943142426) (lf 8191075026037589147668) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 53332287299617) (lf 3211591)) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575865442498) (lf 8781505959779352690736) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 66528037642281) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 8486484144393913319452) (lf 92919001325701) (lf 92919001325701)) (node (lf 127555161366664) (lf 8855491109851092566092) (lf 127555161366664) (lf 127555161366664)) (lf 14698586323) (lf 2023651)) (node (node (lf 14161207443) (lf 8633995055385167888428) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 936823494652772360) (lf 3959873587) (lf 3959873587)) (lf 123709622509721) (lf 3195163)) (node (node (lf 88520954929301) (lf 119858981978166) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015844192430) (lf 7010456384819777716246) (lf 105015844192430) (lf 105015844192430)) (lf 15369789635) (lf 3424597)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (node (lf 1053955576194228418) (lf 8781650092559614853200) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1117024664621449384) (lf 8043555118842196099096))) (node (node (node (lf 774704907479523460) (lf 100066832859176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053944578930204834) (lf 9150639019429028773972) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 972894631594852500) (lf 16712130775)) (node (node (lf 117108525703317) (lf 8855473077860397006892) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148162708) (lf 7305577262904345001996) (lf 12148162708) (lf 12148162708)) (lf 1558295504352788506) (lf 3309861)) (node (node (lf 10404369013426501148690) (lf 123157785346106) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 14161633475) (lf 8781505945485701529622) (lf 14161633475) (lf 14161633475)) (lf 15571132642) (lf 3178857)) (node (node (lf 1008894837821505688) (lf 131957099724906) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 114362968260748) (lf 876645) (lf 136349643374616))) (node (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 8855473106447699329120) (lf 4228259887) (lf 4228259887)) (lf 122610110881943) (lf 210014640521278)) (node (node (lf 10256632915856673923090) (lf 128654940913716) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3691421721) (lf 855760899175383052) (lf 3691421721) (lf 3691421721)) (lf 6376087583) (lf 3309873)) (node (node (lf 18143888236557) (lf 9150666026733141884986) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 7969930276531855818784) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805324288199) (lf 3424627)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 14966989007) (lf 110620845065368920025317422) (lf 8855464059666025971736))))))
set_option maxRecDepth 524288 in
private def p25960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fba3bccbc313251dde0ce8cae8eeb067464e4773850631823b8c78d0efd00363c2800c8ec71e143b1475d8f2232a2344c7910d111ca63c887708e2f1e4439440b18e2e02c2368c7170da11d6e3ae875a8e9f1d743a747418eba1d02367c75d0d9d1db63bc876c8d1b1e6434647158e2a1dda3b3c7150ecd1d5638a87548e731c5439c47538ea61dd23b2c7530ec91b7e3a986de8ea31dcc3a847478ee61d1a381c7730e051b5e3b986d68e331e4c38c46dd8f261b7231ec7830c791abe3c0863c8d1b1dec31e40b18d5e02c2006c68d00191a26344800c99ff0c640d28285066d316e0568c5a97c3027c5f04bf381462fca600c359180133f601581e499f70a5c6444cf9804e024c0224cf78d2a00e267ac1b1027e313a374c6e90ea61a7401e4cf38362050c08c4cf184fe33be046829a99db0b943724c99834a0bac64c4ca1802e0e623cac21b0f2931062888513088a13b2389c7530e251e5604487948dcb0a240d28ca10dca3102352c6a50dd131361748c4c8dcb1b943c2870e969b0b941738b4c8e5f1c5439746bd8f221af2675c1bb19b933a60d8808099cf042c06246ef8dde0922672c02b17b1338e14a86168d53026c02240738d5201ca670c4bf0089337e05283fd010133760528cdb87fe020266cc237008d335e30f841899ab1c7434a46b58d6a0732669c34f19591b86370807299a30a0c6204ccf814a332a666c71f0e571e4c3954ccb851a0202664c21f0d4701cc35187910d2a00e40018ca698c70ab4040472180e6318c08046a780e61a8c35387910f0a1a543908cc7806e33160028386998712dc1be4cbf834a32fa660c2eb189932fe0568cbd85d6320265dc079056932e61f38cb7869e0e22659ccb300e532d63988418988f311c0394cb38d4e32c634c80388d5b1ab40394caf824e0402656c5c70755021628e808499571a6439a4ca98d4601ca653cc43040d1e560968c4c8efb1e543be863c994b18cc15a4ca3842a008401a4ca186320cda64fc351072d32760938087043609f46264c6b8a3a1072626cc6b0ea61ba4102800700063132635c69d0d7231aa370c6e104151c463b98710987b01cc61e81cc8deb1d4c37a4c9b837e11fc08d471b8f0a1c6a393c7150e4d2fa631482b48d4b1d4c36246a18d4a01ca042c073083a2fa4351404f810a013c01b86990d41326605680fe848b0c641224c97851e0d0a3f9c79b0e0f1e5438346b58d6a1b52347c68f0e711eb63d680c9019a20da3d6c7f3019e1eb2349c6930e8132563cd874b8f2a1d2a649c6b50de11e2e3c6878a8d571aac03947458e8a1d743d0473d8f2a1cf2648c65909f219fa647c1b9068d323615f8335063930ee04a8c3a8f2f1e643cb8c349917050c0244c898802020262ac40d0a211bbe0398c550ddd1bb63c886ec990f149424c4c8583da15cc1064c838f0a1b9234cc7850d3132060398c63020d31fe37b82a08e0b1e643824c7d814614bc0f14c7b86a60f8a634c6ef18d20a7a63ccc3f053d31860f68c6f048e1b8c62ec7930ddd1b8663086e48d231c9c347c0730d221ab2345c6e10dd21a2c34786950e4a317263bc6a700e5317662e803898eb0d2c03983890d4e31ce3c2872098e31ba43a9872498df07b41034c6d869e11c41c74c6b806a000407f4c698f261be2633c3fb01013196631807298bf317c03946b58f0a1ad2631c6b518c31e143534c5f8d52301c07f46ff8d1e1bfa62ec005071130ee0c68c3a8d631e4435846c38ee61b0a624cc490dc1316e0d180fe98b31e4437046bf8f261afa38ec7910e39315e03986bf18ab1e4c3524c47988e1aaa629c219040a072c37087910da531460398c3d987a1b4a627c0b302311ade35b87730dcd313607f803518971ac4624c7910d29311e1028c458d1e1ba23b4c79b0f2a1da2621c6e900e61a3c3554c4183da081261fc0730dee30f63c886a2987700b402f4bdf8c9e19f45e6cbcd0cdd0d060158bde867f0d0403d833e8d271a4c3c74c3982260bda61bc05307c530d6327867e986707041a1807f0a2530be61785209863196c33f4c2f8e7a1e543ac4c2d81be0642615c43d097630a606f845c8eff1dfc31e473f8f1a1cfa3a4c7490f321b22613c0c10c9530963a7875d0e19308e39d87990e9130863a487990f0d307e05082ae8e871e643a14c1d86560cb4167825c983707c414a825c98330a4c12d443386e60f6a215c42b00f210ca60bc00f002e0df260ac48d090a03125f2c35917c9304e20183590789304614f8c0f8dc21e4437b4c0d80ea01e42884c0b8732198c1cb4c098e46301e3b986b6980b0e642bcc5790afe192a601c2c305b51256331849508060e62600c403072d2ffe20283c497fb10340404bfb8172113a5fcc63f0c8a125a5fbc1b50a192fd632e867688370f9c20d41e58136053402241df83ca01d40ef4bf38a562fc61ff843097df0ad45f6c07b03c12fae38e8be98f221cc25f3c2910c292f9620183bc8937126c320849497af0d4c5eb4be387fa143e1a883988a17143c03e850a97c30ff42184bdf813e011a5eec1b50a560ffc2884bdb87fa0e625ecc09f00892f5e1e983fb07792f561fe839697a7192416d4bd1890e11dc0a84bcf80b210940eb83e30062065a5e6c78717971e643cb4bc9818605d25e3c4410886006a5e2c4f3087613625e1c985094e26225e0c4a71281) (q (ReplayFast.packedGroup 6 0x191431f84988b7f16fc2de853b0ac5396e39586e28b1b0a2466045898b1a18fc2c44e5995a237f60ce8acc98cb193c33d4aa785d60a246324a9780ba0f8a549c1a31bf92a465488a99151e05fc54b4a9195222a4c0c08aa69523060c0be8a909b13002c0018d889caf1a5438e8386961310dc2294a9d82622a72099c137026604b45844e558d0210c2729cdc105b539460f4871f0e4a1b74622876503fa082418085a29c9f08dc0254cc78d361c8c6634e4d84320a82725c27d194d31360968c4c8d171a2c1034e498c8a19240f94e4784c20b241954e4583d2390e14582069c83105c658ccb10e69117e0098019178e117a71fc71b0e5938f603e8079028a078a71dc07900ee185a71cc3d71c6f0d4c1de44e189c205e271ac231054138ce26b815e815b068c05681069c6306ac3554e2f827e046a716c283041938ae0d481069c530de42b14e27880e172c1b083be9c4b19443374e238cce192a710c44509ce371c24e4e1f836637923b4c7690cf538761da83e09c37199c2494e1987c614b422d4e17858e036416f44d989ea136270ac05d04e5384e2628dbe96bb2d741748b949c231abc3a084529c1f03941704e0d8c9e19ba705c64705b512de25b8db297132c540bf8ad2960309a41328b0095ff2bfc1338b88963316442af45778aee192a57ec76d0e152bde57b8e0b1632060457e4af795ee2d92588c4f509b52bde588818315ed382e0be817f15b5382601780629c0f07bc0f8864a9c0b2f1425384f30e961d642904ccd87de0d3c1c78ccd0755380e29485128d1307a43444e0187e60d3c2b9838e9bff15cc1c64dfd815a1c826fdcdcf078937e61f8875c977b0a240d68c7683f308540f481f896fb0384170412f825e04125bdcb7b0a32147c5be4b7b977a14745bd4df783720c940b94df58cae19f26f9c0a1036602026f8c0a1036a02026f7c63307fa10ba3cbc7970f0d37b62228da687970f2c1e48adc9afb35f41c34deb95ca04bc5664de9814602545714d8787d2361c1c64de784fa0a045934de585260202055c0ab015a2b3a6f1c5450cca192a6f0c07900ee184a6efc27b03d609941234ddd87ee15ac1c44ddb836e02ec0904dd988f6375e204839c9b8f100c6e34c65833a319408242b7864a3062158c2b700ee0ac26eac05d032d374e32182da9ba310dc25084548f3b10dc3ce475b8a421d6c3d0479d8942324422a873f0f39373e22284e89b9b02d40b94dcb8bea19f26e4c6450ab9371e1ac83988707017413b437b86f6004c1c14dc58132018a6e1c02f07ae0d4c1be4dc18c8e158a6dfc43f08b936f621f84608a4701742914dbb80ba05ac0ca4db98cce12726dbc73f08ad36d6322855e9b6710f422e4db186e6158a6d7c66702260bd26d6c53d0ba536ae1da84e69b53199c08984bb092d369e0b584e89b4b150400d4da389ea13726d0cd8d0872367e3a6873f08a9367614983429b3703a42304d998a8214fc00d4d97895a115422980c706ca148e0cb83e3038a10442914c63854a318a0e8c1d703a202026cac0eb05bd364e06781869b230c7c38286c89b1f14f42af4b93857a0c7a5abc0eb05c12d365ab8b4d05d22e4a6c6c43909bd323e1498325191d362e017806098f70f0463d83c49b130e246c3ccd5007136160da80a319b53026238877f1812041a6c1c023011208cc01c4d818a86174a6bfc6ab0e260cda6beccd5006d35ee013806096af2d345ab4d79817633ca284c509088a139a6bbc1b7017605ca6bac61b0ad617fa6b9c2e701fd35c615782b30c5208f26b7c0c1058605ca6b6c09d005633626b5c4450a06139a6b4c119024211fc0ab4d678cda16926b2c289034a311a378c28303da0c6417586f09ac7102c1b1458388d2041a2c0c5810b06192a6b0c2eb19fd357e1ae835b0c95357639383868ddf0a1418c86ee9ab731741244d5985d6326435b82049aaf087c6684d5598da0df26a9c43d08b535460d983428de31bc41244d4f83d2328c62482049a9b102c1cc4d1d9a3a0822160c2c105b532960528ca49a9706f40404d4998b235026a3c69f0e7210726a2c1bf0231350e17480fe9a830b946684d3f8d0a0ad269ec07f085934ee26a815e9a730d0c69bc34505920cba69ac28f038233725fec1c117f903de07880f7016e0b6a699c09d008934c61a583868c07180c0404d2f8166048267dc1bd19f534b62b383989a57046c00b83969a53003c0224d27840e002c1c44d25881a3432691c2e30415348617782ed0c95347e13e856d0c3a17fa5fec29717f934662048d189a3b31c41c64d1b8d6e082a655ccab082d3466246839c9a2f0ba462d45bb8c3216ea68ac48d072d344e1fe842c9a230d4423d8396998b1d7435686950e4e331401c4c1184fa15b430e8c11040d0dae10386e30dd61c64393876706d60e2c25185a29a1f11c40834cb58eba32d2686c2970c29342e1a8839e98a7102c28746f198a61bc2684c61f0541341e1a583889a0b0a5c681c40b010131a613d8c69048d34066418734997f1cc420b4caf85d232a666886b718b53276049804698db0d5c1aa864a98d700d46258c5a98c30a5c1a24c53990633425f7c12718b50be6622869d00710bc6178864305f11e66105879398e20e223c8c66d06291e360468c52892b125424b478587d631aa3c1c27f05411e061448cbe8eff0fc4636477b8142) (ReplayFast.packedGroup 6 0xebc342868307622de4212805511d60f8c1b282771d5a0aa44a1849f144a13843a08a53093e115c22987ad019e10dc25f883a89c31e3c2f28a8509c2383258fc685075e0ec45bc805511d624aa529c5e514a52bf602a8a4a8ed71dc43b54a578bee37d2475c25102e223ac00d837707c5292e15682769087177c4e5416d82da210a4d5c49f0ced23b62ee8900908723b41d786cd108610c431a8276911f223c1858a5691db210c1d788ed11ce10c24bdc82b100b0c2c402497990da0c2c4ed4977895a264a4b5c9e112af0c2c43849438bbe17744ec48ed875e109c5bc48eb96f2239e05282769087210c1f184e50762239c475863f122623b4343491384ee18c42af48ed8c7e19c42af4815860a2052475ce0711d30984146827691cf1b3c1c0484583921f62421c25102e20f8c1d8884106ee006a420c98f0bbe262a410c0cf16391fce3f9881793b6204e18089428fe7177c58f47a38bca275a367c011001e098403d81728d9b01dc03a8261002a05ca364c8e70bba297c1808954863f02d407a4201895a1284503418589421f920b6c4e502b20ebc1d882410742098c026826d07ae0f5402d8055122205b45bc8d77063e158c29b86470c7e14ec7488279052a0bec367818504021b244d54201902e210c40985fb066a17745d88b9716be2e7c5db83eb040206ac0488c788d93364c36686c90eda1c142e48b930bf625e20c2c18514991b3e4768927124a23a42fd8c8d15fa172218fc6cf063e06143d185df10811e8e6c986c90bbe1c145c989768d9f248c2ef8926863f292c2ef8a4c830b21145bd897a82db244402684e502b209040b687a31aee2cd42b285630c8e18fc29d8e9100f6373417d87f3136207840c285dd136506162da8047029e25ac15e831f0e1a1b3c410818503921f52473c957060229823f9c8eb122a244c47386570bf60cd464687f30cf92cd64d88b2f8bbe26b2488c293037202023d8c5dd0bbe29523d3c9110bbe24523d1c17104a2006a0b6c04d09ca09046c885650ac6191c31f853b02da39046bb8e9100f60a4c6e682fb03c211445dd87a30d0e19d40a88b1d019e03342ee87ae8f4716cc2da80471c42132c0a78125163a033c3d887a3060a1e9a58ecb1d165e147459a4bbb82b22eea720c56303e205c400d416d8a7607c431f801b017605b40f080b508a223fc2ee89010b6616d40238e21029e132c09287c49b230134598815904822de45dd85df12c22dec4114bbb904e258c5bdc0cf057a36440c34b79849a05bc0404b1f93c20c044a24a85951a1794542492d852a184a228c49f125a146428f8b7b08a22c7a496c92d1776146c5bc4b3191fe24ce2ef88fa921712b4485492d88a22cc428d8b1a925724cc49585dd125924ce2f285df126538d60458e409ad306fc6b446ef834a1bba663c08b198d38ce13f8e4c989b087c6264b0184fe38d257fcb0115fd380e0488d089b0f022c6c34c09835630226bac3f71ae935661448d5898230874608479584fa1e526ffc1a71c65160e0d5858283f300840fc4df387ee37fa6f7c0a51bdd35ce1478df299a706d47014285835235ca122c28504891e1604787848f0702343c14c8587de334a027c2871909007e00f804e874b0f9c1d24e89829a3a3a73ec1bb1d1138be0dd8e7c99b306c47174c618382318264ec09d19b1030e0dd80c2804f009c64e4c1b8b9a306a760cec11d9a018a768c35308c13b3e1e083bf00320d7c6d3825e9d9b00440098ecb84ba01fc1df4ec98ae61a2a763c16b09d53b160b58ec389d219241974ec180ee01e412e8019077d3afe14a80809a2310246884ebd82d63a8275dc2c905e53ae6059800f002e36cc1c04eb785d22a6a6c4cd8904113ad6323858a8b1b049c2c64eb381121a2a624c20b189200d2758c34b07153abe08f8d2f02ad33c61328cf09c5b101c14a85cf0c211a2e6c4868a953707a41098204946b07b471648c5918a2a6c2f385e514692a6e4628a830bd628fa462c5dd0bc2177c51b4133918a17a452e412582662a840928a9a952b04cc098813515293ab605280a10a69287e2fb85f5143d3aae04e82b49d5323bc18687d0943b033c3ce459f8cce123417b44e1943a167c43f40c381861382753c07100de0814752c6b702093a8e2b782090dce1bac6038727020a01bc1c64d7b83d20a241024093812635ea750c43f09d13a7e0dd8dcc9d3b192c6368e9b8a8e006a5e6c64f179a19ea74cc35117a90e961a683c907493a5e19783469d2b15f46a64e9385120b943704e919c0e192c2e882609d1f026c0254e8d826e021c01a4e8b804a15641b44e89880a138c2884e878a920ecc2e94d3f814234fc0f147638ec626ac25189d28ec7128425389b48c1f06f41a2460d8c1a01fc307476184aa09c23afc3e90c4215bc2ab81e90b421d843af87630dba1c7462c87350712081c002806903f617bc20c41fd83d208140fe86dd0dc53a1601580449c9f02747274e8380260e5a721c5731c853a0621c84529cf310e473c4e6183d2398273fc52509aa143273ec4e302e939ee0ce808d0e4139e639e84529cef113c3254e758356040623881009ce70f4c5eb8dbf06f939c62ae8e6f8c8a1182736c43d08c139ae17587749cd314ec2ae4e678c861272732c1ed194d31be1418c6e9a9f08546a74e6380120e3a730c2111c95397e29d855e9cbb))) (q (ReplayFast.packedGroup 6 0x27146468973106e056c5c9870d0e9e368c3464c8d938a090441383a112c630960ad8d8d184a2e4a63dc407052a2ca2610c16d03ea2cc43d68913922601fc1e28bcf86c22e7e1a98562922709840f8891296f72cdc130807f078a0d841a9855c966f07c42af4b2984c200641e24a5f8bba297a0fac1f5164726442ee898e963b12b45084afd8bee165c5ef4a7f836e02ec0ba4a4b880e184a4aace1b12a9292626c8439095a367a521c5a90a7626ba3d1c9430f4520862db85648ed3208452c8a490cae172427a8768943b195c2fb867a9383029415a49af8cba16124bdc97b164125fe2fa85fb144125ee59c851d166525e659d8b290cf22cda4bac289189920962fa85fb14fd20862fa85fb14b1108e27a84f914850616257818483eb05b40fa84228f53129c4fa4779939e27844d8864d1389136621c84d88d9323dc47988f91206193621c84d9095a3084706445180360b4418fc4490c9507d620383ad084201f403c868508a20aac340824d18260e840f081f5001e23bc32686c9008e18c42af86450c7e0c7a3b1c49d09260434269431f801e0c7c1998345135a20744c48985143a260a364cb3510860b443bc832b01761b2424f8763095a126c4e0477986660d144d6897a8d930564364464d85561a044b5426d9242249c49a8439095a1364611845283eb09b41f182ab0d02094400d8377006223bc0fa85df12f111463408251049a304c1d086370b221a140f0882107c6016c00d864d0ac6169c2da86450c7e009c3d4896b05a20c7c1998345135a132c3bc88250fae11444da8975135d114606784508faf274c4ba89cc88a3114405982f6863f0b44195831f017612743eb47a991fe23dc47988f9120623f427a890b0bf62f32326c2d1009a164412687a90b5e19341958333068a26b44778bbb10861de44bf8825905625d441249ad889204546dc49758bf62f7a3d4c2d1049a25d41958333068a2cc43d480b9016636e45dd897b908625ec4bfc9ad16691ea60fa8333108625ec59a87a9135a11244bf49ad819e177c64647a98c8a031408581150996114406780cd0f5125fe06282ef0c9525d6026864d82b21934598482187ae09da211c16d1042108a0fac1f5136120861e283531041108e0b683c506a60d842b184228fe71fcc12680811c3e06c4733832a8fe7109c1f1442388461a0413b824d00aa02044ba833b0fe525d6128824d1c8e1fce3f98b30922b177c4e189db1c0a26e2410c26d0c6a0f8a364c82112f507d641389cf13ae271443884f5019e07d4591442382da0f140ac835306c21b2448a898f12ea108a3ebc14f0fad11462288b1c88471a0421183a110862cbc4bb881d1043033c2ef8da113851f5e2688779024a1f543d488210fad25d62ae89338c5e0f8a48ac3c506a60d841f18b310e9318bc2ae4423884631ea364c16d078a05641a98361074201342b18b310d0a193627282fb8bbe272c41189ad05f6270a272c827139e26c44e282fb9b461d246c9416d87620ebc0b6805d05f6245457e815902d213940b28a4b12ea01741208b9f04ee0a344998ccb04c207442128ead002207c46ea83e3093e03cc06383651c0e05041a1864d07020bc42af859116f61b2422b87410f1e19bc2ee897e973f0174120868304ee0a3466581d1068610947568bcf1baa0f8c24f80f3018e0d940a082f112c62dee5c98b7b0d9125d602e8277075e017448a8afd02ca13940b482fb12e92dee6db870894970ec41d7805d122a2bf40b284e502d2292c02e8277051a24cc665826103a21094756801103e237541f1849f018e0d94703864d0702157c2c88b7b08ae23ca5bdc7410f1e19bc4814afd832a064c274844d04ee0a340508261199600440e780f294970bec48a83af02d213940b2805d04ee25d63438933851a332c13080a1013a00447038dd501e619cc330865f1d5e055248ac05d075e05ac0c984e90c920cac6b9827685f701741d7891505f601740ca819309d202e434289330022292c06d826100f6078a499c0f3039e23b248ac16511db318c13b42fb80ba05ac0c984e90c922bf470f832a82db05b42748dcf086a19043228b7b05f624cc47689b1075e24b41d8824107420e5c2c785dd12ea291c52c82bd0cb214e43b5c76b0b9123b64768914926726c44898b2e8d1b1a1452642fb82da2dec2748645086a373c17d89330d1a17744c845c98a7217ec2e4468d92261a1434085df13b626e441189cb12c2194c06784f9057a374439d8bcb0d1a170e2e1867a926723b449989138ac60f5c48949bd8eb6324217dc16d16f613a432486450c8210d46e788ff173e0bec3418827137a278406787a30946157c22a85911beb1d043c78e0c973f1a1417d4945943e28923a1c3970b1d0bee4b189cf104e26f45cf84a109f2033c32c8333066a11544a2873b05f61d0c07c847496f713a422686490c8a373c128832b16f637d434283b11c42006c27089429c43006c27087a29beb09441d88333003613845dd85df135a36464e58823019e32363ce89b8977726c44e78b9f904e033c3ce89bc972f0bdc1a24b7b89d20944226864511fe0ec42ef801b11f613861bb856282db0ebc0b686850d0613846bb86cd12221eb447585dd075e35dc366891113c60c041788946963f16ac15a48eb93c220ee18082f112891e8e3d189de8f5b23b447f44e1963e) (q (ReplayFast.packedGroup 6 0x1e459441f183e20d8400d414982ca1eb412880ef00ba0af40a48a9707f60f141b0856302ca03bc3d6825100ba0af40a48a9707f60f141b08bc708c2037c70c81f509ba134433984310c96028c193819289bb1a0426841f582ca03bc3d6825100ba0af40a48bc71c3212e40fa8686857b2f1c22d845d06a6093606b801a83eb017412887ad178e0934609868d02922a5c1fd84270102058c3f9819282930d4c22c801b02ce0652077c25102ca1eb45e381f502920dcc22d849f09ba1e8c15e8685098a03bc6d8856505a214ec2c8832b06661ec429685dd1c1a2f7c4e387870bf62f2c53684fd18691ec6513894517bd0af60b281490f4607d415e86868f4709443d68bc706e6116c33a856489bb1eb45e3837308c2116c60984bb01de02cc24e863f0ac50af612887ad178e0dcc230845b049a1a0426e84d101aa0af20a4c98f02921a144a1414984a205943d68bc702921e8a3d6c01306ea016c366c3c507f60f8a077c01b01de3b42346c45b09360dd41a98eb9003505260b2824d04a207d43668681131e1a3426e8149002e0b441e2832b00fa0d1426886cf81aa339a0a4c5df11f60944126801b09a20d4c1d68461029205040a586cf03860cec40b468d8742116c22e83530036035434685df139624543b4c84510451b3e0408c6300aa109c05344dd982612ec34684dc8d9b004c1ba805b078a10841f144dd81de1372346cc13002e0b444d683c5065601f41a244dd88c20d4c00d82d1018a26b4307832a83eb09440b281f5178e05940fa84dd108114e627c8a6289bb09441b98461016a0af600d83610ac507d6007801302ea01f41e24165887e0ec41d784e903ea01740b4816504da006c0f888ed1b621e8a136c3751b3507d621f84e903ea0ec4367826d06e6118405a801b03e2158a136c2bd087e13a40fa84dd075e09b46bb86cd1222250c41d8a8489bb10fc27481f50d9e09b426e83730f450af6136843f09d207d41d886cf0a72006c05a82bd08c114e60f88db11255137622d8461098e02d407742bd86e624aa136c43f09d207d46bb83af0d9a244415e80b508c20dcc13642bd887e13a40fa8d77075e1b3448886cf0762006c0f88db104db1a0447788eb0bbe1e9c178881283eb0ebc1d8816d82e209445bc801b00aa0dd447383e2827f05b46098241074207d402e826d18f61a343ee880702f206540c981c5101207540a4813f09360af44d889a90a72177426e45398f6217745308a4f14861da226eca471c0a293a15ec05d0fba201c0bc8195032620240ea87ad131e1c2c63d8c1304820e844a184dd0bba10e44b782bd0a7228a45218a20901303cc13b8011051a0982403c015002e098403f83c48fbb01ec03e8b288fab06e41a1470b8cd61a1a346c16d04da07d4346880716691a360b681f500ba09b4342824107421a3438587d510122dec2da85a7102a10e4291895f0fba273240ac30b10d1202602e83a1102a148c421480796f6017431882768fab1a14346870b101210e412083a10faa2dec34085a712ce27743eec2bd0a711f5634087a78bbe276a385c05d0d0a0e843d3870b11ed1e9e34089028d1b01741d086718f161e9c4e2426d83ea05b4346826c8b5b0c343ea44df860224f2136c5ad131e09b4128824d128619c426f85dd0ed70c343ee470d860224fa2d6c98f0f4616b4296c5dd13c5137e02e81d51baa137c06d80d10a5a006c1a98a9689bf064c26f85348ce31a1c2d6c251049a017434185ad152e0fec1e2801700260d7c1b0870d0aba0c9c338864a8eb3111c00d468d82da07d4128868d100e20643ac8b2f00ba0e8429185df0d0a272a3acc681136a177c34083a10eb21a1453d4759887213d426c874d0e961cfc3ac89770ed52066128868d102b177c4e148098d022722403c16d03ea27144d8868500ba0e843c587a78a46273a3c5c68113c11dae2908455038a031c6ea44df87f6109426f470d832a064c07980a3039e0202385c52311f11c260e980f284db094413687ad0d1b017434285ad0c73017454b893307f615741b083c48b5b0dbc1bb83c5003601e403e8167032a064c06881e2897b10c4051819284db01741d087a7097a09b42ef892b0d0224bc29186851245148e21c84d90e9a1d2c39f87591b2d09b625e892b07421a043428935124e09b425684d914920d943a580c70eb2148a26fc163010112f649085df123d07d60b681f518f6304c12083a1184216b425e84dd0c722dec26f85dd1072206c21c82bd0a72213429d8a430b56163c42888090cca205226fc5dd0b221a344b2815b17261c24385870d0f161db43a78d8d09be298421a843b1c1a1724523849f14b2198c249468d948625bc0ad8b930e161c343b6874f1b1a172452c46398bbe177452a8849184a25f226ec5dd138d12f60b681f518421a3441385ad182609041d0876b16f616444b1815b17261c24386878b0e9e363426f84dd14ba10d431c843b09ea291452684bd14be19bc180849f12a912f625e865f09251dae4b6815b17261c343a78d8d14a62972346c16d138916b663d8c1304820e84489868d0bbe270c3b58971106a056c5c9870b0eda172452885890b5e16b4447476b92261a341d082410bbe270c63d8c13087220dc40c82bd0a72211c2c485af0b5a201c185884a8a7314e432b876a906f0e8412085df184a2582346c2410742) (ReplayFast.packedGroup 6 0x19142b1426d84da17a42f288da84db2a0c2f688e082eb0dcc23086470a820d841eb83c5016a01f41fd826d02e914e602f868685f7046424e405f80be263a0b6c33905e1017e340805e829313d429c40ef808e055202fc05f01de1db40b6805f179e0f0a02fc13f01de05b402f814905f61e9a0a4c0ef0c55017e2ef80ef027e017c0a486c913b5139627e84f514d5017e09f80ef02da017c4ed426d84da006c1a983e3031611821ebc32f06560a4c12e40ef81de23ba0b2c301061a1f2a077c5df02da05941e1835306c20d7c077813f103e118406f830b061a1f643d985b50ab905962ef813f01de05b40b283d702920bec70a82ab10d90f5e423830b061a178c1b988530f7616d4193c0df1ce1059609f882300be05943af880485f70dcc31c40ef8bbe05b4339817b027e0bec077832707ae0c3440987d909ca110c06a846089bb13f453443d787ae09d2193c37309b90bee09f817b1316017e1b982fb179e0f8c1e2807f00f201f42ab805f001e0c9a3a4c5b50ac91abe2a0855e82db19cc2f1816d11391a3629d85a70ab919ce2f089808ce30c343ec41f1829608f20b7c589131905b61d783b1027e10fc274816f02da07c20f0c6651d3904fe0f0813f1361193616486610c95155e26c825c827f0784368813f0a47178c45042fb87f62f5c1e283610e910b66155827683c31a040f042bd86ce27ba0f0c68505f6078415e855710962f3c1e18827138a242416c878a89b315042b142d9939e193c21c83a109b2193452485230e9a164416c83d70ee214dc2ae4557857a0bec1d08557027e0f0c1b083530aba16443bc4557857a0bec4eb8557057a0e8417d81e1104e0174338455787420f0c1a989c5139e13d43bc85550aae2e3a17dc6810d0a0af417d867310320e8434689c91146274a346c3a10d5e170c2f188a48b87170c34646af91ee23e426c84f50d5e1d3c498876f8f421fca357c4d909ea1d3c3d0876f18c919ce17d86730d5e274c15e83a11032283c451c4d909ea1d3c3d089dd0fe717ec32b867a8d5f1abc09f85e113351abe15e83a10b8604fc2f089988ce70bec15e83a1027e0f0c1b086730abd170e21c864f09b213d4524874f05b21e842e186ae85f70bec423468d8bc6228a17dc7a3027f0bec09f83c180ba09d20f0c2bd03c21a041d0868511fe289c4e780cf149227120f0c17b07820bec0f086810c57178c45641e182f60f0417d88ef057a0e842ef81e1080e0f145e787f283c30af447783c102f60bec2ef88cd179e0f1403f807900fa108440c86850bc605ec0f080cf182622a42fd862b04ba0c9c168832f065202d405d868d16562ce4585897b08e22322315c17b0022005407a805f02ea18aa466c3a10fe51396164832f09ca05d23f9c0cf0d0a178c4668a4911a50f0615e88ef07821a042f089f2878305ec1e084070786005c03e801301ea01e4030817506a60d8434287f290db0c2c43647f3819e05ec0f0862b0fe620642ae85b50bc217ec185888a8fe7177c3f9432782ea0c9c19648ed88e22b9a475c7650e49239e27c867a901315942af83771b491c2640483af02d63b1427486450c920cac2b183d706ee064c3848e1e913f199417b488f8bc62782438c4f913790af615e8851913a21362f1898e8e13014c0c987090329212e4eb85ed115521263338113092d211e2ef85e3114d21162fd89249087044c41dc66705ed207e2f0881e906f17842f188c2906b178c2f0889e8f6316442b243b78bc6178444b41ef8f623b347608ecf02d637b40c9807f00fa0edc00d84e9032a30740f7864119b22e5a403c8ab0bde26823d8c015002e3b2a3d6c37d0ac50af634082bc89bf137c47947a38bc2177c4ce45c9861621aa15ec5c9057a1d7c3cfc96b11fd0af62e482bd13261d7c3cf85e110351e7e2f088f08edf17ec47e476d8bc2177c51c475f855609c22e4c2bd0d0217244d886d18bc227922e4c5c913c20af440385c911fe1b44155896a8da31e8c18588710b6a18d611f809304ed172640382bd0b9223ba315cb13164205fc57545c98bc20944404881904821ec43d183a1134a172431886350c56157c2b2864506c213a4192801b0062207c4cf80cf0bf625e45998b27164a2cac2cc875e8b93207c4cf86510bf617243b7876d0da21e7c33e83330f5a05646c9804d04ed206e1858862903314ec2d3855e901311340b884e8900f0af44048806902f128c50248098bbe17ac4d04807857a1fce4eb85e113391f761648de28f630d6420183be8f5b13a4324832a8f4705ac2748ec3089a0d7c12883bf0d0a01e403e801b00ae06540c980db03c50bee17d813f0d9309d41eb84dd89ba09c2346cc13002e26b41e2807f068919ce2c886c889bb18c42b2432782ea34da17dc685166a04fc26e82bd00fa0f141af8c1307422cc417d83268a5b06bc0d9832c85f70bec0ac832d065e0ccc0de8643093a177c6c84327827e0af419344e585920cec194432780fa0f141af8c13064e0ccc0dc81bd065e190c24e8bba864f01f41e2835307420cb40ac832707c6013427244dd827e1374196832f05920d14152827089bb04fc15e8c1302b205d400b82d1078a0ca403f8333068a26b41d0813f16622eec17dc275009a0bea193c3d50c6a09ca15ec13f075e3b0c0b781f198c609c20b2c13f02ca1eb40a4880703e236c442041f580ee)))) (q (q (ReplayFast.packedGroup 6 0x1f42164165860a1f2a09ac4470c9504966018124826713e450e4125895e04940b58164824b12bc72f8257024a12bc0f7817508fa0592092c4af03de049472f8681026a05d40b281590266201427a8479192a0e8a09ac681049a05940ac81cf0cc205d4099880508f21d3409a873f0aba0d944d58e8089d710544c044af931e04942d985dd0903178c459447d82b211f2077c1b301dd11f609988050bba178c23c84f511be1d3c3b743a38746196c4a2867a8747256c50e895884af1a0409241ef824a1a043f989ce824b04940ba83a302d607bc12b864909da2f3c23bc405077d095e12b832e83df05ac0f784ea874723bc09283a3106d095e1eb80110032095c1be8556886b004400c837c874704941d18365086a12042c8866d02ca056423b847d090f3a046118478890326242568e0d0f1239e423e443582ea148c4d843a3824a10d4126830b0e92255c434886b0746218a23ec84b0bc2178c45c447988722c4223bc4770bc2178c45d4477946617bc46a4435849a05d43a487d687470e8c2e1443386de158a194c5ab0abd05b60b687ec826704cc2ee85e3118d073e009805906ee1b320b6c4af142904d62a0853f11490496092813502cb157c323854107ad04d634381cf06de0ddc092813506560b3c45241358d0e16d42d38591024a05b40e7836502ea05943218667065e0a4c1a2860f00fa07040d9850f0936064424f80c7026a23cc23b845682cb1a1c2da816d039e156c2c8812506ee0dbc1b28175086610d43248449065230e409a816511e6114c23bc7410f1e3834481443385a2192a194c0f3117d049634381cf06de0ddc0928329086618fc2af4329824a36d20b2c907121624120b1cea9132504d609a894905fa21d209ac30b06022172092c16d0d0e073c1bb836f02ea156c31785b5026a39f41ef818b0312009c16881630c9611f4333848f02ae059454a812482c7121c23b8bd102c62a541944163824a1f143ef813f86161eca09ac6870b6a18bc0ba813f07be009c0c4818b02c6127c0ab8329026a04f409d8a98865314e43ef41658eda1f120b1c6870b6a05b40e7862f02ea04fc1ef80270312062c02986250ab6058c1bb836f08f214b421986430cce0ca445282570cd212042488157024a059223cc0270312062c3248479114a1c24244812502ae192432082f702cb05943e2447989a611e40a7470980a6058c20788068a73262425687e28a5b058c191864b0cce0d1403f88071149073e0e78565126618bc02c83db179e23246e0832e839f05d40b581630f42144473e83ff07b505b60ba816d0a5a05ac29c8513075e1c241bb84ed089a0dbc00d8649065e2cdc34385b500fe30742c8864108121034322858f04020ccc1b284f1039e031c43288450f2e24643ce891c90cb080443284570e821e3c4c9830b1c4a21ba384c3ff075e0f6a296c7091d8d073e0ba820102da05ac0c88195038a073c1b28dc31d8e13b427881b5086a1904322864918820cbc1eb832b0812103459b83330b1e164434385b50a5a21143cb887112391e5e3cb8e0c908b249c4948845179914b6100852d10ca30bc229486593fa1f5e18588648a5b1f5c4e741cf82da05ac0c8816d02d61a1c29681cf119e3b1c1ed84211881233e02f87a9880a144a334c0531b860f642078080840319a410087a913f9201e0f98257010119a64fb8a15094628020b6c16d02ea1a1c403837706de19a2466c36f101119a616888a5002a1504227864b103219a20b6c8cd0a1605d4343813f100e0ddc1b788a5002a03cc34382c9117e058c00a811b06de0ddc22781e10736142c0b688090c5e189420783df00a60202466c50b02ea1a1c09f880709960dbc4678bfb06de034440482c906ee0dbc31785b50ab60f7c32580271876062c4668154919f0b241bb836f114a00542a0844f0c9615042af862f0b6a0f7c013815702a60624466c2ef115114b646681e300f6155c29648cd814630da0b2c12502ca1f7a403c50b100e1a1a464c55704ae2292403c1750f4304fc3d083da886710cc4524175900e05d44774807858636521dbc3b7100d22fe426832b03660642315c62b08c122a6168832a894f12cc25387e4914b0b4400d816707ad12ae3f384ab1401228e4518baf0a3e2dd2451c51b0a322dc2168c2cf05a2006a450c54103e521b61448d4e8edb05943b68948909b06440ca809503c51db617f87de8d9b1b341f0417582ea10fc0b584ed1d7a10143b685390a26116c23e84331b820f5a3b6c3730c730d4c1df4433859e1504325417582ea0dcc41a424d8c7217842f185dd118105d60ba884d086609343b64805900a29dc2f188d0900b17742f488ce849b2014074824d0ac51db63b685e30bba2392219c681086620de41b88e30bde2902429c5a90ced21360ba870b086620d641a88069097233c2f78a30904713e44db481f8cca0bca126c6450a8214fc1268460902719842638676900b118c23086751b911fce2ee85e311ad1f664e9830112811eee2c585870f4f102c1cb443388661e86317856482eb05d42028e7d0a2214e603d81c1183905d616a898f00be3af4426853902ea17742f088c082eb0dcc0ba855d0cea18ac22d41758c8a05d23c5c5b117e91de62db867683df3b1438481ee8edb2a342f488e28c7318e451f85ef11c11b261a983c28c73179c2f488be8c57) (q (ReplayFast.packedGroup 6 0xe7a4dac56d1c8a1bac3b385a08f1b15bc3c6838893631a441c489ab8016329a4cec29119762f9a194c53b0651266667c823892fb02cc08e493b92760c04478497b822605524bcc3e7083125de323855e92e721cc00d80d305b925c621b84a31bea11524b6c5430b0d25ae13e8eb292cf179c44649658122335a4b1c6831ca9257e1e48e8a92b70ba46ab4959813e070466d495787de0d3c1c34955817638ba4a4c1ab1a1d12c604f8525096124b62e7892c928714f42ea4941811200e249fc3f703d21a3249ac2e705ca2d3a498c6470c7e0bda344c0210d1233da452c73d161120de1408e028f2b0ba43ca47d980ba0f823c9c46b1d451e361168e508ec70a446b8475b84fa1e323a0c2e51af51b3613f86ab0dfe2c02346c5730f26390a2aec023006d155e373869b006a000c10344df824e331c6038777001200046be448780620df223ac2c705b910860518c88875f131422e4327852237c216cc7410a062c744fc416989ea30c20b2c07b00fa184a084c1650b6a21d40b288370212058602e82d882131a140848162824b045424c88d3092d043625988a4821320dc0b285b502120dcc193410982ca20dc42385b50d5e05a42ae86450c8e14fc08481650b6a05a42ae853f0c8e191409286af1262097c41b88470036034449f8161018a042c086850b09960cfc3ec8479173a2da45d9831912b9058606881650b6a157429f86cd108e058405d8189075e132c0a843af8a7e18fc322868d12820f6c2108bdb0a221d8a0b4c165106e211c2da86af06de24d4322864708ea042600d80d10eb605a406284ed021a04241d7851288eb24d429d86470c8a20dc1b7836502ca16d4498880901a224fc24380c501f2042c08687d908f211d2243c63f0c8e02ec17b8159111e137c3ec84870aad25066098bff093924fe068863f0c8e191424f8201021a0e8c0b080c4927b042c17b493582ca24ce2da855e9097190432180c4908f0ddc3a4412582ca23e4092483782ca16d4357893305561d7c2b2855f04ee191c31f853f0a7a00bc02886851aaa212c41b88468f7719943dd4933906a24c60b288f98b6a363a3ecc7d911f124be2b2855f0a7e0df2495c5b50e9200ac11e44759306261423a898d0bf6263a47bc6470c7e0bd245dc1af03c522a6087834290bb07041a1484b85a22f1c45d4475886e11d2272c4e5109629d23d6c5410f590c3e00d816711510c1e1648842826b199c09a42a584ea09dc152826082cb264c3c782c10f1e03740b2885d060e1eca0b2c30f02c9206e40d88f0902b205447b49299306128c4c249278a06373a492c0df1c252196075862b06f22192491c3710882118248fc6010ba90c7e331831e923b38ec31b491980620b823b1c5410ec52456259890a922714fc488c36f0ab91d6e0b4875a9217111471142af80fe0aba484c28d052217520bac07502e9241e0db811a920b24e418387d0855f01e41574903836e02ec08c48fd837205e247dc35300351eb600880190f5923d6149826091c7171c12348e186be0ef246fc0eb08c2236e32482dc91af0bdc17981bd02350cb629e832c884b01d4212485b84ca22723e2c53d0ac51e863d0813f827e1f14187885a8f531ea427648d5852e185a469c409073123460b08191036203123b1c63f0c8a1d8c00d48ad8a7e158a447c88f1159233e5ed8d4d0c6d232623b84ec8f1f23bc3c789929177006c40b80d702ce03140c88145117d22e633284b30c9512ae1a8801a894f129c255486791ea0c2c43347d78fae23ca459c2f7017e192a455c07700ea0d0a452c667063d21d6705855e90e70b14163801a90cb0dc443244b3859612ca438c4e702f10cb619685d489670b3400d44b187fe10b2256c4ad0fc612cc4fb44ad896212b43f348698312062c0ab486581d62112423cb37108e18da431c967066a2522425c4f914cd05b60b689fc908f34f413048459c2e0b7c162801a8b93172447c4837852a09843128b368e7f1d1439f48238cce1124166864a902f2f1c00d80d708b9201e02e83de900b044c17840dd81ba0b823fdce1b0cce1fe632482f28fef264c23ec983095a262212bc47d0ff613f43fc4185830a095a3f9c47913111f963c788ee8f43240c43a83090fbd108e21189f68f3b198416682f28f1f0c2c430476f866a2d72196c53d0abe14f42ec840704e218a4196413f861a04fa3b6c30b10e517262e489d28ddf07b4377475b889a13a2283c507022e1272196c2750abe09c40288291163e2f9a0b5c53d04aa17543ad816b1d860cb414b81c11a711d6e3ad825507811d6e29e82550baa17642038b9f07791d3e6d38ec708960efa3a6c68313251d163a2898309621f923a2c4a313051d0640b89f88e7f27f43f684a513091c3624c8d4509251c264c2893901fa1f422cdc59b132119fe1a8839a887310e421b8a648cf710e421b89b688eb196423a867a884b01e428a441f884a107c04041258cfe16cc09289d68ce319c447d467f824a211a334c063032518ee331864b0c5f151474d45c386da118223ac74508e9136e31d84da8b6717b42ef88aa8aaf1c3447b45398122187c1408c7880b301640cb452d8eb619fa136c26d0bba178c2ef88dc8a47037c257c4c708b911f627a84f90fed11e627a88228747125c24c84090a21095e4fa84a90fc507be50084a50fcd073e03c851282eb) (ReplayFast.packedGroup 6 0x53408d800f03c9183e04d8ce901022b340da88ec8b43022c01c44b58b420e22012c4a515ca33f456e834b07d22b4c2ac80250f1a2b52252c09b094a2b741a58bd115b22b4c25a8aeb0c3608b447544b58ab22b4c56e834b070a127c2c883e905220c9c5738467070e1c7c38c895f1d162b841e384071c4e33a42b0849b14051296015860f0016129425a8bcd01360fa41c6846508d6119c5668ae70286322c483832717fa083c5678ad915b6069456a80911c95129624f859107d20e14575856b0cda1d941c6846508d6119c5668ae70362050c4f7811b161a02fc22e858909491d9630d856b0ec9183e3078aeb0ad6377430d87658e4a1d946b38747845a2b4a307c3e9179e12d604d83e90e461c946398c07188a1cd425a860f15b22fd45f5460f81360a441938d73010233a45738adb035e2b3405582e7129112d63928c450e461d1c04d83e900fe103457384670a3219b425a81230262010c5668ad3041e2b542b7874103d2347456d82e30c1d2fae048862308392f4623b8aeb0c4602445e8840d080e2b9c570846712f22fac4ab4bd188ee2bac311809b01220fa45e8872518e6311439a841d17eb146457381b5010209e414a8ad715aa07b42b7821d040d2f461a583e9179f0e245e6c56f15a92eee59d8e88853f0994108829e91d715ac2ac8ddd0b4323ac2d04baf846a00ea5cfcc0115bd2e761a6896d15b92e5e3568ca70e5e002c1d54b938eba329c34a80031d192e3e1088ad297131bec41b4b7b81220a2c10d8a4e8c730f4c31c4b69811a06845b44773842209943b94b79813e2ff24acc3e912b22b8a5b7cb6f15ae31bc37587150bfe17042e38ae116eb138c6094b6f881207041498de5064a026c0618ad1033a2b342468d771bb60bbc2568a3096d318742b6821d07af09f465386ab18f2079c0f6875304c62b5c2ff82b71832170419083d696c3100c6f28ad703da3044580c26515a513ee27d841c8c0f159c0da84090afa2b54574827d043a181c6c2808115c6026c5478b4f16022b825a7c3e70d452c0620481b50c0e020404d8a8f15aa300424687958f2a2b32303c57d15d22b5410e8567052e0a543038adb15ae31bc64186fb17e62b8c3118b0096972b346f58cc0968707140ce819b159a2556567819712a9075e1e38b4315b606940d48acf159a25540eb8e7c96871014033806d0332349446a83430c3217042e7831708322b5c6ad87328e530a0430f809107d21ab465a87150bc217fc380c57315a911de23b8231106d11de2b582810c3e02441f486fb0dee1c0463987290e7237741c68d7512ca10741a4834f09f217041e38ae108ee2b9a59dc2810c3e083c0488ad515a615cc7228c830df60a8259cc3ff155f149428946f984262b4a123c1ed048e2b7c10c8e42848f07b41458ad3042209941038cd10ace0b8c6e38ae10b8e091c62e86f9155e2b8c5ed801719e633bc5684aaf8c3e2aba59bcaed072d2cd633c8ada936b2b4c2ac89b4965b186c30e8ae315b20a3c66f49ed8136050c0258045001e004c679848d15ce122459a8b2d15ba0e541fe83dd079227b259ac48d15ce12242018b2d8cf22b6c1768d73180a08ea578c57306960fdc1c74aed891a23c633c8ae68af70fb4045822f0c3e351c01e45778af615da256c051032d05b6256816c8fa71f4c478830d13492abe0488c68953b2a74557812d16852a7609e8a9c879f091464980ac84cf099c134826515e1099e576826716950f36248864a87930f2459683cd15c50f261e783c915c12cc60458cb112f12cbe0ce846b02092cae1f4851f08392ca61fc875c964f0f244bc85c70e661cac1d34b25806203d24bcc3c912f125b601580468c0318044b64b218e421a440048386926b24d45ae4b1f8c8e173474b40c1818205ca264c4c90982142a58cc4370946115258ac53b16312c36330867695f32e24586418195f22d840c08b1495f7060457d4b1d8c863ad22accad30ab22b7258bc58b0c8e0bca589c3731cde36c2588c275199609da587c017089627d627689f509cd2c2e12a876115eb09d4550c09700c12a662c78c010ba52a5617489dc950b101c6864a7b83d2085410443d587aa02641fd842e94ef335401d43d987b2362a4f2c09113c929d62a185d494df11ec6004a6b89da3a7c273410d821a006a193c40d064d29a620684051b01299e045808716dd1b3e21f82c902e21b3a532c43d14c7199c089849886d30d341d38e3f06d1298621e8da894bf044c0a9491f8a86247a52dc6291c59296614a84209003060c0be8af4894b29bc40084a514b52956144820a94a7082c6388eb08ff319043fc4a5184c60c5c12d47998ade0a243cc4a4f87ee3b22526c29504c129261fe839c948b15bc2b98b3a82ff05fc56a468d87ee1a320bfcb0f02fe2c5a521cadd15aa2b7c520c3f703d21a361a5868c941f00845074233846600f251fc021006d28e6094813702762a82519c21b0aad28c6703825a9443381c60c4a1d833e2cfa507c2270069281636b81cc93f301d403e842e8c730fec31c49f5837605ca4f7c1bf023d27961408c3f106d1bc656d8acd159e2b543788ad693bb06744ee49e1833a04a44eec6b501fd272613d82a0938b07a410349c399e6003c64545a98a7616a42af484d909a06c40c849078176241a0f1c09b03c526f608f811d00ea34a24dbc40306b2))) (q (q (ReplayFast.packedGroup 6 0x303c14f4b3787262cda63dce6115a528fe13c828f15aa2b6c0f682eb144f083435b80ac85b32bac03b83ed07ee0fe41f98ae315be2b9c570847b15ca29d423d8c131b66140c5f886810bfa0b64513412f8ace119456a81ed15ca2b340978adb052e198c0d58ae70ee61914242858e8ee72b340d58ae703462b3c2b3846503da2b940978adb051e2b6414b8aeb0cc6126451f8b7515c2171c3b98ad2825f09e403b81a905d608343738c07020a04bc0918045151d28fe120860b14e927162b3827900562a3c5698deb011628fc34a8c5915aa08544e24c798c32187c2188ae283d707ac1418215040d31c60528ae307ce0fa41f583ed15c22b7c5738aeb06b212343d34c6982322b324f7c46508e227ba632c0ad159930fe2468ae6810b0fac0424c278382173c245c4ed0a2907d66268ad481870c9406184090382379461f8ae11802138c0fa848b02f217446134c3f864a10240e08de501060a4c1f386ad0e5e30fc5728d1108f62b741e58397069a0e9c00c8c498b82098261fc08307ce01cc36b812b0a3e073261dcae115c6024456c8d6d046e30c61ee83cb10ed30be232828b184a3adc5694c258dce301c174810498473624610c5670ade18543148ae8983b02740404c0595ce30142338ae5028a2b440d086070246020c56a821f007a1a6c36b875d0342020c03c80750eb62b8c28e81cc980b044c4c24bf784562b4a5e8c0a515c60284568808300f201d456e83cb0aba1a5434f87170e720e9420b84d50a2e14742868ae6973f067c13f875c955f2b640918083141d1ba62e78e3a8c0f043c09182e305da2a3c5578bf70c0e2b7c5e88ad48c0f044c1f2839d02260bb455781570c0e2b8c547806b021e048c17186e915d60fcc5708b9f15a91ba62b38a5915ae2b5451a821f0dd1181e035806f07d20f9c1f583ed15be2b845738aeb136e0c9c3038ad8955f0bb4547806b00e20f94089812305c62abc57183e907ce2b7c5708c9f180a26da557c2ed151e01ac03883e50226043c0918c1115be0fd45578ae698230b8c64f8a49180b2b742b3802315aa087c62442ed828e0bb25cfc113180a2b9c5cf803307ca1044089810f02460b8c6088aaf02ad30466f48bd0980b0fd45cf475b84fa0a0c56c8ccf15ad0bb60898143180a2b8c3ad8adb05da0bbc6088adf07ee256414b8aea9823357c5ea4c05822630125fbc11317ee055c04f8ae3180b0fa41f38adf17f730045704bf780d601bc6f480a107d20f9c1f583ed15b22b7c5708ae715d6181c4db475b8eb6027c0ab475b8eb6055a5e8c06b00e20f941fb8aeb01020a541488ad715b207b410d86e904091d6e56881130216043c09182e300de0f94572845f15be0fbc1fa83f715c22b9c5758081052a0a4456a8ad715b207b410c875b0dca05ec7178ace88bf2f5474c8a490026117c02389290f16264a507ca0f15a514a60a68529036a078a53fc22515a51e160cc819d03362b34567814708fe02ec08d41c5811e07141a783e717a22b6438087850e5a1cd463b819f034206740cd8adb15ce2b3456780bb14fe2cac5facae5028e326a53fc3e70c32187c5758bfd1bc217041d584d5032e29fa5e8c41107422eee6b683dd079608dc43b8b3b95a6084c56a478587ce0d3c63983890ace023c3808b3b15ce068428e875d0e621e145dd86190c3e01dc03c861515d52cee1f3834f18e60e244ab846519062cec0cf819d03362b6c5668acf1bb60b8c56a8573043233445758ad717fa0c944554b3b95a61c041f3808f0eba1bdc6418b3b044a218259dc701041e2cec56a8aeb0e8239841508adb0ace1864692470184fa2b52108c21103d209f41f4809100f210342038ae715c21c0456881a10a3a1d7463b873118e62eea5e6c12303992eee1f4841712ae0f2c23884671d0a2c36566814715c91c061f487010e4a31cc6228c77040a06ac0d382e3159a35e45674a03871215bc574422795b20244113802100721a5438e8c5915aa09f40f48b7b040a2bac171840d080e2b9c5708df912ae06ac0d38465159a376c56749ef82422b324acc3f512b22b9a4b2c49f1a622b740158957070e2b841a48e728ecb2b5404d8e8912da2b9456e827d04322b4c174813103d22a6c75386eb0e4e34c20eec5f10eca077456689ef15b225940918ad505020fdc5c7857305d2082c37386eb180e1c9c731810293df1d941fb8d6d15ba34c43918725180e31144f7812315aa0a2c2b982e9041a001c08149ef846e3a3a4b2c09b1d0a2b743b28ad311db23b456a495f8b82377c56b48ed84222bc42b98725188a39120eecaeb0eca026c0a18e8515ba07745718bd915a6012c007823719e62b6456a8de705c62bc46388a9a83bb050c0ee8e4f15b11e3656a86f91485077657583f70eca026c0a18e8515ba0d2c1c38c730e6a10440d88bbb0c3e02444b28ae5083a0f2428b851903ba2b9c73e81948ecb11943c6876515991e3623584710f1a2b94573814d1c9e0ffc56c8bbb15c51d9604d81b10286046c0078bd900862b8c59d823715b11c061a783ef12ae0e2438c870115d51c6623287190f1a2b340d887648f1b1194235847115ca2b9c0a68cfd0a522fdc6de84cc8ecb026c0a1811b120e047c040800f159e0b8c1488297052a2f640218ad915b62b5c56a8ae3041e02440f68d648e33119403e840d15ce119c2388ae5159a) (ReplayFast.packedGroup 6 0x2b3c378846905d6289c2e085670c2d02460fa814d041e2b540ee8ae9052e0a4456d8ad90122188c1728e33181e3342098c1f5081605340ee809b02622b346748143852208ea098c1f503ba2ba4097809b028601142ac80131a9a39a409887e882872b540fa84f715ae102c0a6820f02460dac56c8caf05222b3c0d78c1c825f127c0fa814d15aa0774574829d02862b34174866d025e2b8c2528adf09ee0d4456b8d4d0f4e0dac3c58ad912a21c3c402412f83ba2ba414e866d15aa050c56682e903ea026c2008963025e2b7c2b7846b144625445038b1d108504be0fa829d02862b340a681230056127c1078ad509ee2f8c74c8ad70ace11941b58c6f184a2b640cc812f19bd07d60ee8ae903ea33f4572829d0cda2b540a18acd05d20534091802b15d615b41078ad303d2391437587670f2616942d18adf0c32186c2a6835115c60e045ea84b717c10a7601586a883eb2bac0fa81dd15d22b540a6820f136907d656e81dd15d22b542b6814d041e186430d8ae315a6156472286eb0e4e1d9c0f18ae50a5214bc5738be107f22b7c1a58bce83c719b42d1414d95aa026c0fa8aeb00960774574856d051605340a18ae5159a088433682e904161bac3b3829d0682078c571429d8ada15642d141f595aa026c0fa8ad91d122b9414e8adf09ee2b5c025836b83da09f40ee8ae9043a048c0a18acd05d2081437387030f210a760ee8ae9043a3a24572827d094a15bc571834115ba0a740a18acd08d60ba4529429d83ba2ba410e8e8915ca1294571834115ba0d2c2b7827d0136010c00e8ad30ab207a41b541f5813607d40a6804a83eb2b540fa82e315ca0774574832715ce0a4404d82b5183e18b41318ae3004a2b7c20584f71ae630746748ad715b606bc56681ed159e11a41e741f595ca0774574832715ce0a4404d89c3159a11a415a8c1f0c5a098c571802515be102c27b8d73183a2b5c56d81af03da0bac1e78ace83bb07d456f81dd092a2bac56d829d15b208dc6b682911d122b745728ad505ca106c4e18acd08d606a430786bb0e4e3ac469883e51841106e17881b10286322c00783270ff6046a0fac1f515a90c56009804683eb026c569841b15b60a2438c820f046e2b6417287410dce320c60387030df607d457584f71d2a2b5c009835904ca01140f2829b02862b9461d8315159907d65698719041e106c56d874119061bec3738703180e08dc56c82e5106e2b8c3b28acd03ea0c54572476595a61c64107841b15b61d0464186fb046e2b6441b8ae307fa06c40a18aed1a550c5656d80f9026206a41788315020a11a45e0852b15cd1c6620d8adb0136012c0a186f9159a0bc4175885e853b07745758ad5053a1c641fa83e915ce2b8c3138bf28e33026c4b68add15aa077457587010e3234c43b28725159a31144f6449583ba2bac56a8953046e2b4c56c849508020844571495383ba2bac14b89590e322b5404d896d15ba34c43928c4512a62b6413e8765159a27b64e182e30b05254e14b8be88e1f0a3c0d9809d0e1e34fc0918143159a106c5748221193635cc204840b15ce2bac0d584690516215668d81048837106c24a470f851e06cc04e820f046e2b4c57481e9193608246b98cdf0dd6102c571876715d6078e30d8d66815b053467e8e4f1cd202b456d81b30a62078a056ccfd029a393c574855915a608b456e80f906661c3c56f80ad03ca11940098c0117aa0bc41ee83c912a51c3e0a68e4f15d233f456e83f506961e6456a40ad9c9e2ba4569822d015a1ae462289ec84ff371c57041fd87320d4456e41f5835209fc0fe8a8f011207d20fec09b029a14a4022804b15ce004c42a40ad835202b40828e2b159e048c094812d015200045688a8f0a5233f404d8ae700962b4c10781fd0e1e320c4f6cd7b15a907f60968a8f02522b4404d81230096083c022801300222b4c0d781a901f20ccc42a8ad9046e2b541788ae9051215640fe82d5066e19e418b8aeb02f20b4c6a687a7088a160242ac2990cf22bac74a823a8c1f11ac098810489ef102c04d8e1f052a2b6c0408ce9051206d40d78acd15ce2b3c17580ab09ee1ae4622858395362b4a27bc0ad0b06119457281e500261e9a14ecad3041e1d0464186fb0dce301c3718c5d046e2b64172828903ba2bac14e8ad7052a13dc03e81af0362183c6328ace89ef0a5404d8a5915c60844040429d95a609946ef85dd0539125604d81b3092a2b7c0ee8aeb052e020224ac09b1c3e2b5c56984f7046e2b6414181e9041e06cc64a82050dc631746ef85c10dce1d446828aeb0b8e2b846e38c0106b2304c04085b10b560b6424a8cfd005636fc1c044959802304c22284d508ca371c2b3835915d627b47368acd144e2b3c5ba8ae7092a06ac0a684d30a2e140227bc09b1c3e2b5c5698d7304262b64137826510a9106e56a840315c20ff4571840907ca026c0d98d0515d6106c56c8d6d046e1be4618441b85162b4c0f48ae115ce2b8c10c80910c3e32c456e83cb192a081437186eb19061cac39c8c77074a13dc20d4cb195a607a404d8e85028632545668205188a38c264dc56f0ada2b7c6828aea992b0b8c04d8ad505d22b3467981431a51324e18c815e966f2bac1f680910ace09e403f8465166e2b3456a8c8d83520bac63b8c811906001c106429f8c3e024413c829315aa2b5c5c78ad318de)) (q (ReplayFast.packedGroup 6 0x945688ad5033201f43738c070e061c440088acd025209ec68b82e915ce2b3c07f8105037202a4232847115b60bc456f8289066e0e745ea8311062e00641ad867905aa0b4c2c08aea802304c45748007151e2b5403e8075037a2b6c0088ae503c6159c2b7855715be004c1ce81110089004656a81bd15b60a240db8acf000e2a3c56981e90dce1c4437186dd02622ba40cc807500f6051c672804505ca33b42ac8011003a0cdc56b8a5103f5078e37387030dd604c45748007151e2b540f18ce502460b943c841e38ece04c40f18ae88b4b281437345578ace15bc5ed8ade883704c420d8299047509ee0e0827b15b5106e56a813115d208740038a8f068215642b2887e8263001c547802515a22b5420d8ad904fa0234098441b80f608dc6524131800e2a3c569802515a22b540988129159a06f40df841b15b62b9c6418529177904c62ab8ae70a5204c22abc557037e2b322abc1bb159e070456d8ad505d6326435b85568a530fd42948ade8aaf160c56a413195a6066403986ab180e311420d81311599106e56a81bd15b60b9454d413195a62b540cc841b015606e40988ada88372b540cc8d42800f2b540038adb037a06e42398acd159e106c6038d168837001c56d847303662b44043841b15a914a61fc83f108df2bac2ab8ae088371a6c3074007800e2ba456a819900fa01d4144846f159a06fc0d88ae715a2021c20d852915b218cc2d286d3039a145c21845a5833237e43ae8ae107f20fd45758adf0aaf0d6474a4529883611bc56681b115a2021c0df8ae7000e2ba456a819900fa01d410d8529039a145c2188ad50512066430c86270f062bac59486f68a53106c2378acd03622b4404381bf15ce2b5414481990da61b5c3ae855707ea159c2d28ade8837106c237c46f15aa0bac14481990d5214a4568808718991aa656a86b9188a087c56a82eb1af62b4a003cad50446001c0438ad1036206bc0d98acd159e2b6c175846f0a52356460380030d3600ea310c62d08611636625803c800f11bc0034473836606f456881271599001e56a82230b1a2b9c00384730c1f328c569447395aa1a5434c86b1177a2b6c0de81b9159a345c56741759c0e0982003cad50446183c575806b0b1a2b9c1fa8adf000e1a541f88ae106b200f401c8473003a008c56e8c0107a6330c0ba458d95aa06640df81c1036a2b342c68ada8c1f01ac0388ad503320fe41e78ae7037e07045a58ada83cf0bac56d400798b21af4358807115aa183c2b38c6f040e082c56b81e7000e188456682eb15b606cc0e08ad115ce1ddc1f8846517f518860cc807d00f606dc0df8acf15ce0fc457083590b9e09841e283171a75183e358806b15aa06643078adb0b4a2b9c0df81b5159a16362c68ad08c1f06cc0de81b903822b4456680ab15ce1ddc1f88465136e2b822d2c3f104fd165e03e8075086115ae04680890ad32b440128a8e8aa31864218427b837e06ec56680ab050904060cc81bd0372070456680ab02022b9a132c27b04ca33ba0f1c55903c514a60d881af159a316c567436b836606f40dc8ad106d62b3227dc12d151d13de0948ad0896f31ac25ac02115a502be0578ad2894b01f403a8e83008d12560d8813b15a111ce5728deb027206c4568446f826e2b440d88421825a2b3220dcacd036204dc56843cf87ee0fe41f98adf15ce29bc57042e785ce2b6a1b5cbef159d0c5664f8adc853b02046f28279051e2b5c56a8ad903da326c10380890dd61c5468f85c716c22b820fac28b04460f9420483fd08062b9c5718ae1011613ec5a741e58ad629dc1c641dd808e2a3a0e5c40b073d061e0508ce8829b2b741a588ea80130094568808f025205342b385730ade2bac57481c515c2061c04e8ad904fa002454d4187880e0a5c5fe808115ce06e42388acf19522a4c56b827d14b62b620a6c1e90412002600486e6825f07a47218a9b04122bac13c827d0802308456c40af804a2b440ce812f15c60fa4047813115a900260128ad1011e0fa4094819d180e1b5c08280ff18b6072c238847308de02a400480af015605ec5738e2f030e2b8436581c50ee22ba42b485510c4212d2098c2e703d2084c1448c46825f0b9c0128ad10252067456a81e904260a241028d590dce2b3c603810508ca11c457381bb167102b62cb898c813714ac2894091862a2f6a012c1dd15d22b540a6820f03ea02445728cfd0a522b9c0128adf09ee079456b8013003a2b4c2ac81ed1a9a1e9c2b3848318de2b3437186dd03f6099456c82e9015900960488ae50a522b9c67e8add03ea05341078ad503ba2ba42b7834b07ea0e243928c4518de2b5c14a809b159a06c4210802515c5026e56a814d041e0774574856f01222b9467e8add069614a457383f507121c946228723180e0ba41048007129102460fa814d041e2b540ee8ae9013604bc56e809115c610040988adf06960a7456b8e1f052a2b6c6c28ce915ce2b341fa82eb0f310a7656a81dd15d204c456f856f03ea0244571812f15ba0534107809b053a01ec14b829115b62b641b583cf18de2b3437587271d62119408f890705c61b9456743cf85d63344375872708d63ac214ecad503da0a0c120840108423614674829c812307d40a6820f15aa0774574809b094a2b7c20584f715ae0a0c0f68091010233a40da829d836606bc5668ae715b6) (ReplayFast.packedGroup 6 0x2b943c28c76837f021456a8adf03d2390c3758739004a2b445218b2b0c3e186c56c8d6d15d1012e05282370096048c0458ae7000e06e45758d6d15ba2b4c56a81e9037e2b7c66f828f166906fe37c868c83730a4464441b7804a2a3c56a821f15aa159c0128a8f07ee04f40d781b59c8a2b4a0d7c6eb18b21c9c34a8389000a00ea0ccc14518f905be569802117ee00e2098c085004a35b45688add034231d2097c28711c5040656a80070ae62bac2068291010103e6003802515a207145708405183a2b54148857315d5022e04f83ff00122b7c0128ad1000e03e4574808102022b64046812f16f20a5456d8ad515ae067c045856f18de1b9c64186d70df607344e485170aa104be56c8ae915be2bac30e823b06822b4c114814c82030ffc04f800701022b7c1488ad5148a05ba07cc09f07fe002456f800715a603e456c8d6d15ba02041a5829115aa2bac37c893e81f32b4c04f83ff00122b7c0128ad1011a1c0407c8341041e2b540808aeb16f2189c56d8431033e1d0428b85a48203009456881e9011a001c72186e719061b5c37d826505422b5c63c8de50a2e2b6c0cf81cc81f32b4c04f83ff0012001c04082250186290c57540c385322b4c14a8ad704de216a004c0250012004c1a8835901f22ba4082809f17b2030c0a8810115c904160098c9d15b21c040128ad1011a0d64570835115ba0d6c00b800715c60f241f3810515ca147c20b87330e621cac3ae8b9f074a06740cd8adb09aa2b345678d19091a04843ee88fc820b1c040128ad1011a37643c2857d15d62b5430f875d043231fa07cc00906b22b841a88add0692004c204802515a2001c07c8ae307ba0f2404283e70fc204146ec87850ace04bc04e8c1d1996011c56a827915ae083c732412f95c602142c88ad90c4608c436689f110ee2b6c31b804117f904165718085004a2b44572851f082e1cd438d8e8b15a503e6004835906a2027c0618ae501f22b34080c48d08bd03e6004835106b2030c04f8013008a009407c815081870f84258400980122b52055c00704f20a04061400991a60094568800915c604040828ae90afa2bac14586f901550416080800915c610240128ad1000e022c055827904fa030e60e8ad88157234c2b38409072e11942468acd033a02ac56d80851cca2a4c56b80c3159d04060048ae3004a2b442048397091a2b340ce846511a6159c03883ed15d63a54574808b05d22152055c2eb1d4a2952045c21715a500260128ad108120e5c2468acd033a11944698567000e027c0048aeb16f22b6c1758081020a0a5435c8ad70023311451a4009804a2b44566819d185d001e0038ae300220f9c57083eb15ce002456f808b14de2b92045cad5000e2b8c00883eb15ce070456d81bf159a0bac0da8ad1037602ac042851f02562772008c00715c602140458ad100222b6c0de8acd02520704573851d037202ac54a8ad48023001c571808500220404547808b15a2002456f8ad5033201f403a828900e61b5c0988acd037e2b9c28e81cd024606bc241812f072d06be24a8ae482632b540038ae3010a0664144800915be0bac64686e108ca083c2524101800e2b8c042801115aa06640808ae904461a8c1448adb037a06e42398acd159e00f434a86b11a2d04060458ad1000e2b8c042800915be2b5403e810115d615f42878add02620a24141827d15b62b5c56c81c108e6296c573855d079214746554131800e2b8c042801115aa06646644101800e2b8c042801115aa066414586a3042a2b4a07fc4831599022e0038ae3010a2b540cc8025036206cc5478acd12ea2b6a042c08b011e15a2008c56700222a3c0128ad100122b7c0038ae315aa01f403a8399073a371c009835106b6119457083dd008a0f2c0918111159a2a9c56d81b903822b3c2778ae709ae27a2008c56700122b7c56a819900fa00441cc835115ba008c10f8cb280232b54144820303fe2b6c239858d06d5002656a8009159a06f456d8289000e2b8c0d88ad1011e004454783e9015e15cc0428aea815f087c3454085800e2b8c0048acd03622b44047819915aa06f456d8289037e2b9c042861900fa01ec2b3861480232b540038ae300122b340d88ad1011e0fa40cc81bd15b60a2463b8c8318e601d4057814700220114171802b137a2b742328d30815f001c5718009159a06c456881bf15ce14745728535015e119c3f38111140102be5728009092a2b32004c00715c60fa456a819901fe2b44047800908e22b9c0e081bb15b602ac14482eb18ee317c6418123024e2a3c008cad500ea012c569820f1af500260088adb000e2b8c07f8ad107d2023c26f8a8f15aa2b4c10982e9001100460038ae301fe2b441f4808f09be2a3c00880af15c903fe0038ae307d22b5401281af036a06cc5478acf15ce2b6c04584710f0100460038ae307d22b54235801115a200940d781b3151e2b3c56d808b0f0100460038ae30332023c28f812b0d6a0042003cad502622ba41108006802304ac56a8b2f0202079a003c01115aa001c56681bd15b61d04569400781fe001c5478025002204c45748ad500ea03e4174815115a607a41048557025f004c02240ff8022106c56c813115d2001c5478ad500fa01d4569874103d22b6c0de8acd05d20814104812f0516159c2ab8adf15d6004c1ce862d19c210c2008c007151e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c40cd8ad1004a1a2c54741cb834e1b8403982e30d860d1c18b8dfe838f17042a183ab03960d3c56f41b7800e017c56a8b8f15b23074046419985de3a5a02fcad50df2017a046c21f151d017e56a808d00be2b5c0f683e501762b3c05f800d03322b7c204840308162b9c2778ae115d6069c26b85c70d561ab4653837f188a1cbc2b6889119a20cc457482e10b6e24841808a7883332b54046805f15ae0f9405d8acf001a0664575840d080e2b9c57081a709ae0d3c356872f0b8a0eaa0ccc1ed07ca02ec567800d1c8615cc3758e650e4e069c1d28ae7069e1014570408d95aa02ec56780bf000e02141888ae315d60ff41ff83fb15be2b9c2778ae10ae6135c37c808d151e021c568819915ca06dc504408d959e021457183fb15c20ffc57384d707fa2bac0128ad1031e023456c81c7009616220e3c02515a22b540428ae307fa2b7c2b9883f038e1ff40f18ad280bf0f9456a80bb159e003402f81a703362b9c568840d081200945758adf151e15cc057405f87ca01e456a80bb159e02f400680730d5631dc35686c3188a1d4c639872f05022bac1b58403080a2b7c2b983a50016390c1078b8f15b2017c2e085ff0c320ad202fc01504c20b7c02f82b4874b0f941c4436b81762b3c00683e515aa01cc36186ad0e5e0a045758c7718e602a400a8ae106fe098418b8dff06d50dfe5708aeb07ca0034356872f18ee31cc2e08dad0662135c1b5cae708122b7c2b98cb686630f9400b800f07560ea41a683c706fe2b72140c3e501520054205840d080e2b7c5738ae109ae37fc1a7828085a702ec56780bd001a02a400a8333034a0b4c18883a50d860cc41f2840b081a101c3568adf15ce2b8439784d71bfe0d3c18c836b07550cc61d286c305a60c4405d8acf034a0ccc56a80bf017a003400a80070852159c2c0857715be2ba4247849515ae0cc422885c10b9e2b9c57083f509ae2e5a24ac1a5001a02a400b81ed06323994637815f07de1b8c26a8ae118ba0f142e08248891f001c10e822315b230745474451866217342e7864b09da123a214c00701020e9436182d3062202ec56781a506662b5405f80bd0152005c00a83cd092a10a4570845106622ffc56b84d5192510a600b82d3092a106c56f831101762b3c00681a515aa02f405f800701020f34356872f069e185c00385c107561354247864b0b9a10a2247c48f0a291256169831101762b3c00681a515aa005c05e80bf000e02041e686ad0e5e0e94361833301520054573849515c2135c6ff831915ae0cc42e685c10c960eac1a78adf0922072a24acacf08a211ce27483c488a317042e784298dde2b5a1e6c42915ce0fd41f88adf15c208c60e58231079910a6003841b15be0fa4571842907de2b82214c615084e10a4713864b091e144a20dc48d03950e96169831101762b3c0d280bf017a003400b807308362b9c1d283e907ce2b7c570848d0b0226da1d2c017017a02fc16980bb159e06940068ad5062201cc00383e50102106c57386fd0dce0ccc00a8ae319ba027c56c8a8f04360a8430c83a515be0fbc57086150ace31bc56b85cf0661106e1fa8adf074b16046a64311800e020c042808108022b8a169c00715d60c44041808505a602021b5c5c106622b5a188caeb06222b5405d8acf001a06941b586ab188a0b942c1436b817a02ec1fc83f707e62b9c56f8ae1182a26da188caeb0176005c003856706d6198c332811f06220e941f683f715c62f5456f43a595d62b3c0d2800d00e61b5c33c8ae714d2048c0d280070102144c28b81d9039a2b42188c0bb159e0ccc56a80bd001a00541988ad705ca0c421b5caeb01762b3c0d2833315aa02fc05e800d0152005c00a864b0a860cc456b81ed06320dac12485c715c20e7403986c302be13545ff88f0873b02f405d801707f20fb41fb8ae715c62b7c60a8bd486d7003405486f318ba1b0c350815f07ee0fcc26a8adf18262b82198c32b04c10c460d2833304820c6451a8331126e320c2fe8c7685ab1aac3898cfe85a72b8c1ff88f085030eac18b8c4884bb0c94567400d84f200540038ad5051609f41418aeb15b22b5c006828104ba318c309428195aa0a0c56b828915b60a041928017001e0b44006828b15d6005400385cd05a62b9c16a844908a2123c06242d5984e113428a42d395aa0a0c56b828b15d6173c57085c105122b6c1408325159e0c5c13e8ad9001a35cc568827b15c601c403680a9002e147426b8dff0d8e1cbc3aa83ab0a020d3c23287a715bd0a0656a800705122b6c1418d9d15ad003656a827b15c60a0c56b828915b60a2c575806904f202a400a8007081a2b9c00683471aa2098417182cd15a2173428e88b305de2784566400d85162bac2038ae108162b7c1a7840d15ce09ec571828315ae09f456c828915b601c40548317064a2b3c26b8dff0d821b1c639872f074a2b7456981e9001a00845478d6d140509ee1458aeb000e10043ad426f88ca1464572848312ae2b7a118c4070b9637ea114c51907da28446b58a1f1416107427f868e83eb15b41458223040e1bac39c81f484430a2c2388573144d085e10d8940840702142088ae107920f9c20b41ff8816001c0f3c2911839078e56a81e915be390c37587271be6078c573846708e22c320f1cad515be07a47218c8307ee0a2c091802515a2022c5718085037e) (q (ReplayFast.packedGroup 6 0xdc56f800d07ca101c20686ad15c22b9c393834f08e20e1a039c05f159a2b541748ad900e62b5401b8adf00be2b34003815915b6057c1f283e912b202046f48a8f0eea2b420afcad90ad6013c575805f159a068c01b8adf001a02a40038c8108ca11c42358ae715ca1034293851282b301cc2b5804f15d62b5402f8acd034600dc56f800d002a001c0ac86a10f0208c412386bf0e5611942388ad7062e2b9c1408261010217042e78ae1069e0eac26a842482b300dc56f805f159a001c1f283e901022b8c04f8de9151e39ac56840738ad6013c5758ad500be05644258acd034600dc56f80a9000e01fc14b829515b62b5c175831900e608c40af83f507d213545738ae30a2a31542248c86809f2b5402f8acd034600dc56f83f7009e071c56c404f85b201fc01b8adf15aa15cc02f8acd034602a4003828d051e2b5c56d81ed147e0c64175822108ca11ac02782d515ce2b9437180850d7e2b8c73f815e85b300dc56f8ad50ae6017c56682d905d20a7216cc05f159a2b5417482d5806e2b7c1fb805f159a068c00686ab188a2b542b9820d841a0b4e0f48ad2853b00dc56f805f159a02a40038083010a020457183ff07f62b9c6048ae0848f017c56681a3001a35fa118c05f159a068c00682d483fb017c1748acc83bb323c567410380be2b3469a82e68177186430f8d2515d500de01b805f159a0ba456a4037806e1024573805f159a0f940d583fd15c60214054800d18be048c03c800f008a13ea01bc05f159a003400b800f072e0e642328567006e2b8c05d8a8f004a027c5688047008a0674107812310aa2b5205dc0bb15b2005c1cb84650732017c56680a9020611ec57381ab020e301c096856b0ace00340ee410381762b642b580170732159c1cb84491816017c00684971bd6040c60381dd94662b5205dc03715c6005c1cc8397000e02ec0528cdf0372332c16c4037802e0e642b3839700be2b34006808503ba2b9c23d8ae503fa2a3c0818deb0d72301c622869b15aa00dc001820c83fb0094004812b15a107760428017072e119402f8acd001a02a40d583eb1901061e10d821700060812081c05f159a02a4232847b1bd6040a05fc2230dc102ee02f8acd0152005c05d828f051a2b5456d8ad7072e0e6423285671c5602f635b8a348177017c566800d0152001c0408c1d010602845478ad1024e067462f40738d8a1c4c6b0405f801a02a400b80bb017a02fc567805f030e01cc5758291052e0a5456c8adb15ae15ac18c81fd03ba2b7c20d8ae704622b846ff83f118ad077602f807315d60a4456c8ad504320a5c56d829515ae350402f807315d62b5405d8acf052e2b6c14a8ad7063207b41488ad90ad6061c03f800d0152005c3718c8318ba1afc63b824902be0fbc2e081dc83fb017c0398aeb15aa0a5456b81ed05222b642b5829715b601fc05d8acf017e02f400685670b0215dc56f8ae9043a1254352820680e7017c0398ad9051e0a3456d8ad715aa07f437182470ace0b9451a424783fa1b8c02f807315b22b541478adb051a2b5c1238adf05ca013a123c05f00fe32820fec0bb159e017c0398ad9051e2b6c1468ad706322b540f6818700fe0034054801718ba1afc124815f0b82171c0eec4d5078a2b82039cad500be01dc0078073041e086c0ee4073830e017c03f800d002e01cc57383f9038e2b7c696856b1cca2b5c1498e9315b5071e2b5857318f506de3518cb30ace066601181fc80e7005c03983ed07ee2b8c1988ade80e715ac0c3805f017e02f400680170d5631140398adb030e017c03f80171a2a2b7c2b98e9280e701fc03b829315ae07b41238e43151e01cc56f418780be01fc03b80bb159e02fc05e800d002e019c03781a7033606945738ad115b62ff40128d7315d62a3c56c8ad5043601cc5278ade80e7001c14e848d15d215e41cf405f81762b3c00b805f05de2b7c03981a71a2a2b9a039c00700be02040398ad11bd20664575818715b2187c1f681b701060b4c56d8ad5038e0f5a039c19915d60e740394331891a2f520e3c2ef15be017c00b8d2c80e702ec567819b00be0bbc56f80171a5a2b5405d8acf001a001c02f808101061aac3a980730d860bbc56f81c715c2066457581b705a62b6c05f80bd0152005c3708e6505c62b5c1a3831702be13541e285c10ba217fc3258b2d09222ba42bf839e85df066457581b7000e017c040808315aa02ec567800d0ae60fdc1778ad1033626c2177c083039700945278a8e838f066457583f3000e017c040808305a62b6c05d8acf017a003405481c715be072c08a8c15068e2b9c18b81a718ae37fa0e5c1c715be066457583f3074206dc003805f0102020c1698adb15aa02ec56780bf001a02a400b839f0ace072c2458ae6838f06645758ad50ae60cc20ccc1b7000e017c040808305a62b6c56a80bb159e02fc05e800d002e0dac2e0819915c20dfc17783cd0c96173458f8ad705c604540f68cd10dc6320c62e872b18ee09240ae81c685df001c1698adb05de0d121bfc007017602f405f82d315b60dac0cc8ae10ace16041988ade8333172c2e781990c950dae0db800700be020404182d315b62b5405f80bd0176003400b88d50c26159c2c0861915be0cc45708473077e0f1c2138c6115c60b8c1f484191a02082a198c1b7000e017c040808315aa02ec567800d07de) (ReplayFast.packedGroup 6 0x48c1e3811b0232389c48a83bc83fb0094568800d0a3a147c5fa8ae683ef0fa43808085001a001c1a581f7028e046c2328691070d07de0128ad107d21c040428ae50a3e04ec61e41e587d2341a0ebcadf15aa15cc56981d71c89072e56f8ad515a607a40e58aeb1c86075e6418b8883970a641088227151d06e62898ae6835f35a4573415995a601e403b8ad902b21844716895e82b32b64569808300f2186420c83c7077e1ba44af412b843609f42b5800d000e1a64641803d030e048c6f582e30231041e1a8856b17d61074574861f1d2a2baa05dcadd0046086c05d8b3104fd040e1ae85d281872f8c56e406b80d62b6457486270822030c6f4809f15a22a3c56a8103020e09f409b856b05c6353c569410795b22b445478ad5020e2b3413e822f0ad6003400381191ad2048457384c10a5206845c98567047216f2083c2e90ee9040e06184111bd2027c5478ad515b208bc006800702ae041c56b810319a2256c1718c68820f030c04f84010c4e2a3c56a8ad9045e01dc30a85670afa2b7c4b583ef15c2173c6f040c395b2100400380c30101040e10c827d0ad6320c37d8b01053502f63ca8a8e810f3afc56b406b800e00da019c08715a200cc2b58ad9010a2b8c0358083000e00ec0dc8cdf19ba2bac56f8ae7011a08d425a81e4811b0034003846508ce046c0a28ae4800315ac56c808515c6001c019803b00023374573400188422b342b58ad9010a2b8c00380330076337c56f80710e461c9c603869f1cea00045d7403b951e021c568856b15b20214571806b01060034003807f05220a345758ad515ae15b41118c6f0dd61c9c01d8adf1bba37cc0d7834f069611940918ae115ba046c1e98deb0a5e10b201dca8f0ad62b6456a822305222bac2b6828d15ae31bc62c86950dd61d9c3738703051e2b6c0438ad1011a02a4091814515ca0b9433683130b4600ec0fb8ad2815300340038aed02350236566856b15b22b54111829115d615b41468ad718de316434a86e7180e0a3c56d812d050a000401d4071800e020c0428ae30ad62b640dc8aeb19be020456f83fb1bba0d3c570405f82f22b3a027c1a11bf100de05281b880232a3c56a806b00de01c4626400d800e005c02f8acd006e2b7c0278acf001a0f941fb83f507de0fa45758ae715c22b8c27183bd17ba39f45688525083e2b94148829702562b5456c8adb011639ac547400d809e2b3c02f8acd001a02a400380bd15ce07f4008808d15d61034040810315c637a4675809f15a22b6454781271cf5040e00880bd15ce05640fe805f159a0034054810315a206741104103820600440468aeb017a2b9c0ac81fd15aa00dc56f805f159a00340128327151e2b6466281070e4a1c9c622869f030e03ec01e4107806e2b7c56a808d15d602f4573832715b2040c0128a8f12d6159c00681fd002205646628007081a02040278acf002e255c1c38ae10016138c0eb83bc820702345758ad5017a2b9c107810315a200941938a8f04362b62081c011017a2b9c0ac81fd006e2b7c02f8acd001a02a4007819d09be091c390408d817a2b9c008815903fa013c567803715be017c566800d0152003c0818ad919d62b8c083820f011a2b440ce84df151e027402181230e4102360838ad5004a0232083c011017a2b9c01b8adf15aa15cc0ac81fd00be2b340068073033a072c5684103806e2b7c56a8573017a2b9c008815903fa017c566800d171e01cc0ce8ad1004a36145478b7b15c500460fe8ad5006e2b7c02f8acd001a0834008823115d615cc6468adb051e0a4c56c8ad7171e0a7c6378ae30dd61c9c7008af115c22f5c56e401183fa2b5405e8ae7006e2b7c02f8acd0152019c042856b15c62b640818291051a041c5758ad70d7215cc008423183fa2b5402f8acd001a02a4140420d83fa2b5402f8acd001a02a4106823115d60a0614b8adb035232f2118c20d009e2b3c05e8ae709c62b8426a81fd15aa00dc56f805f159a00342b98c8d199a2b6c2e3829315ad08360fe80bd15ce017c56680a900ce02142b58ae315b2040c148828d020e2bac56b86b30e5608c20fecad5017a2b9c01b8adf00be2b34003846508d62b940fe80850ad605645718ad900fe14940818291051a14345758ad70ae628d472d823083fb00dc56f805f159a11ac572846515aa02f4573800d041a0674568802503fa2a3c575821f149d083602f8acd15aa0ba401b8adf00be2b342358ae508ca02f4573800d0152083457581fd09ee317a106cad5006e2b7c006857318ee320c1064247824601245474231809e2b3c01b8adf09aa138c6428ae083fb10346694159800e020c042808107fe2b8a05ecad503fa056456c803715be08c45758573017a017c56681ab08e20034054829d190102f601b8adf00be2b34054828d051e2b5c56d82eb017a2522118c15915b2017c56681ab006e2b7c238804f159e0034054800705220c443908c810462048c17182eb15a22b6c050833d02ce076a118c15915b20a44188805f159a06ac01b8adf08e20034054822082b3017c56681ab006e2b7c238800d015215ac0ac8a8f004a2b44110c1290e41071e2e78a4c82bf15cc5c7807282b315ac02f8acd001a06ac62640738d2226ac1c7404f80e6013c5758ad500be2b340d1800d000e0a441888159183a31345474159809e2bac02f8acd0346))) (q (q (ReplayFast.packedGroup 6 0x2ba40368aeb03fe2b64048809f15c6188c13e821d01561cdc37f8048815702ac0048ae900da2bac0ff8ad90122027c57186230ad6102c07c8398820b30fc56640ab80122ba40368aeb03fe2b642b38ad504fa087405586fb19060b4c10340f986a20d6456e897915c102ae0368aeb03fe2b640048ae915aa087413e8091013e2b8c3118048812301b457581ff15b2102c0048ae9004a2b44003808104f20a5414b8ad515ae2b6c10e81ed0122159c1038c830df633c45694091804a2b440368aeb052e2b6c0cf829515ae07fc56c800915d22b5410e82790ad6019c0488ae30c461e0c37d86f719061d7466883e707d60bac5708ae7159a0d6420d406d80122ba4036856d15a9024604f809080db01b4045cae300ce0d040048ae915a61564116887f1cd22202036c06d15be0024574847715b2027430d806712da2b4c116814c80db01b40048ae907fa2b8c30d8747004a2b442048ae707fa2b8c28e80670116225434288928117100c57083fd15c601e4033800915d225b42ac83dd079639a4444406d80da00243a38ae880db2b540368ae7166a0fe40048ae9004a2b440038b6915b20a3c60e406d80122ba4055802515a2001c036806f033e066c56d8acf165a2dba036c00915d202ac0368ad90c3a012437d8c83036901b60558007013a332c60e8ad7051e2b6c1728c6f0dce1c44371872b013a019c00680070dca0cdc567831702f213542718ae107e62e746564067804a2b4400380f915b20274036808515c600dc575806707fa337c14782a708622b6c33c8ae7011614940f34067841e03e456c8ad315aa001c0048ae900da0214571803715d615b472286e70e22019c034809d004a00340828ccb183a2b5c1478adb05ca1b9419b8acf062e065c0b9410595be083c07c8ad915a62b54003800915d201b40428ae3006e2bac2b68e450dd61c9c00683fb07fe2b845738e010efe119456681e3023501b607c8ad915a62b540f4809d041e0024574802515a200340038105183a0f94098806d04f60a2c144828315c62bac56d8ad703fe07942068c9b15be2b84573834f0a3a0e2439187250ea2311410482e313de140426b81dc82630024574800701f22b640828c1d07ca2b54107802515a204c457581ff081a2b7c573856f034226c2098c00915d2001c07c8ad9020a30741f28ad515a6083c0128ad10ada39146418c7703422b9c1ff878508122b8c0df8ae4820b03e456c8ad5041e0024574802515a209e4148828f051a2bac56d8ad70ada067c73283ed07f20f3c57181f715cd03e614c80090475012e4f28aea809315ac150404784fa0fa42b78beb0e6a31cc6418d26801300945688047159a067407c8ae3010a0024107823715b22b5456981290e020ba454d86e71906311436b86fb04460a8420986aa801303e45718085004a2b440238acd033a012c56c870100122bac0988adf0afa3a546e38013020a2b840248ae71bf214743698bcc826300945688047159a04a40258ad9026229fc3da413180962b643808047159a0094568819d01f22b8c04283e90eba1b4c098847115ce11940048aeb038a2b842038007179a145c2894131804a2b440238acd01f22b8c042804b15b21c041f4819d164100260258ad9001203e45718ad5171e075a004c0f915c60fb40258ad90e0202140128ad1008e2b340ce812900122b9c28e8c510445012e0128ad101f22b8c0428047159a06740988aeb07da2b4c56a82e90516012a098c0f915c60094568800703fe079456f81c515c103e6108859100d62bac0238acd004a2b44094808b15ce0fe4569819d0ad61c0456a82e90097310c54d40478b2203e4232813115c601ac5698aeb008e2b940a384831c9e339456f8ad911da2b72023c59102622b8c0358aeb01f2027c1108ae7041a2b4c0128ad1000e04ec28d804707fa012c56c822504461b6437f826515ae19e46f28ada808f009456880f902622b8c1108ae70a3604ec2c8806b15d60fe4106846515be011c0158add1a621c8c36b8211044715ac0e640478b2201ac5758ad3013e0114023820f03c508860128ad1011611fc0f3420d804a2b440d08ae70f0a07de04581e782762b92098c0f9004a2b4409881a115ce123456f81c516862b82098c0f9000e07dc56c8d6d041a07940988aeb15ce12343c68ad2826313c40fb8ad9004a08dc0fe841101f2001c0f28aeb0262120c29a8b3b10f904c61f581f715b235b456e81fd010a03e42328adf06960e1c6398735083a17dc2fc813083cb101c0f340f9804a0034003811b028e2b94110822315be2b8c0fe80f915ce14d42338a0081f3003400381210236088c571802504422b7c56881c515c2089c0fb8ad91ada2b7404282ed01f210140f28c1d04f21a42113cad10342066c4aa8ae68447088456f800d000e0484176814715ca048c0128ad101162b9c0d0851b08ce088c56c856b039a1b546398964844716440358aeb15a635b43c64221828e2b94091802515a200246008ae703420834571809f08bd08460258ad8841b2b8420881f717762b620fbc1fd0e02009404281f715be0834091800915ce0fac0128ad10246073436987010eb908365688085001a001c08d8483091a2b94573813b07d630f20fbc02515a2071457081f715ba0d4c01583e903fa1c04042800d000e1ca43ae8aeb0da61cc420381cd082e) (ReplayFast.packedGroup 6 0x8c34a8216802300e45668009002100e60198adf00122a3c0008ad50436003400380390232046c1718489091a2b9c1f583f907e22b8c5758ae100d60d64633829515ae334462c8695042e360c00e8add096607845f1403980662b7c0048a8f00022b5410d856b001a001c09186070242123457383eb07f20fc45718aeb15c201ac633823319f60a5434a8adb1a922b5a019c00d000e00cc03780390086119408d8607024100ce56a803315c6011c000827d00122a3c10d856b0d1501b6171800d000e048c07d8c6880cf051408d40478ae6011a021c06707de010c570406780662b8c0008ad504fa0024547821b0ad601cc0af80478ade01ac575404380662b8c0038c6700662b8c0008ad504fa0024547821b0ad6293c575806b052a15bc56b8c6f0dd6316439386950716001410b403980022b5400480bc80670e140008ad500122a3c10d800716f6072c575808715aa00245478001043609f41f4856b0d1615bc574856716f62bac1c281cb00662b6c14b80390086352c566404383562b9c3128d2480732b540f683e900122a3c000827d043615ac00680070eba31dc66286951906119401e8205024603f401c403395aa07b41f48009151e000413e821b0ad6003400380330eba31dc66286951906119401e820502460bac01cc11b159900ce1f48009151e000456a827d043615ac006800703522b3401982050dd6316434a8217007a0014091811b08ca3572019c2e515a90096033891f0c71000656a8009151e087c569800115c62b64012803300122a3c00380390d2a31640f58e4515ae2bac2058cca8073002454780210b41000656c8025006600045748009151e001c035863307fa2bac665843115ae0a1c56a81ed0072083c1038ad318b2008434a8e8d007714cc5684039800e0004574802507fa2b546658ad703da18cc0358aeb00660ad4158828f04c62b6c01c86e318ba04bc1228ae1159e371c5758a7516ea23c201cc00900762a3a012cad515be00045748025007218cc0238ae100ce2b741a5806b15d61be4021406787a610ba023cadf000200e40358aeb07ee2ba43198033069e0e2438f804318ba083c15a82b1051a098c56b81ed025d010e49f8ad28073009401c804315ad00e601c8ae115be2b8c56a803300122a3c65c8725188a00ee10f8c6e80732b8c01c803a8087001c665403b804a2b5456f803300762bac021892d15ad010e1f48009151e021414180ae80732b545718adf00022ba40048a8f0c5200e4575403b80122a3c01cc28b043e00245478085149d009656f80330002009403f804315d1009603f8009151e001c1078ad315aa00840128aeb1c8a1bac62c87270d2a3a3456885a115c633741fd8ae715c21dfc700808d159900960048a8f00420034003806b081a2b8c57380851b0e27bc1718024806700040048a8f15aa00e41078ad30042011c56f85730aea15c4575806b0ec62b8c131808507d2040401985a115ce1a5434b871d0e2e1b740fc82d700ce101c570834f12ae1a2423684710c7a00ec05840678ae62bac1488c20808f00045748567008e2b8c6f78be31b8e0f82023c009151e0004574803915a600841078ad50ace011c1f284090806102c5738ae115d60a2c0248add06a20e6c284808500122a3c00680070b4232cc34a81ab034e06b438e8acd159e2b6c248848904de120c0bc832308ba38d432583c70ab60dea024c41107922cc41a685a10be61a5438b83a6808f0024547803915a6008456a820f000e168434a8c590e822b6c14780808077177c26b83aa80732b542b3800115d200e4575857315be371c01d8ae31bde2f8c1f0403b80022ba401d828d008718c415a403b810a0004574803915d62b542b98adf0ace371c57083f3051600245478ad703da171c01d8add06a2143c1cd88d3055e2b9c13185d7025e08a437a8ae51c6203fa01dc5c708220fcc01183c9069a0da4593854d0b7500e63148291056900ce10a81e9004216840fd86df0d39000656a8001000e15b42b78aeb15be0a44681402594f6008417c400180122a3c11a802515d616440048a8f000e00cc56a858905160004665808115ae00ec1478c6f15b6316434a803d024602a45668deb03520bac1e780be80672b540128aeb00122a3c003828b0002332c0408ad7007631bc62c869500662b7c1fb868a806700245478199007100061458009151e001c03f83e500021a2c56f8cdf15c6186c16981f480030024547800d000e000403880330e4a048c6228d23023100960048a8f000e00dc1488ae30102101c570840b15be32e4393869f010a05ba004c0670ace0094004804315b100260338567011600940048ae90c4601b2012cad500922b7c0048ae9013e2b8c1f4809d15b2020c03c807700ce159c0128ad1091e09f4048804680cf012456f800915d200945688ad50ade019c03b80790106027404f848f15b22b8c023827d07d202460fe8dfd136101b656a804900da2bac0048ae9000e087404880810802072c571409180122ba410e804915be15bc0368aeb004a2b4414a829715ae2b6c6378c0f0f05019e0248adf00122ba456a856f00ce010c56c821d10dd010e0248adf00da2bac033802515a2001c01b829103ca2b8c0408ae1010a0fa4206834f15ce0e240d0851d0e4631cc36b8735039a105c09183cb0056010a024cad50012)) (q (ReplayFast.packedGroup 6 0xbc47d40038c1a185420385d880032b540038005001a0a241418adb15ae000456781971bed00060018acd05d2000459d8009151e001c5688127010612da003c005000202843808ad8800b2b540018acd0df22b4c0f480050d2a31641748204800b2b4c0048a8f00421be40018acd0002020c0968034800700040048a8f000a028456881370066002c62c8001000a000c041807900ee0024547800705c6199c56a8011041e0aa4668802515ae0b2401c828b15d6306c3258c2309122b7a01ccad50016316400382e30022083c6688ad70002001401280030cce00cc0508ad101061d7475d819b04b9004656a8009151e087c0084033800231c4002402595aa002c62c800705c600045698d7b11562b6a008c0070006044c3d9400795aa001c006811900020014050800300120044005871d000200140508ad1014a2b8c001846501060024547800d07d237cc4ab838d15d62b842b3856f15d2296c56b82830d4e06840d7401182ae120c56f400b95aa1a540048a8f043e000400280a115a2020c0048a8f026e00f2002c003000a2b7c2468ae709062b940048a8f15b22b54000808302561b5439a800b15c60fac28c8417083a041c5f583cb0c3e11bc574400b8006001456f848d15ce120c5728ad900122a3c00080a315a204e40d0851b0445001656c8ad504fa0024547821b0006119400286950e3a31640088047040e002c1c540118006119400286950e3a255c5708ad915aa09f40048a8f0002020c10d8a4f15d61a7c39c86ed15c60fa44b583870ace0d240ac400580122a3c56c80010106003400380050232048c507400580122a3c56c8ad50436000c232800101060b8c0028ae708fe01b2002c27d00122a3c10d800107ea00440d08ad11bd216840c380051aba1baa008c001010600246628a8e80072b540088ad900062b7c00680070242046c0918001010601e40048a8f0436009402380a703b200f434a8513180900960088ad904fa0024547821b001a001c090811b05c600041058c590d2a2aba008c00315be003400381210236181c09182e30002020c0048a8f15aa087c01e869518b23624000807900ee15cc6108aea8007003400381210236181c091800100f20024547800300ce327c00880a717a22fea008c00d000e046c09181210002020c03c8009151e30443ad8ad480070034003811b000200240018de902ad000e0068007023600040048003004a2b62001c01115d600245478ae50822003400381210236181c0918001010601e414c80a703b208bc01e869f0e72000c5f5810715d22b742be89b704050046572803300222b62019c009001a001c08d8001004b02840ab401180122a3c208800d000e046c091800100f20a6405381d90af6000e28c81b880030024547800d000e00040198adf004a2b8c01d80030812102c5738aeb034206ac5688acd002200e40338ae50a3215ea01cc03b00662b7c001840915ce06ac56683950095004601d803315be000c2048ae703562b340048a8f001a001c091813d0236120c572400380122a3c56a803b00062b340d48adb000e379456b80390d2a31644ad400380860094571801100662b7c0008ad504fa0024547821b001a001c09082e300721a5462c8cd1040a082c56b80030ace26dc685808115c22b7414a804915d500e6021802515c600cc56f8009151e000456a821b00720c52021c03315be0024547800115aa086c2b5800700862b6c6f28ad700be159c6378c590d2a01ac241806d95ca04f401e406b80122a3c0008ad504360094571800700662b7c0218adb1bca2b5c02f856718de316434a803915ba00ec56681ab15ce121423d8081138a1dca02fc04315b600ec0128ae300662b7c0048a8f00022b540258acd03562b9c28780ba80970094571801100662b7c56a80010ad600245478483091a2b9457385191b8e04ac5708735082e041c1e54043807600cc56f81a9035a041201dc01100022b5413e8009151e086c2b5803b15ba008c659403b80662b7c1a8803b15ae0094571803315be0004003804307323794040839715b60a5459b404380122a3c000856b15aa09f40198adf08062b8410d840915ce37e437b802515c6102c6848aea80770094571801100662b7c0008ad504fa0024547821b0ad6399463b85670d3200e456e83511a9a012a01cc0230b410096008803315be000456a827d00122a3c10d856b000e0ff4012806b01020a5456b803918ee399434c85671b06030a01cc02500662b7c1fe800701020a5c01c402580662b7c1fe8009151e000456a821b0ad6001c02180391bca2b5c02f856717c62b7401180250e5a1a64641803500da3342012c03315be0ff402f856707320d24524802515c22bac00380430072379456b85c700220e9c1e38d1300de2b9c0d0803a80df12342958e5880bf00945708aeb00662b7c1fe8007008600e46f28ad70b8e2b540f68011000209f40048a8f0436003463786e30dd631743958715049217fc18b8619085e0f1c1d484d502ba017a021c00115aa09f42b58009151e00440198adf07fa086c0db403995b60ff400381a9035a067c5668ae715a2123404d402580662b7c6e3856715d6009456d803315be300400880010ad62b5413e8465191a2bb4566402580662b7c1fe8009151e000456a821b000e379456b8dc70ace00946378add18b2) (ReplayFast.packedGroup 6 0x272a024c64900910a0e29d828283070c840c143118882170a038c0710ba900c601880f6861f16ac7344309854608e2182c27705f209d2181c3c107060be6151826085eb0a8c11d415b8cd6056a177c23305c101261628233009221ca0e6c1cd134d0bb643982da85d709440f942e7819e2c6216cc5dd12cd070e19f81df038505fe0bf880115f62d8a122cdcd05b9039e06e820305be039c04580b284071924163870c83330b6c17080e710e502b62f1888c815302a4056819905ce066405482d90b22091443a820285d30664173c59110e906560b3830f032a0cbc0c880c500a214c471e8e1e812f0aac3a4809704ed0b961c1827700ae24ba16cc5b31162178c50c42d785b60b561b882c504650b4e0dd85128487229c4eb824312c10afe2408a2481532c540cc82350cd6300c0544199846a08320c2c18511fd05360a685e703310ac632382f6855f0abc54385e1147903c608980f0824b112409242af8bba179c51d42a786a2075a056c0ad13210a865e3829a821b0dbc086429f8b5a23ca14ec23310890a6e09583ae853314f441140978132362c04b891c8523043c19d82f08503354417841258cce049211ac281046a16444c0855f0a7a17844c7428d86f23662140c2350b2221d41408ea88517006c6cc8910851323342b2428788f22732142c45713050a0611a828106de0ddc25985910abe202431f893c850714fc0b742818f6208d611a898a835306a42774235846a16544c6427f887a127210bc4dd14e5080e101821710fd09f621f8a6a839f01d40e7427b805e065a139c43f0c9509be452879a84d7051417b426786720cec040423381da08ca132c45d08b60db4095425f88822f1c095837508c509762a386450a8a04ac22e41ff859207fc1954249807e08f211ac591046a19943008840848f177c4c74245855608ea05ac0b502ed08d62cd898a8467036400d4231859a24f207fc0ff11ad08b649c830510c105a6223863a82b707f460180aa81470cd40b484f502b6028a055c993015308cc11081fd1316085411689391c1e20744ae89890152261c4c187f70156261422285eb1302177c118898e845b1a1411641bf8a0606fa119c22303f908c61da8a6b05c108b64c582298bca2642113c6090c160202110c2211271088e06e821484430cd44ae421d9c0e097a10dc8ef10c20c243e842178b32285a10ac9051325084603b8bec83fb08344c941db80f201f40ed41b7836e07f44f5420d92720c04477420b837a1272104c23d1a6608ea103c9071099080e2ce8595110107fe48382f483fb17ac2f289f083f330042c740ab8ca610dc15f80ab0a9e155470840ab8ca610dc33787890e7a02ac2a98b0883ef135c4ff41b78bce17ac50d41b5836e06d20facec51b4e09440d441ef86da116a050c0a1051a0ad20f6caa5026e2d1a0f5c12d02522aca0c7c22b043e2e1a031c063031d079e10c8ab683cb2d9c1748b3e83c7174c2ec82951461060e149812e8303130432f877882fb2be40c0818302fa2bca0f0c9c713a213cc4df41dd884a14d20eccbc90655013e28e804e83af199c24c8e5d0c9204d609a810c839b10ec4d441cb8c9606a6226844b0035069642785e11061068e5928562814f01040ec80a6833b152c12985d48337066c0d1819d03522d920cdc1cb033606945a041cb943a2cf20e2c25504e5023e4128a80809f0f9c047804f197d05be0b78bf8837f111424b41b980861ebc06787c8814b029421841b788ca129c50a84a90fd906d62538a06835f119c2348b54835b190c32385868357101c71b41a784a607ca0d0c2cd19cd067e129854b03e5003621e800d09760414095835108b5066652e85e1145902a627a80a8830f2f5c2e941858bba1784486416f91a63972054c15b0151057e5f288e109310576259883a82b3305c592403d807a1fc406787c6829b28ac2ee8a2c827b22ac178413b8a7a16dc2af413992762692098c2a30552020207cc0f9139d04be321864902e904ae06a80e30035049e32c88e682430ec458741078982297a061c0a50185011e331804681130224533410589762992080c5b710e9026604c83d881ff0b3445940fd87da14e207dc6670a0d025604a8d8a81f31f6c0e4882681e7131461440f1897e126a066c665162d032e06784568193032454585fb151903262fa85f71511030e2008620817f20646c78ce30ebd02f61da8a6b089a03c4018802d1c3902ee2ec85d3052a185205cc18503de27da026c04d04ce2bba059c49901661c32058c25903e502be0188459182e03ca055c2bf0ef902a661a80a38f361c1c3a584db063901360268267169209ac5a8409b8fa20c0c49c40918b420fa472b408d832600b40c8408b81721d62043c8db08b902166cc8562810700b403040738cc630e44028113060e19243238497093222ac20481c10726020445c828f007e08e2038c5d904ea101c71c406f8032096c12f82951d0d01b66cc856080d7095413a40678c0a180a02fc87305bd012e2b0864705bd01261ba8460808f15141c985848087010c06580cd1021010e41c80c9122d00f601d88330192243a01dc0cb019a203a01cc8e511b21054461403380662d140968ab0806704dc0948aa2804b190432482f4804302945f8401194722a72006c4bb1b65002e07682de8013191c31f82f2800f1f2c19a87ce800b)))) (q (q (ReplayFast.packedGroup 6 0x176410c85d280430b6c16286470c86192400182e101c2034c01480ab0042223a014c00b015600863e288fb03c500460e489d28007300c001400783620c7a001c0070d06000a003c00705be02aa003c007010e000c0038bd308b60b5c34180aa800f0b8422c80ed01b2021400184c30155000e00382e1002203dc01681ad00060b6c16182c506120082008c00705b6192416182c505c2000c0768233002207bc18a82a31542008613082748023001c16d82c3035a047c16386870972047409440079806001c001802105c200a400580110d0205b4018833f03be218c563813716e5004600581df007200440188101009500c63e185e3100500861708007004200a601480f68043001c0a484d3020200e4266865f05b600c407b8649005a00cc1f18021093a029411c4021804208e2025c33f03be04b2019c14903be01b2003cc0305c2001c019868105b6012c0554033800e0b8422c87490065001e601833f0006077c10782e105b6385c07686490c860b14177821d000e012c1a08177008a33e404f809d00ea01e46f081191ade066c22d88fb06da0d441068c410e1a01320bbc0390021012e32482d508b500e6627807b00ea0192003c2db0c92000c321821d1c2e191c170833f00161164003804519f2027c04e8de104da36c4025830f0b6e03244318bb117362bfc01c400785c2116416d86470ac60b840038129867e077c11081290fa103f62d88686800f25f425c80aa8007000c16d82e1058606b408f800701ee00c416f802d067e077c07e812d844204a414a406d88560cfc11081290fc21f8c03687e906ce2e82094c12d026e04a454f412d968204b455640fd989e165c1f180b7931602ce2f58980800f000c16d82c30c920b1417080ed053a02dc32181ad067e0b1c32381df02ee02cc08e850b0022001c12b831501fa0cdc45189350f9906b60228cf9013a09da059c0b306b20e441c980ba82ef0b8407686870cea08220a4c68109a502f6439806f070902de00b820a8007300c00180310f8a00cc00182e101ee00a4601833f03be02dc4be84cd0172004400380fd017a10ac0368bac81fb142c12b8bb2816f000c01887c505c203dc0148c0305b60b1432386430c9202dc07e807700ea01e412d8119029202f410b41498746175426986150b6208f207ec0a301fa01fc03240fd8102242411c40a380f60196159823880070b6c170800305aa1f12001c003180600ce34080aa80070b6c17080b718060b14119827d02ee03b419f8647029201dc03a807904b60464288838500ca06b400182570146001c5818b9904d22e2a001cc0304b600cc055878b000500ce601825b01da0194215833f03be066c119827d0a22083c26881c30c2a00cc60e804d83c208840f58129009a2d4c5af80fd16b107ae5b68b770c3e2dc20f0c1e1126a251a0e1c5b1041100ce3f98032835b191c321827f06b20e4c30a85da82930b6c1708c03058a08cc13e814906d2028a0a4c2e105b60b141198387065e0b6c17080b718060b14119827d02ee077c4be850b002200cc0e184d103c206b40a4867503d506b611385b103590e1e16d86470c861924601838706b2078a1c3c2db0c86080c25c868684fb0eec13e43858c8e0dac439437f84b6000a105c3bb13e9070632186490382082a1b5c3b30bb10a1e3d484e8842f085c2f485e70bca22f210bc21711ba17bc51b42178bd617b44604149842e0a1c2c98148842f0a1c2c9821681471edc3d287b90f82028c3df43698bd217b43ff4045808a00a4170434f91ba178c5414141828208ac10f8b848123024424e434d9522087c0bf41419572084c55f40918282124a011c02301210c7e67a8475023105a618f8169003503ae71b80ba809303ac024434b885630041fe83e100a610c21a3c5970856005c1d883d5075a05e425e4345945227cc20a8a1480db1fac3f084150fcd012e02580ed00d90d063f485ed0f790cf64bf89448677252c4b4876f13d213f44f343378856030c74342958fd217943f5422f84262b0a001c0030ba9086614a825a83db07b410c821f158907b6560822f172107ae0f581ec866b2c2446540a587fa02920bac2e101c2300c02f827704e2018403b8174866308bc115821f17050c76509831d10590cbe02280ed05c101261b68048864f191c1b1431d92de253c0518a0c85bf394c018c03105c107767048dc503b9083621f832706a613b20adc6510ca626ea071cb131b6203540718d98801724e44c78905001608340ad805f80be0384069808506de0bb202fc2df00be191c219405f85be017c32384e0848b35bc12242dd83a612b209cc4bb1aa502a6335810880170c74342820d001619ac16e87f6812b025413b400b920a1e8c09c800b0caa02a209cc66b0bc204e2072c1090d0d002e072800a812f0ca42da80968657009c6b68276815302a419541cd8cf60732195c66f0f121cf472982db05c20d9416382c5018e038400d845706de1b4216ece0f1209002e00582df12460de4439404980920b72193c43f11923a82191c5bf0ac90c86269870c855b23a413a40e98bc2215a06bc0e901ae36620dcca9711f6201a097c077055a04bc13840438372010c3fa431d8bba0c662f089a2823f0aac18a4063823e376c4be80750362018a18bcbc704a2392218ac99904ed002e70b80850ac6191c00543138ed2) (q (ReplayFast.packedGroup 6 0x199c485864b01d601f40ec41038f8a01941b2809f05d21a14080c80501fb24a4043c64f0cde1e2439e808681ef19ac6c786850b7903b63eb88671bea2c22073c185061a039a074ca57055d039e2ee85e70fdd038633f86c9081d037621e8a61020a234c1b8845a818316f406040d982fa2bdc548886d02fd035e004856281a70b2c0f940ab876e0c2c05540c9847e24bc01585648187044c0a98a63005612aa060c9310abd029608984bf0505010e052804308ad02f61688817178e006c22c8194810b179c04240b981ae18aa056c0ad113617bc48640b58bba179c41740ad8bce17a444b40ab815603a442c40ab8bde02b2052c04f0bce17a440580cb112d028e0608286810f013c04380839612020a035cb0b005e01aa041c083145d027e335809d80ca07f2048c5e90bce22ba043c5e908ae2c2440680cf1131021602785e9161222da041c04f0bde0cd2037c535081e0742036c2530659019616080030459018e6cc81ca80a7150c54c404f809e28b42f788c6809f17a42f388b4809b107c1ef40498faa35440c940318c7e19040188032808f0dfc03f80ea808b31b473b403980ce1752019c7d510ba13a2018c29705261752001c2c1000500b620680ba805317c474340118fbe004441540238a0a03aa010cdc718a6174a00cc5b5125d002e6bb8286800f01e403240038006037400386830429001e60180030332000c01080070016000c011802d04420cfc48980191d0e0c0c0378031069e00a41218b9a80633a1c19e833f1d0e00641818bb9057e164c4c64023800e002c7438003004600b40248221067e0cf401880dd099a02e45da40319d0e021c32f8351003219d407340298bea275a011c02306b6000c0148007005a002c7438221067e00c46eb84e7009900c61108023000e002c743800300320c0c016806f07220cfc0018029000e0cf45d58303078e0b8406e803900a633e40c6818b014601942188b77188209e45d8804f176d008e0488003000e00b40058e87010e237c1108349067e083c1af83b1068e00cc232865f00620cf45648ba9174a008c5d84033800e0cfc285804c8063005c00c8003008a039a016c00701fa011c0058329000602ac2a2806300520d441a583da8017002c1ae8351005a158403688c4805b000c003800b00520d4401681030006001c043810111be020a016c5b10059002e19f800300da002c003803306ae027401888650202037443180c9010900c60018031006502760318686806700cc048c2db0c920c9a043c00b067e218c2dc80c910ca0374042c4d302da2ed2019c00706c200cc031810100060d4c46f806d0107088419f833d1306262c2ef82bd174900ce1b0806d000e002c431833f085600cc0648345176101b600385490ba60d4c3e281b6808b000c06e8045099a01d460682fa80c716c44d74033805a374c2c2402d8b5602aa003c0030332000c00380218d0200ca003c0070006102c010802d0c1a184c2be8142805b0d74014840b01760d4446f83930f16037426640218006001c1a888df06b600a419f802d001618344318393004201b2016c00706a21f1400180dd005a012e0098208805b001c2be85b880530d640cc40078006001c01486810c4a066448980aa8053000c003802d0d0e00a430685b10cba18340cc85450b1500a6080804b123201241c08019002e0d5c01481b901860e0a025c7d903321524037836a805b001c01686810006001c0168033821202aa016c00303320ecc1d8860d0d0e16c432e804a8043139c276840d05a5001e0168101000e000c16d802100632d5c1bd40218c92191c010402d8446000a010c3630331001e00180dd000e000c0cc8019038e1d7c203802117ce0c52010c2db0c8600b47138020805b000c0cc83531ca602aa003c2db000606640098643000e080c031835311be0cfc05c82210e122d6a003c00303320d4c46f8e27000e00b420384cf0a26142c34083bb02c900b6321800303320d4c46f835f002e101c1908149005a1854306807b07763152016c643004316c42c54007800606641a988df099a190c001819906be004c00b849d1206001c08c80750cd1000e601800316fa008416d82e10c920ae432186471c1e031c016855f12660ca4729810100be164404282ed06ca0d4c1a88241006636b405d80310be201f420680b5012234bc110833f0106260c04381e516ba2d340d781f6810f25444b8894c8107088419f833b0106115c39d85e70e0a0c6c4b7408397be27f2019cb7d00be021416d82c50c86192417c8174806300c46d6402d80062df401982db058a02ac341802d0d020c7403bc5e5131500ce001802101561a0c16d82c505c22df4019808504c201dc03d807f01062c42019c00316fa008404282e105b6190c3238e0f01560bb4043824f0d020cfc1bd8221006619dc04e85d307760d641dc809f012608dc13b409f841e08e41548ccb013e142c3f98b8b174e2e8c5db8a411729027e088815e813b191c32485cf1ac61852019c03305c1021e2d881f10f15021657a827080db132c100850b09ca2eca018c0bb00fa103412284ee804300843408030809b1fcc19e8bb680630084080803104d9012e2a28c130b1500e6306833d113a2e345cd8269160900ce0a58675047900c6001803105c20b6c07080bc806300840808681042d00b609089728053) (ReplayFast.packedGroup 6 0x8d44948e0d0f121cf40374041883e02040988055014d00ee148810f05e235440aa40398cd615342dc86850a9a19ac2dc82ab00ca091c033863f00760a440e2825500aa00e201dc0670c7e190401889290a9a19ac2dc8065048e056c11a866f0f121cf4265804102160bc41998c33115636ac02783430076031c0e6879708aa108a033c2310062153433585b900ca091c020c66b09960aac0018239008200fc07a803b00ce0674743801a8077043c0a881b305e100c603885af00ca1c2c262803b0cca09740428091011a0b24018825f0c9502361a18d51021e0232048c07f052e1d0a046c89f02aa00fc2594085903e1fe4165829a80e301942a6866b0b720aac11c8041007e091c3b0807100fb0b2c0cf4071978e09940a5814706220bc4498801b009e1f540d0406f8bca240441489bf05ce26ca036c0150596235a016c02d0ba500de0b280371496201a02cc0db00b1019600380b6809f01ec14980388063151c0184043802e049201ec54701a500ee22081ee80630b3c175402390362692010c5b5017d001e032800706521f92005c0b50349001e0328ea90cd6001c0058021013e008c072810900dd008e06f89230c560de425981090a7a069c1508686804302ac01180210016001c6158031178600ec0374031906a0084005800718560ba401d815b006100ee615803c801701940058ea8804b18fc1188d988017002c003809f0cd6009408486870ac618fc3e2803b046201f201dc1d500da158a012c00b00471f1441a400b80ca3aa40058007013e24a4011847c80170194754800b000e19ac08480e8801719ac00381090d0e19ac04f80070212002c0b5836505d200940ea815b009e19bc06387890e7a0a12005c00b1069008e0ea8435097e044c4bd815100560a9c24340218152001a005c66b000e042403280210a7a363c021800a80430084335800702121c2a010c09f00ca0ba4754853d00421a1416483650046056c494866f0f121cf401d406f8c1a0754615892501be03cc26289230886118c1cd83c306f2065c0ee8c2d062e05e403d89f9037601ba036c5410a7e01b403880d10035020e06d827a80fb158c19185411b32015c182407180ae023413a832501ad01b60c8819702ce01ae02b8d98809f305c29e81970322015c6e1837d1b5a02ec1aa807d081a21c2021c5bd086a305c1bf807f121202ec11c803f11f500f60ea837906e2249406f84c5054201b40ee81968077013c0428082800f01940038ea8801719ac3e980ad0bce1daa003c66b0016001c34340318cde1e1c5e580fb007a2642003c00b01d2001c3e2837106f20a8404f84b3001614f40d380911321002e032807100760194003809f00861a140ad82e90f8a14f447c837906e212cc0058bc30cd61724337878717961e243a58867024e17c42e983a1178a2052005c53d087e09cc018800a807700ec03280708077027c003806b007501c63358835012e19cc3cf404782e20832021c4bb01b900f62f3899b0266267a005c2f1021e002a01dc7c506e20de4259853d1b1e00ec01e80150886035408580c505e20adc2ec81ab128500f625980b1003500ee367801b0c4a09644a140198eda2402003c03b01d2019401d8007012e1f5c01e8867086e011c1748e0d0f121cf400c403d800e00ec032809f0cd6024c07487ad054a010c01e812f00e1024e032809f007619ac00382c900860ba4073847d0076001c04f80650cd6024c75440e981e2179c2ee89a081cf0b241578e250f0e2f2c0738daf066603a4078c31913bd039e0c280e70ed5010e04b88430f4100ee3e2836505d2010c01d892901f2056c33787890e7a2c2407d403b8cd6010c3e28365000e01ac04f806505d20a6434380f1004a03dc14f849f0c9e19bc349803a80871f141b2800700d614f404f806505d219ac47c87a10042010c4218805115607046ce803880d701ac3e240fb937e179c4cb40f99366179c4ca4093814a158c2af843502b216f4183808701260c1207bc7c50a7a01ac14c802501e203ac0ed85050a6a10040c340f19ad6249c2228dc701f605ca076c5fb01f100f633382b1001206f447a8c9704e100ee22b8e81007600f43d540719b16158a012c53d0f8a044c33384bf037e01c4127802101e2298c42e802481570194754401988aa23bc067881c800f001c1268065000e02ac4958018810f044c25f8152808724a4076400780ca021c00387c506ca0ba407b866b02da38343c4873d0086013a07bc66b00ca021c47c87a0810f03f400387c506ca14f404f806505d2008407b88f9010e199c08988430c920b246dc8a211a4a250a043c66b010d03de07b86670226210c32482c91b7228844558bfd128503de33580f681fb1f1404f806505d203f41b28100810f080404340fd800e1f141b2806505d219ac47c80f7100a027a07bc20101d9008e485802301e1011e3eb84a310cd001e3e2836500ca0ba4335804701fa03dc08188f90232011c07e80f7020623e404f833905921f1421a853d121604d4075802b000d040e032813e81fb1f1421a853d18321a142ec8a85128503de3e2806506ca027c17480f711f20c1c07e40478a7a1f1403282e90cd6040c3d088f90222305c21a836506fe011c03d8173124e1d1404341118cd6019404f81030f4223e43e2853d05d20d94335811102331cfc04341118592))) (q (q (ReplayFast.packedGroup 6 0x21e2004c1d30a4600240f6800f856a028403f82750a260624274804c801321ac4c885e7001217dc44540099322179c4428041110d001e1b883790011001600080050d021e3a002c00500ca0174003800b8cce0b2c45082f705e6094412581170685001e0328005059600540058665007a001c46b400b800a0b2c032805d0d5e150400085bd0cc2228407f800785ee0bcc128824b1151001602e80050cca000400b8001000e0044260800b0046179c009400b80ba001429d8001000e004426080130016003c223839306c60ecc2ee879e801714ec0054007800201740028665000e005e429878e800f001c02e80050b52132a003c05d000e0042002c01100ca01740008007000a199c089884305620b340d180c1001b210c16482cd0c92041c260802701860032002c0050d0d004e00c89e2801b1f14156400580ba00143e28b22800b005c330806500020174008800702b2001433b832b02ae1dec04a400580ca01740088007002e305c330800505923554017802b1d7609ac13a8df700250016000805d0022001c00b8159003600140a7813d12d90016008801b00ba001c00b8c17028e35dc006801d1b1600bc00281cf035100766bb810f182e1984032805d00260164031401382b2048c131802905c6007440e834d152205fc0be81e903f61b6c36e8c590d2e08140348034801b00440a380010036005c264800d009a00b2006c00d06aa017429f80131aee00040088007002e0564075807900c210ac010400d9aee000402e8011000e005c60b815908561984006844f005e0134010802d85b2220a010c12305c614f40758d2100fe01e415a881d1522022406c401b84220514140401780ca000402e80110cc2005c00d88ad0011006e02d80d704ee0f8c14789c0802f0dbc1bb8008800f001c34384c7095e116c1b8812a8023000410d400f8a7613842598168801b0df426c80098462006a003c6451c522f1a000c0010d02001c084805c800f003403280010556002402e832912661d242da800704ee14fc04c8071119e003a006c0010d020044084800c8023019400082ab0012003419489330e9216d413b853f0a8218d402d8099119e006c007c637135a1034010400d802e0006004806500021a0c006805d02c60ca425f811303aa0a0c016855e801b0004004800f00ba0ca40068ea8801f0024000800f06520044006c4bf006e0032008c0730001003e00880018012017400081810d0d002e270810c80030194004805d001e1a1c19486670b6e208409d86af0abe25dc33b853f097202bc1be80c9005e0aa41828001032e22ec45f40019312077c306842b029a061400582af019e00040198b1b01da2cca019c3d109d6268a007c687001201742db800f051100b601b811312f6054401f8237011609c44218805005a060a004c06500120aac02e85b50475005e340806e80132c8c004806500ba005c00380e312520ca40ad823500fa14f43e284e106ca0dbc00d866f02161e2439e8047137e24a402389bb15fa0ccc17840178e9a1a1c032805d0652002433085b7104204ec2af88130cee0bd400b8249125d005e32283650512042c47b8333093e019400b804914da29c448d8a470cae17ec33e879b0e7a114c22b80cb0872031c41e8dbb0065012632c89fb00921cec5e58c91011e19f2024c49f1611005e4c28333002e1e6c39e80479612260a00bc6591922295c6e58a7c802300a4033400980e61a1c032805d001219842db8821009201b42af89770cee0bd429f8645015e1334103801706f223dc46880bd0685002603d800900ca001c0ef842b008e13440da834500222dfa023c42b065219842db8821027601b42af86770c1a18d429f84cd05520de46c5801b060a07fc02382670a16038203dc00902c6012633085b7104219dc1b984cc801300a44e589b9062601ec01489b90cb2272c27c89d90ce214b429083330eae2f2c09989d513b60124004407b89521fa2021c6830f1d00360528043001a044c25f81a3010e00fc00d807583ae0d442b140738d06058a033c68313b5019603280670f1d019602e806511f22142032c065132101c62da86af108e0a2a037c02913b5019e0328681132101962f4889c802f0a3405c400f801e005c08a815c80bb00a44c5404d8fe60132027c04f042608ac555404d809a063c11740598c92028a02ac36f06ee12ca029c4a110f501360c78aba8097012c026404f96d6087c554404d8662079c55a404b844a084c1158abc801319843c585b105e21e7400480cd0b0e120c0b2811a809316c42a1804b0f7501061378126805300a4114402d822601044248a631b8e00b2020c54902dd00a63408029132500de1658842805300a42f6889c80530b040148685045100a63f2870b055608ec1608028806301d408780ee80531f9401486850a9a19ac2dc80290062000c0b184bf00e500a6001866b02c600c4032870b055600dc23e827704e2016c11a880510860ccc259818300522f7a01bc0650062000c335816302720414530836d06ea12cc2cf4031800619ac0b180b3006205842a6866b016600c402981d51baa034402c804f00ba16e4332862f009201041c18309006e07e4026405382c21a1a027c2370705012603d8291021e0124178403981be0b72018c0030cd6058c0018031007216bc027404180a6182c3048040809f) (ReplayFast.packedGroup 4 0x2274729805f10ea2604215832b082a0502002c001000608b43a6400185820004021805d000a0394003805d0cce019400280010022130408982b10016003442180db00ea12ca003c05d000e397c004805d000e169c343400980ba16a4003c05d000a001c2b280e5000e004402e80010d0236d40028009001e0a3c15a81d31156020c012864c801f019402e80070022198433b84c705ca0012004c05d000e19844bb82f2800f0174002800100260024008812300ca0174002817b0002098c33086810cea001c00a828f133a0ad44e08eab00f2074c0288c371156073c0b5874f067a26243f9800f177e147c5c0401580221984000800900ca017400286810cea001c118856300d609da003c55b065608c4003828f056a00ec1a1803903a6073c1648045010607d2003c38304ee09c402b829300620d0c1648251000e3552004c05d000a00040048013821216f2004c05d0012035a007cacb003e2c1a004c05d0d0219840088065000a00041b2832b0f3a1fe417882f30a460b2c02a842b001219d40ab80db11f6003c009804f0282147c4c4400f8cc21a0417982cb05e2043c3fc85231d7600544ce8dad055a21a4143850b009a220c007886a802b012c430400f910221e443d85f700810026087852303a605140048013001e012a009c98900a6)) (q (ReplayFast.packedGroup 2 0x1a044c8800300ee23bc0048007000224e417f87d10d06262417e88610cb60aec0c0898500162634099879b0abe14dc31f877d0cee10dc002400b91de000449c82fd06522182004c00112720c044c9400791de000449c82fd10c216dc03b4005898e260a001c99100ee000400188610136264400289890bd2) (ReplayFast.packedGroup 0 0x6000404e89928007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25960 : (runProg 6 (evenMask 217) (s25960,get4 s25960 0) p25960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h63 h64 h82 h83 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s25960 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4896,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R Z5673 u36 36) u100 100),Z926,Z926⟩,(R u71 Z2013 71),Z2852⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5133 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1139 7),Z5847,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2223,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R Z515 u3 3),(R (R Z5349 u32 32) u96 96),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u28 Z1398 28),Z6983,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2423,Z3551⟩,⟨⟨Z657,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z657,Z657⟩,⟨(R Z1762 u100 100),Z7487,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2651,Z3840⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4981 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z979 28),(R (R Z5699 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2059,(R u54 Z2890 54)⟩,⟨⟨(R u71 Z368 71),(R (R Z5237 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),Z6760,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2243,Z3375⟩,⟨⟨(R Z545 u67 67),Z5393,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1484,Z7081,Z1484,Z1484⟩,(R (R Z2477 u46 46) u64 64),Z3645⟩,⟨⟨(R u7 Z714 7),(R (R Z5604 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z7771,Z1871,Z1871⟩,(R Z2689 u36 36),Z3885⟩⟩,⟨⟨⟨Z184,Z5036,Z184,Z184⟩,⟨Z1023,Z5748,Z1023,Z1023⟩,(R u121 Z2117 121),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z430 65),Z5265,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z6814 u83 83),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2278,Z3445⟩,⟨⟨Z576,(R (R Z5436 u32 32) u96 96),Z576,Z576⟩,⟨(R (R Z1602 u96 96) u127 127),Z7193,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u121 Z2542 121),Z3713⟩,⟨⟨(R u71 Z751 71),(R (R Z5623 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1921 u69 69),Z2719,Z4777⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1075 u69 69),Z5786,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R Z2187 u110 110) u122 122),(R u121 Z3048 121)⟩,⟨⟨Z480,Z5307,Z480,Z480⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z6895,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,Z2334,Z3498⟩,⟨⟨Z626,(R (R Z5515 u32 32) u96 96),Z626,Z626⟩,⟨(R u65 Z1704 65),(R Z7293 u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2610 u82 82) u122 122),Z3794⟩,⟨⟨(R Z808 u96 96),(R (R Z5648 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,(R (R Z1975 u110 110) u118 118),(R u62 (R u54 Z2780 54) 62),(R (R Z4838 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4918,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u3 3),(R (R Z5682 u36 36) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,(R u71 Z2021 71),Z2863⟩,⟨⟨(R u7 Z340 7),Z5142,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5864,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2230,Z3317⟩,⟨⟨Z520,(R (R Z5359 u36 36) u100 100),Z520,Z520⟩,⟨(R u28 Z1408 28),Z7038,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2438,Z3593⟩,⟨⟨Z680,(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),Z680,Z680⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z7513 u82 82),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R Z2662 u83 83),Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4988 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,(R (R Z5705 u36 36) u100 100),Z983,Z983⟩,Z2076,Z2911⟩,⟨⟨Z387,(R (R Z5242 u32 32) u96 96),Z387,Z387⟩,⟨Z1220,(R Z6779 u82 82),Z1220,Z1220⟩,Z2249,Z3386⟩,⟨⟨(R u28 Z552 28),Z5401,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7143,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2487,Z3661⟩,⟨⟨(R u7 Z722 7),(R (R Z5609 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1895 u5 5),Z7781,(R Z1895 u5 5),(R Z1895 u5 5)⟩,Z2694,(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5044,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z1049 u5 5),Z5765,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u121 Z2125 121),(R u121 Z2963 121)⟩,⟨⟨Z452,Z5278,Z452,Z452⟩,⟨(R u121 Z1274 121),Z6855,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2287,Z3451⟩,⟨⟨Z585,(R (R Z5441 u32 32) u96 96),Z585,Z585⟩,⟨Z1659,(R Z7203 u82 82),Z1659,Z1659⟩,(R u121 Z2550 121),Z3733⟩,⟨⟨Z771,(R (R Z5630 u32 32) u96 96),Z771,Z771⟩,Z1925,(R Z2745 u61 61),Z4796⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5119 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5796,Z1082,Z1082⟩,Z2196,(R Z3069 u127 127)⟩,⟨⟨Z484,Z5320,Z484,Z484⟩,⟨(R u28 Z1349 28),Z6899,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2344 u110 110) u125 125),Z3505⟩,⟨⟨Z632,(R (R Z5521 u36 36) u100 100),Z632,Z632⟩,⟨(R Z1735 u36 36),Z7392,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2616,Z3803⟩,⟨⟨(R u1 Z814 1),(R (R Z5655 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1984 7),(R u62 (R u54 Z2787 54) 62),(R (R Z4843 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4949,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R Z5689 u36 36) u100 100),Z971,Z971⟩,Z2030,Z2874⟩,⟨⟨(R u7 Z344 7),Z5168,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z6715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2235,Z3328⟩,⟨⟨Z526,Z5376,Z526,Z526⟩,⟨(R (R u28 Z1415 28) u32 32),Z7059,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R Z2451 u127 127),Z3610⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1802,(R Z7584 u83 83),Z1802,Z1802⟩,Z2666,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5009,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z988 28),Z5728,(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2081 u100 100),(R u128 Z2922 128)⟩,⟨⟨Z410,(R (R Z5252 u36 36) u100 100),Z410,Z410⟩,⟨(R Z1230 u96 96),Z6790,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2258,Z3422⟩,⟨⟨(R u28 Z556 28),Z5410,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1499 u125 125),Z7164,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u128 Z2499 128),Z3689⟩,⟨⟨(R u71 Z736 71),(R (R Z5613 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,Z7790,Z1902,Z1902⟩,Z2701,Z4749⟩⟩,⟨⟨⟨Z287,Z5054,Z287,Z287⟩,⟨Z1054,Z5774,Z1054,Z1054⟩,Z2151,(R u57 Z3020 57)⟩,⟨⟨Z467,Z5289,Z467,Z467⟩,⟨(R u121 Z1280 121),Z6886,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2293 u100 100),Z3458⟩,⟨⟨(R Z595 u92 92),(R (R Z5452 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1689 65),Z7227,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2564,Z3754⟩,⟨⟨Z788,(R (R Z5635 u32 32) u96 96),Z788,Z788⟩,(R u54 Z1940 54),Z2764,(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5123 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5811,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2207,(R u128 Z3102 128)⟩,⟨⟨Z488,(R (R Z5341 u32 32) u96 96),Z488,Z488⟩,⟨(R (R Z1388 u83 83) u92 92),Z6906,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,Z2401,Z3521⟩,⟨⟨Z644,Z5545,Z644,Z644⟩,⟨Z1746,Z7456,Z1746,Z1746⟩,Z2629,Z3818⟩,⟨⟨(R u65 Z856 65),(R (R Z5660 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),Z2825,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4973,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),(R (R Z5694 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2053 u36 36),Z2878⟩,⟨⟨(R u71 Z364 71),Z5199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z6733,Z1182,Z1182⟩,Z2239,Z3353⟩,⟨⟨(R Z540 u67 67),Z5380,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1461,Z7073,Z1461,Z1461⟩,Z2459,Z3633⟩,⟨⟨Z705,(R (R Z5600 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1814 u67 67) u100 100),Z7657,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2675,Z3881⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z5018,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z5741,(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,(R u57 Z2089 57),(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),Z5260,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z6801 u82 82),Z1235,Z1235⟩,Z2271,Z3428⟩,⟨⟨Z564,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),Z564,Z564⟩,⟨Z1590,Z7171,Z1590,Z1590⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨(R u71 Z745 71),(R (R Z5619 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1909,Z7796,Z1909,Z1909⟩,(R Z2713 u100 100),Z4770⟩⟩,⟨⟨⟨Z291,Z5069,Z291,Z291⟩,⟨Z1067,Z5780,Z1067,Z1067⟩,Z2177,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z476,Z5296,Z476,Z476⟩,⟨(R u28 Z1291 28),Z6890,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2316 u46 46) u61 61),Z3473⟩,⟨⟨Z599,Z5499,Z599,Z599⟩,⟨(R u65 Z1698 65),Z7260,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2576,Z3759⟩,⟨⟨Z802,(R (R Z5640 u32 32) u96 96),Z802,Z802⟩,Z1963,(R (R Z2770 u118 118) u125 125),(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5128 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5833,Z1129,Z1129⟩,Z2219,(R u63 Z3231 63)⟩,⟨⟨Z493,(R (R Z5345 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6932 u82 82),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R u63 Z2407 63),Z3546⟩,⟨⟨(R Z651 u69 69),Z5567,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1758,Z7463,Z1758,Z1758⟩,Z2642,Z3830⟩,⟨⟨Z885,(R (R Z5668 u36 36) u100 100),Z885,Z885⟩,(R u7 Z1997 7),(R u63 Z2834 63),Z4869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R (R Z5674 u36 36) u100 100),Z935,Z935⟩,(R u71 Z2016 71),Z2854⟩,⟨⟨Z334,(R (R Z5135 u36 36) u100 100),Z334,Z334⟩,⟨(R u7 Z1141 7),Z5857,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2224,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R Z517 u3 3),(R (R Z5350 u32 32) u96 96),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u28 Z1402 28),Z7006,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2428,Z3585⟩,⟨⟨Z663,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z663,Z663⟩,⟨(R Z1764 u100 100),(R (R Z7490 u82 82) u83 83),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2656,Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4985 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5700 u36 36) u100 100),Z980,Z980⟩,Z2070,Z2897⟩,⟨⟨(R u71 Z369 71),(R (R Z5239 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1209,Z6761,Z1209,Z1209⟩,Z2245,Z3382⟩,⟨⟨Z546,Z5397,Z546,Z546⟩,⟨Z1485,(R Z7092 u82 82),Z1485,Z1485⟩,(R (R Z2480 u46 46) u64 64),Z3647⟩,⟨⟨(R u7 Z716 7),(R (R Z5605 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,Z7773,Z1879,Z1879⟩,(R Z2690 u36 36),Z4733⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5037,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1032,Z5753,Z1032,Z1032⟩,(R u121 Z2119 121),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z431 65),Z5266,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z6815 u83 83),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2280,Z3446⟩,⟨⟨Z577,(R (R Z5437 u32 32) u96 96),Z577,Z577⟩,⟨(R (R Z1603 u96 96) u127 127),Z7198,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u121 Z2544 121),Z3716⟩,⟨⟨Z754,(R (R Z5626 u32 32) u96 96),Z754,Z754⟩,(R Z1922 u69 69),(R u54 Z2720 54),Z4782⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5116 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1076,Z5790,Z1076,Z1076⟩,(R (R Z2188 u110 110) u122 122),(R u121 Z3058 121)⟩,⟨⟨Z481,Z5308,Z481,Z481⟩,⟨Z1341,Z6896,Z1341,Z1341⟩,Z2336,Z3500⟩,⟨⟨Z628,(R (R Z5517 u32 32) u96 96),Z628,Z628⟩,⟨Z1706,(R Z7294 u83 83),Z1706,Z1706⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3795⟩,⟨⟨(R Z809 u96 96),(R (R Z5650 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,(R (R Z1976 u110 110) u118 118),(R u62 (R u54 Z2781 54) 62),(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4926,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u3 3),(R (R Z5683 u36 36) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,(R u71 Z2022 71),Z2864⟩,⟨⟨(R u7 Z341 7),Z5143,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5866,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2232,Z3318⟩,⟨⟨Z522,(R (R Z5361 u36 36) u100 100),Z522,Z522⟩,⟨(R u28 Z1409 28),Z7052,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2448 u127 127),Z3594⟩,⟨⟨Z683,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z683,Z683⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z7536 u82 82),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R Z2663 u83 83),Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4989 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z984 28),Z5713,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2077 u100 100),(R u128 Z2913 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z5243 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,(R Z6780 u83 83),Z1221,Z1221⟩,Z2252,Z3388⟩,⟨⟨Z553,Z5404,Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),Z7157,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2489,Z3663⟩,⟨⟨(R u7 Z723 7),(R (R Z5610 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1897 u5 5),Z7786,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2696,Z4743⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5045,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1050,Z5768,Z1050,Z1050⟩,(R u121 Z2126 121),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z453,Z5282,Z453,Z453⟩,⟨(R u121 Z1276 121),Z6880,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2289 u100 100),Z3454⟩,⟨⟨Z587,(R (R Z5443 u36 36) u100 100),Z587,Z587⟩,⟨(R u1 Z1663 1),(R Z7204 u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2551 121),Z3735⟩,⟨⟨(R Z779 u32 32),(R (R Z5632 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1928,Z2757,(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5120 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5800,Z1088,Z1088⟩,Z2198,Z3071⟩,⟨⟨Z485,Z5330,Z485,Z485⟩,⟨Z1358,Z6900,Z1358,Z1358⟩,(R (R Z2345 u110 110) u125 125),Z3506⟩,⟨⟨Z635,(R (R Z5522 u36 36) u100 100),Z635,Z635⟩,⟨(R Z1736 u36 36),(R (R Z7398 u82 82) u83 83),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2619,Z3805⟩,⟨⟨(R u1 Z817 1),(R (R Z5657 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1986 7),(R u62 (R u54 Z2789 54) 62),(R (R Z4846 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4959,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z972 28),(R (R Z5690 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2038,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z361 71),Z5173,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z6716,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2236,Z3337⟩,⟨⟨Z529,Z5377,Z529,Z529⟩,⟨(R u28 Z1418 28),Z7067,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R Z2452 u127 127),Z3611⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1805,(R Z7599 u83 83),Z1805,Z1805⟩,Z2667,Z3868⟩⟩,⟨⟨⟨Z141,Z5013,Z141,Z141⟩,⟨Z989,Z5734,Z989,Z989⟩,(R Z2082 u100 100),Z2923⟩,⟨⟨(R u65 Z415 65),(R (R Z5255 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),Z6791,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2261,Z3424⟩,⟨⟨(R u28 Z560 28),Z5412,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1553,Z7166,Z1553,Z1553⟩,(R u128 Z2500 128),Z3690⟩,⟨⟨(R u71 Z739 71),(R (R Z5614 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1903,Z7791,Z1903,Z1903⟩,Z2703,(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5060 u32 32) u96 96),Z288,Z288⟩,⟨Z1056,Z5775,Z1056,Z1056⟩,(R (R Z2157 u46 46) u58 58),(R u57 Z3021 57)⟩,⟨⟨Z469,Z5292,Z469,Z469⟩,⟨Z1282,(R Z6887 u82 82),Z1282,Z1282⟩,(R Z2294 u100 100),Z3469⟩,⟨⟨(R Z596 u92 92),Z5458,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1692 65),Z7239,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u54 Z2566 54),Z3756⟩,⟨⟨Z795,(R (R Z5636 u32 32) u96 96),Z795,Z795⟩,Z1951,(R (R Z2766 u118 118) u125 125),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5124 u32 32) u96 96),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5817,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2209,(R u128 Z3103 128)⟩,⟨⟨Z490,(R (R Z5342 u32 32) u96 96),Z490,Z490⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6918 u82 82),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,Z2402,Z3522⟩,⟨⟨(R Z646 u69 69),Z5547,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1755,Z7457,Z1755,Z1755⟩,Z2632,Z3823⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5661 u36 36) u100 100),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,(R u7 Z1993 7),Z2826,Z4864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4976,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z976,(R (R Z5695 u36 36) u100 100),Z976,Z976⟩,Z2054,Z2884⟩,⟨⟨(R u71 Z365 71),Z5205,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u32 32),Z6744,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2240,Z3355⟩,⟨⟨(R Z541 u67 67),Z5387,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7077,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2461,Z3635⟩,⟨⟨(R u7 Z707 7),(R (R Z5601 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7659,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2677,Z3882⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z5025,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z5743,(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R (R Z1018 u82 82) u83 83) u92 92)⟩,(R u57 Z2095 57),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z424 65),Z5261,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z6803 u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2272,Z3430⟩,⟨⟨(R u28 Z565 28),(R (R Z5432 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1591,Z7172,Z1591,Z1591⟩,(R u121 Z2535 121),Z3707⟩,⟨⟨(R u71 Z746 71),(R (R Z5620 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1914,Z7809,Z1914,Z1914⟩,(R Z2715 u100 100),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,(R (R Z5075 u32 32) u96 96),Z292,Z292⟩,⟨(R Z1070 u69 69),Z5781,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2183 u110 110) u122 122),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z477,Z5299,Z477,Z477⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z6892,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,(R (R Z2318 u46 46) u61 61),Z3488⟩,⟨⟨Z609,Z5503,Z609,Z609⟩,⟨(R u65 Z1700 65),Z7261,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2589,Z3762⟩,⟨⟨(R Z805 u96 96),(R (R Z5641 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,(R (R Z1971 u110 110) u118 118),(R Z2771 u125 125),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5129 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5841,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2220,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z499,(R (R Z5346 u32 32) u96 96),Z499,Z499⟩,⟨(R Z1393 u83 83),(R Z6933 u83 83),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u63 Z2411 63),Z3547⟩,⟨⟨Z652,Z5568,Z652,Z652⟩,⟨(R Z1759 u100 100),Z7464,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2644,Z3833⟩,⟨⟨Z887,(R (R Z5669 u36 36) u100 100),Z887,Z887⟩,(R u71 Z2007 71),(R u63 Z2836 63),Z4876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4908 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u3 3),(R (R Z5676 u36 36) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,(R u71 Z2018 71),Z2855⟩,⟨⟨(R u7 Z335 7),Z5138,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5858,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2226,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R Z518 u3 3),(R (R Z5353 u36 36) u100 100),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u28 Z1403 28),Z7008,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2432,Z3589⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,(R (R Z7496 u82 82) u83 83),Z1765,Z1765⟩,Z2660,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4986 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z981 28),(R (R Z5702 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,Z2071,(R u128 Z2909 128)⟩,⟨⟨(R u71 Z370 71),(R (R Z5240 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z6762,Z1212,Z1212⟩,Z2246,Z3384⟩,⟨⟨(R u28 Z549 28),Z5398,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,(R Z7094 u82 82),Z1487,Z1487⟩,Z2485,Z3649⟩,⟨⟨(R u7 Z719 7),(R (R Z5606 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1893 u5 5),Z7775,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R Z2691 u36 36),Z4734⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5038,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z1044 u5 5),Z5757,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u121 Z2121 121),(R u121 Z2961 121)⟩,⟨⟨Z436,Z5273,Z436,Z436⟩,⟨(R u121 Z1270 121),Z6835,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2281,Z3447⟩,⟨⟨Z579,(R (R Z5439 u32 32) u96 96),Z579,Z579⟩,⟨(R (R Z1604 u96 96) u127 127),Z7199,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u121 Z2547 121),Z3722⟩,⟨⟨Z758,(R (R Z5628 u32 32) u96 96),Z758,Z758⟩,(R Z1923 u69 69),(R u54 Z2729 54),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5117 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,Z5793,Z1077,Z1077⟩,Z2189,(R u121 Z3059 121)⟩,⟨⟨Z482,Z5310,Z482,Z482⟩,⟨(R u28 Z1346 28),Z6897,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2339,Z3501⟩,⟨⟨Z629,(R (R Z5518 u32 32) u96 96),Z629,Z629⟩,⟨Z1712,Z7298,Z1712,Z1712⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3799⟩,⟨⟨(R Z810 u96 96),(R (R Z5653 u36 36) u100 100),(R Z810 u96 96),(R Z810 u96 96)⟩,Z1977,(R u62 (R u54 Z2783 54) 62),(R (R Z4840 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4928,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z943 u3 3),(R (R Z5684 u36 36) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2023 71),(R Z2872 u127 127)⟩,⟨⟨(R u7 Z342 7),Z5144,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5869,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2233,Z3321⟩,⟨⟨Z523,Z5370,Z523,Z523⟩,⟨(R u28 Z1410 28),(R Z7054 u82 82),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2449,Z3595⟩,⟨⟨Z689,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z689,Z689⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z7538 u82 82),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R Z2664 u83 83),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4999 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z985 28),Z5714,(R u28 Z985 28),(R u28 Z985 28)⟩,(R Z2078 u100 100),Z2914⟩,⟨⟨(R u1 Z398 1),(R (R Z5245 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z6784,Z1224,Z1224⟩,Z2254,Z3390⟩,⟨⟨(R u28 Z554 28),Z5405,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7158,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u128 Z2497 128),Z3665⟩,⟨⟨(R u7 Z725 7),(R (R Z5611 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1898,Z7787,Z1898,Z1898⟩,Z2697,Z4747⟩⟩,⟨⟨⟨Z247,Z5048,Z247,Z247⟩,⟨Z1051,Z5770,Z1051,Z1051⟩,(R u121 Z2128 121),Z3018⟩,⟨⟨Z456,Z5286,Z456,Z456⟩,⟨(R u121 Z1277 121),Z6884,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2290 u100 100),Z3455⟩,⟨⟨Z590,(R (R Z5445 u36 36) u100 100),Z590,Z590⟩,⟨(R u1 Z1666 1),(R Z7221 u83 83),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2560,Z3737⟩,⟨⟨(R Z783 u32 32),(R (R Z5633 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1931,Z2758,Z4806⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5121 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,Z5808,Z1105,Z1105⟩,Z2200,(R u28 Z3091 28)⟩,⟨⟨Z486,Z5333,Z486,Z486⟩,⟨Z1379,(R Z6903 u82 82),Z1379,Z1379⟩,(R (R Z2346 u110 110) u125 125),Z3517⟩,⟨⟨Z638,(R (R Z5528 u36 36) u100 100),Z638,Z638⟩,⟨Z1743,Z7435,Z1743,Z1743⟩,Z2620,Z3806⟩,⟨⟨(R u1 Z823 1),(R (R Z5658 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),(R u62 (R u54 Z2790 54) 62),(R (R Z4847 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4963,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5691 u36 36) u100 100),Z973,Z973⟩,Z2044,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z362 71),Z5184,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z6731,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2237,Z3351⟩,⟨⟨Z535,Z5378,Z535,Z535⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z7068 u82 82),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R Z2453 u127 127),Z3613⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5598 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1808,(R Z7602 u83 83),Z1808,Z1808⟩,Z2668,Z3875⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5015,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u28 Z990 28),Z5739,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2083,(R u128 Z2924 128)⟩,⟨⟨(R u65 Z418 65),Z5258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R (R Z6793 u82 82) u83 83),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2267 u36 36),Z3425⟩,⟨⟨(R u28 Z562 28),Z5413,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u63 Z1566 63),Z7167,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2502 u110 110),Z3691⟩,⟨⟨(R u71 Z740 71),(R (R Z5615 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1905,Z7793,Z1905,Z1905⟩,Z2705,(R (R Z4756 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z5061 u36 36) u100 100),Z289,Z289⟩,⟨Z1058,Z5776,Z1058,Z1058⟩,(R (R Z2159 u46 46) u58 58),(R u57 Z3022 57)⟩,⟨⟨Z470,Z5294,Z470,Z470⟩,⟨Z1288,(R Z6888 u83 83),Z1288,Z1288⟩,Z2295,Z3471⟩,⟨⟨(R Z597 u92 92),Z5469,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1694 65),Z7258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u54 Z2572 54),Z3757⟩,⟨⟨Z797,(R (R Z5638 u32 32) u96 96),Z797,Z797⟩,Z1954,(R (R Z2767 u118 118) u125 125),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5125 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5821,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2212,(R u128 Z3114 128)⟩,⟨⟨Z491,(R (R Z5343 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1390 u92 92),(R Z6919 u83 83),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u63 Z2404 63),Z3524⟩,⟨⟨(R Z647 u69 69),Z5548,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1756,Z7458,Z1756,Z1756⟩,Z2633,Z3824⟩,⟨⟨Z879,(R (R Z5663 u36 36) u100 100),Z879,Z879⟩,(R u7 Z1995 7),(R u63 Z2827 63),Z4865⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),Z35,Z35⟩,⟨Z977,(R (R Z5696 u36 36) u100 100),Z977,Z977⟩,(R Z2055 u36 36),Z2885⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1204 u32 32),Z6749,(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2241,Z3357⟩,⟨⟨(R Z543 u67 67),Z5388,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7078,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2463,Z3642⟩,⟨⟨(R u7 Z710 7),(R (R Z5602 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7682,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2681,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z5026,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),Z5744,(R (R (R Z1020 u82 82) u83 83) u92 92),(R (R (R Z1020 u82 82) u83 83) u92 92)⟩,(R u121 Z2112 121),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z427 65),Z5262,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z6807 u83 83),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2274,Z3441⟩,⟨⟨(R u28 Z566 28),(R (R Z5433 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1600 u96 96),Z7173,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2538 121),Z3708⟩,⟨⟨(R u71 Z748 71),(R (R Z5621 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u69 69),Z7812,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2717 u100 100),(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R Z5089 u32 32) u96 96),Z293,Z293⟩,⟨(R Z1072 u69 69),Z5783,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z2185 u110 110) u122 122),(R u121 Z3046 121)⟩,⟨⟨Z478,Z5300,Z478,Z478⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6893,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2319 u46 46) u61 61),Z3489⟩,⟨⟨Z615,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z615,Z615⟩,⟨(R u65 Z1701 65),Z7262,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2607 u118 118) u122 122),Z3763⟩,⟨⟨Z806,(R (R Z5645 u32 32) u96 96),Z806,Z806⟩,(R Z1973 u118 118),(R u62 (R u54 Z2774 54) 62),(R (R Z4835 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5131 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5843,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2221,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z503,(R (R Z5347 u32 32) u96 96),Z503,Z503⟩,⟨(R u28 Z1396 28),Z6937,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u63 Z2413 63),Z3548⟩,⟨⟨Z653,Z5574,Z653,Z653⟩,⟨(R Z1760 u100 100),Z7465,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2645,Z3835⟩,⟨⟨Z888,(R (R Z5670 u36 36) u100 100),Z888,Z888⟩,(R u71 Z2010 71),(R u63 Z2839 63),Z4878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4915,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u3 3),(R (R Z5678 u36 36) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,(R u71 Z2019 71),Z2858⟩,⟨⟨(R u7 Z339 7),Z5139,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5863,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2228,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨(R Z519 u3 3),(R (R Z5356 u36 36) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1404 28),Z7033,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2434,Z3591⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z7498 u82 82) u83 83),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R Z2661 u83 83),Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4987 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R Z5703 u36 36) u100 100),Z982,Z982⟩,Z2072,Z2910⟩,⟨⟨Z386,(R (R Z5241 u32 32) u96 96),Z386,Z386⟩,⟨Z1215,Z6764,Z1215,Z1215⟩,Z2248,Z3385⟩,⟨⟨Z551,Z5399,Z551,Z551⟩,⟨Z1490,(R Z7106 u83 83),Z1490,Z1490⟩,(R u128 Z2486 128),Z3651⟩,⟨⟨(R u7 Z720 7),(R (R Z5608 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u5 5),Z7779,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2693,Z4736⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5042,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z1046 u5 5),Z5758,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u121 Z2123 121),(R u121 Z2962 121)⟩,⟨⟨Z440,Z5274,Z440,Z440⟩,⟨(R u121 Z1271 121),Z6852,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2284,Z3449⟩,⟨⟨Z581,(R (R Z5440 u32 32) u96 96),Z581,Z581⟩,⟨(R Z1605 u127 127),Z7200,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2548 121),Z3729⟩,⟨⟨Z769,(R (R Z5629 u32 32) u96 96),Z769,Z769⟩,Z1924,Z2735,Z4791⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5118 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5794,Z1079,Z1079⟩,Z2194,(R u121 Z3060 121)⟩,⟨⟨Z483,Z5317,Z483,Z483⟩,⟨(R u28 Z1347 28),Z6898,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2342 u110 110) u125 125),Z3503⟩,⟨⟨Z631,(R (R Z5519 u32 32) u96 96),Z631,Z631⟩,⟨Z1729,(R Z7323 u83 83),Z1729,Z1729⟩,Z2613,Z3800⟩,⟨⟨Z811,(R (R Z5654 u36 36) u100 100),Z811,Z811⟩,(R u7 Z1981 7),(R u62 (R u54 Z2786 54) 62),(R (R Z4842 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4944,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z5685 u36 36) u100 100),Z970,Z970⟩,Z2024,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z343 7),Z5151,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z6713,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2234,Z3326⟩,⟨⟨Z525,Z5374,Z525,Z525⟩,⟨(R u28 Z1414 28),(R Z7055 u83 83),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2450 u127 127),Z3609⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1791 u3 3),(R Z7543 u82 82),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R Z2665 u83 83),Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5008,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z987 28),Z5722,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2079 u100 100),(R u128 Z2921 128)⟩,⟨⟨(R u1 Z401 1),(R (R Z5247 u36 36) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1229 u96 96),Z6789,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2255,Z3410⟩,⟨⟨Z555,Z5406,Z555,Z555⟩,⟨(R (R Z1498 u94 94) u125 125),Z7163,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2498,Z3670⟩,⟨⟨(R u71 Z733 71),(R (R Z5612 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1899,Z7788,Z1899,Z1899⟩,Z2699,Z4748⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5051,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1053,Z5771,Z1053,Z1053⟩,Z2131,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z459,Z5288,Z459,Z459⟩,⟨(R u121 Z1279 121),Z6885,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2291,Z3456⟩,⟨⟨(R Z593 u92 92),(R (R Z5451 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1672 1),(R Z7224 u83 83),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u54 Z2561 54),Z3739⟩,⟨⟨Z785,(R (R Z5634 u32 32) u96 96),Z785,Z785⟩,Z1937,Z2761,(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5122 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5809,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2204,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z487,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z487,Z487⟩,⟨Z1386,Z6905,Z1386,Z1386⟩,(R Z2347 u125 125),Z3519⟩,⟨⟨Z641,(R (R Z5529 u36 36) u100 100),Z641,Z641⟩,⟨Z1744,Z7439,Z1744,Z1744⟩,Z2623,Z3809⟩,⟨⟨(R u65 Z854 65),(R (R Z5659 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1990 7),(R u62 (R u54 Z2792 54) 62),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4972,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R (R Z5693 u36 36) u100 100),Z974,Z974⟩,(R Z2052 u36 36),(R Z2877 u127 127)⟩,⟨⟨(R u71 Z363 71),Z5197,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z6732,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2238,Z3352⟩,⟨⟨Z538,Z5379,Z538,Z538⟩,⟨Z1447,(R Z7069 u83 83),Z1447,Z1447⟩,Z2454,Z3620⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5599 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z7604 u83 83),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2671,Z3880⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z5017,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1015,Z5740,Z1015,Z1015⟩,(R u57 Z2086 57),(R Z2927 u118 118)⟩,⟨⟨(R u65 Z421 65),Z5259,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z6795 u82 82),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2269,Z3427⟩,⟨⟨(R u28 Z563 28),Z5427,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1574 u32 32),Z7170,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2507,Z3694⟩,⟨⟨(R u71 Z742 71),(R (R Z5617 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1908,Z7795,Z1908,Z1908⟩,Z2707,Z4769⟩⟩,⟨⟨⟨Z290,Z5062,Z290,Z290⟩,⟨Z1060,Z5777,Z1060,Z1060⟩,(R (R Z2162 u46 46) u58 58),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z473,Z5295,Z473,Z473⟩,⟨(R u28 Z1290 28),Z6889,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2310,Z3472⟩,⟨⟨(R Z598 u92 92),Z5470,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1695 65),Z7259,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u54 Z2573 54),Z3758⟩,⟨⟨Z799,(R (R Z5639 u32 32) u96 96),Z799,Z799⟩,Z1957,(R (R Z2769 u118 118) u125 125),(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5127 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5832,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2216,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z492,(R (R Z5344 u32 32) u96 96),Z492,Z492⟩,⟨(R (R Z1391 u83 83) u92 92),Z6923,(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,Z2405,Z3545⟩,⟨⟨(R Z650 u69 69),Z5566,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1757,Z7460,Z1757,Z1757⟩,Z2640,Z3825⟩,⟨⟨Z884,(R (R Z5665 u36 36) u100 100),Z884,Z884⟩,(R u7 Z1996 7),(R u63 Z2830 63),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4980 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),(R (R Z5698 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2058,Z2888⟩,⟨⟨(R u71 Z367 71),(R (R Z5236 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,Z6755,Z1205,Z1205⟩,Z2242,Z3359⟩,⟨⟨(R Z544 u67 67),Z5391,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7079,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2472,Z3644⟩,⟨⟨(R u7 Z713 7),(R (R Z5603 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u67 67),Z7704,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2684,Z3884⟩⟩,⟨⟨⟨Z181,Z5031,Z181,Z181⟩,⟨(R (R Z1022 u82 82) u92 92),Z5747,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R u121 Z2115 121),(R u121 Z2955 121)⟩,⟨⟨(R u65 Z428 65),Z5264,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z6813 u83 83),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2275,Z3443⟩,⟨⟨Z573,(R (R Z5435 u32 32) u96 96),Z573,Z573⟩,⟨(R (R Z1601 u96 96) u127 127),Z7179,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R u71 Z749 71),(R (R Z5622 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u69 69),Z7847,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2718 u100 100),Z4776⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5090 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1074 u69 69),Z5784,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2186 u122 122),(R u121 Z3047 121)⟩,⟨⟨Z479,Z5304,Z479,Z479⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z6894,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R (R Z2320 u46 46) u61 61),Z3495⟩,⟨⟨(R Z625 u5 5),(R (R Z5514 u32 32) u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u65 Z1703 65),Z7264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3793⟩,⟨⟨(R Z807 u96 96),(R (R Z5647 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,(R (R Z1974 u110 110) u118 118),(R u62 (R u54 Z2777 54) 62),(R (R Z4836 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5132 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5844,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2222,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z514 u3 3),(R (R Z5348 u32 32) u96 96),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u28 Z1397 28),(R Z6950 u82 82),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u63 Z2417 63),Z3550⟩,⟨⟨Z654,Z5584,Z654,Z654⟩,⟨(R Z1761 u100 100),Z7479,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2647,Z3837⟩,⟨⟨Z924,(R (R Z5672 u36 36) u100 100),Z924,Z924⟩,(R u71 Z2012 71),Z2848,Z4891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25960 ok25960)
