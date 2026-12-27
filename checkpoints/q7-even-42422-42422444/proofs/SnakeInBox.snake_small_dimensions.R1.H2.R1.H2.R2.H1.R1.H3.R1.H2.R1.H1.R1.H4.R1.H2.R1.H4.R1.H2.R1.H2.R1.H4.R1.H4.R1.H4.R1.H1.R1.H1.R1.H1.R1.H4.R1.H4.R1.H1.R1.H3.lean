import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s11991 : Store4 := (node (node (node (node (node (lf 286739) (lf 999917878962176198) (lf 116558433779736) (lf 101166881308680)) (node (lf 4228128799) (lf 135805324288167) (lf 125351036878888) (lf 972881985465417790)) (node (lf 62125695672361) (lf 2023635) (lf 954873077803057204) (lf 62125695672361)) (node (lf 1876173) (lf 3490139) (lf 1026930674257133640) (lf 1876173))) (node (node (lf 1695903) (lf 119311441764505) (lf 837755296490520604) (lf 1044953867785797644)) (node (lf 2886000675) (lf 62129454243913) (lf 15435874344) (lf 2886000675)) (node (lf 101717107957927) (lf 16577650871) (lf 119855223881780) (lf 101717107957927)) (node (lf 1663051) (lf 3457393) (lf 117661971955796) (lf 1663051))) (node (node (lf 46732801187861) (lf 122060489244826) (lf 85769423585308) (lf 118759604551702)) (node (lf 26940786647049) (lf 128108541542600) (lf 94565516607532) (lf 26940786647049)) (node (lf 104466155454618) (lf 3162383) (lf 125356540198966) (lf 104466155454618)) (node (lf 6375989323) (lf 3416479) (lf 14362214486) (lf 6375989323))) (node (node (lf 85231410240267290920763402) (lf 15772475619) (lf 128653330300956) (lf 1071975465952673828)) (node (lf 1417386) (lf 69826572574827) (lf 125355869110316) (lf 1417386)) (node (lf 105015911309487) (lf 3424567) (lf 12483231802) (lf 105015911309487)) (node (lf 6107619411) (lf 702645112269930520) (lf 15704391786) (lf 6107619411)))) (node (node (node (lf 581639) (lf 1108007568553951430) (lf 954846692342661144) (lf 972886377069330440)) (node (lf 10805829787) (lf 9076870068535266394310) (lf 12214255656) (lf 1044953873154637912)) (node (lf 97318457409680) (lf 1728691) (lf 954875276826345524) (lf 97318457409680)) (node (lf 126458200129735) (lf 3391845) (lf 109959216758856) (lf 126458200129735))) (node (node (lf 3288473613) (lf 119311374647448) (lf 7379472334386467536924) (lf 972865486348091412)) (node (lf 55528894308389) (lf 66528037642341) (lf 1035953265466703912) (lf 55528894308389)) (node (lf 1107989974287311026) (lf 206716307046488) (lf 917556) (lf 1107989974287311026)) (node (lf 129207314800843) (lf 3391859) (lf 125358553464916) (lf 129207314800843))) (node (node (lf 18143619768341) (lf 69825364451415) (lf 7379535384781250838556) (lf 1071975465952673814)) (node (lf 129204361732267) (lf 61030076801099) (lf 100067101294636) (lf 129204361732267)) (node (lf 483373) (lf 3227927) (lf 12214796342) (lf 483373)) (node (lf 14966972619) (lf 3441023) (lf 126458467762266) (lf 14966972619))) (node (node (lf 120409073901723) (lf 1603338648727339044) (lf 94561490010152) (lf 7969786164642314584102)) (node (lf 4228259887) (lf 131407411994799) (lf 11543707692) (lf 4228259887)) (node (lf 12416589985) (lf 3309887) (lf 102263038017594) (lf 12416589985)) (node (lf 1744981) (lf 774702702281457688) (lf 1032312) (lf 1744981)))) (node (node (node (lf 614411) (lf 48934106603545) (lf 10201464856) (lf 1044953867785797640)) (node (lf 10805829789) (lf 9076870068535266164902) (lf 1026930672914726952) (lf 8560226107782356140102)) (node (lf 12550856883) (lf 8121147495) (lf 1035944469373550644) (lf 12550856883)) (node (lf 57730333745223) (lf 3457383) (lf 954875279644983372) (lf 57730333745223))) (node (node (lf 11879587985) (lf 1794139) (lf 774704905331245084) (lf 118759604551700)) (node (lf 88859811084653856798556166) (lf 66527500738601) (lf 126451891093544) (lf 88859811084653856798556166)) (node (lf 12416639129) (lf 3482023) (lf 125352379449396) (lf 12416639129)) (node (lf 1679437) (lf 3408249) (lf 14228062292) (lf 1679437))) (node (node (lf 48929945346057) (lf 122610177982622) (lf 8633977032190565351452) (lf 101166210138148)) (node (lf 128655344124075) (lf 1630363545428901930) (lf 837764096207568940) (lf 128655344124075)) (node (lf 368669) (lf 3162411) (lf 116560715481146) (lf 368669)) (node (lf 1712209) (lf 918834384642424839) (lf 14630764634) (lf 1712209))) (node (node (lf 1286173) (lf 1892455) (lf 1053936877918584872) (lf 8560262118987189125158)) (node (lf 16040468655) (lf 1657386792662138960) (lf 837769590141796404) (lf 16040468655)) (node (lf 104465954111648) (lf 3375445) (lf 119860189937736) (lf 104465954111648)) (node (lf 186922882998292) (lf 1053925882802372632) (lf 126451891175526) (lf 186922882998292)))) (node (node (node (lf 1302673) (lf 48933972287513) (lf 83570937692184) (lf 972874282441244684)) (node (lf 10805780625) (lf 66527500755045) (lf 14227767336) (lf 8781695128555888640080)) (node (lf 34638307680279) (lf 8523800631) (lf 116556688949300) (lf 34638307680279)) (node (lf 48933703852041) (lf 3457387) (lf 125358016593996) (lf 48933703852041))) (node (node (lf 1812127763) (lf 1558295504352788506) (lf 954848888547082268) (lf 972891874627551252)) (node (lf 126456052433063) (lf 62129453998121) (lf 900814488306352172) (lf 126456052433063)) (node (lf 34638576115755) (lf 3178765) (lf 112162400469046) (lf 34638576115755)) (node (lf 182524299550732) (lf 3506553) (lf 119861129461846) (lf 182524299550732))) (node (node (lf 14496825497) (lf 7181475939) (lf 954848890963263516) (lf 101166881308708)) (node (lf 24741897609229) (lf 130857656139946) (lf 112161729380396) (lf 24741897609229)) (node (lf 69823216705567) (lf 3211569) (lf 125356808634426) (lf 69823216705567)) (node (lf 114912656949392) (lf 14227767303) (lf 15301738596) (lf 114912656949392))) (node (node (lf 10738704538) (lf 135805726957799) (lf 102258474123304) (lf 7969786166841337839658)) (node (lf 12819226791) (lf 811091) (lf 12482723892) (lf 12819226791)) (node (lf 1745097) (lf 3359067) (lf 13422755912) (lf 1745097)) (node (lf 52232641372183) (lf 100065759117336) (lf 12348325896) (lf 52232641372183))))) (node (node (node (node (lf 73735) (lf 1108007568621101266) (lf 8634031073187070640152) (lf 972874282441244680)) (node (lf 2080595991) (lf 131407143526567) (lf 7516618792) (lf 972886383511928902)) (node (lf 11215841098488869093392) (lf 2023603) (lf 981894675969933364) (lf 11215841098488869093392)) (node (lf 1876181) (lf 3318163) (lf 1035937872975020104) (lf 1876181))) (node (node (lf 1695919) (lf 119311441666201) (lf 10469310492) (lf 12348211220)) (node (lf 3422904355) (lf 62129454243881) (lf 15704342568) (lf 3422904355)) (node (lf 105015777091751) (lf 1693419988264484952) (lf 15301640244) (lf 105015777091751)) (node (lf 58829979623499) (lf 3482023) (lf 119860995244116) (lf 58829979623499))) (node (node (lf 47832447000599) (lf 122060489179290) (lf 85769960456220) (lf 972891874627551254)) (node (lf 1400875) (lf 15638249672) (lf 94566053478444) (lf 1400875)) (node (lf 104466155389082) (lf 3260687) (lf 126456051843126) (lf 104466155389082)) (node (lf 6375989319) (lf 3359103) (lf 14362280022) (lf 6375989319))) (node (node (lf 102815008792731) (lf 128658297356515) (lf 10469900316) (lf 1044957166320730148)) (node (lf 1441965) (lf 69826572574823) (lf 126455380754476) (lf 1441965)) (node (lf 105015911309471) (lf 3522871) (lf 12483280954) (lf 105015911309471)) (node (lf 14430150867) (lf 702645112806801432) (lf 15704506474) (lf 14430150867)))) (node (node (node (lf 106507) (lf 1777753) (lf 117657945423896) (lf 1044943972181000200)) (node (lf 12819095707) (lf 9076870068535266394278) (lf 981886979388424232) (lf 7969885257028256448574)) (node (lf 1466419) (lf 135255098540210) (lf 981896874993221684) (lf 1466419)) (node (lf 48933703852103) (lf 3424613) (lf 116561923440716) (lf 48933703852103))) (node (node (lf 5435957257) (lf 977398781112287384) (lf 7822194192156302082076) (lf 118753161674772)) (node (lf 55528894341157) (lf 62129454227529) (lf 125351842578472) (lf 55528894341157)) (node (lf 1107986675685277862) (lf 1720444884563640414) (lf 983092) (lf 1107986675685277862)) (node (lf 119860593524939) (lf 3424627) (lf 126458065109076) (lf 119860593524939))) (node (node (lf 13745439023113) (lf 122610245099727) (lf 102265050841116) (lf 7969930276531855818784)) (node (lf 129205167038635) (lf 61030076801067) (lf 819749697698054188) (lf 129205167038635)) (node (lf 483357) (lf 3244315) (lf 12214845494) (lf 483357)) (node (lf 16040714443) (lf 3506559) (lf 128657491050586) (lf 16040714443))) (node (node (lf 102265185861787) (lf 195719848542244) (lf 837764092583575592) (lf 972878685722574886)) (node (lf 4228243499) (lf 131407344877774) (lf 11543756844) (lf 4228243499)) (node (lf 1515697) (lf 3391821) (lf 112163608428616) (lf 1515697)) (node (lf 186922882998354) (lf 7822194189957278826520) (lf 1035953266137808996) (lf 186922882998354)))) (node (node (node (lf 9887652997286160605194) (lf 66526426882121) (lf 10201530392) (lf 1071975465952673800)) (node (lf 10805829785) (lf 9076870067985174806694) (lf 109958679560232) (lf 8560262136579375169606)) (node (lf 3557072917) (lf 8121147479) (lf 1053958868151468084) (lf 3557072917)) (node (lf 48933166964745) (lf 3359083) (lf 117661435084876) (lf 48933166964745))) (node (node (lf 14027202705) (lf 52232909905995) (lf 774704905868115996) (lf 972881979022753812)) (node (lf 12215238823) (lf 57731139051561) (lf 8053981224) (lf 12215238823)) (node (lf 12416630936) (lf 3514795) (lf 8053981236) (lf 12416630936)) (node (lf 44535388921869) (lf 3424633) (lf 14228111444) (lf 44535388921869))) (node (node (lf 18143619751945) (lf 122610177917086) (lf 112160655638556) (lf 972868784883023908)) (node (lf 1417261) (lf 1630361895557480490) (lf 837764097147093036) (lf 1417261)) (node (lf 1564735) (lf 3260715) (lf 117660227125306) (lf 1564735)) (node (lf 62127843418185) (lf 981884780365135879) (lf 1053962167089184858) (lf 62127843418185))) (node (node (lf 18143888187405) (lf 108203214782563847118798918) (lf 94565516541992) (lf 8781623047872106397734)) (node (lf 11745452199) (lf 1657386792662138928) (lf 12214255668) (lf 11745452199)) (node (lf 15369609417) (lf 3391829) (lf 125357748158536) (lf 15369609417)) (node (lf 14497259730) (lf 83570400329752) (lf 12348194824) (lf 14497259730)))) (node (node (node (lf 1433745) (lf 66526426865689) (lf 83571340410904) (lf 118759604551692)) (node (lf 725166411895472272) (lf 57731273498697) (lf 14362001448) (lf 8781695132953935151192)) (node (lf 34638307581975) (lf 7986798647) (lf 14362001460) (lf 34638307581975)) (node (lf 57729796874249) (lf 3285391) (lf 13691125836) (lf 57729796874249))) (node (node (lf 29139004497941) (lf 122610245066907) (lf 981870486713958428) (lf 1044949469739221012)) (node (lf 26940786663461) (lf 66527500509225) (lf 954857684640104492) (lf 26940786663461)) (node (lf 34638576050203) (lf 3195149) (lf 116560447045686) (lf 34638576050203)) (node (lf 13960323274) (lf 3539321) (lf 125358687682646) (lf 13960323274))) (node (node (lf 118759605141657) (lf 7181492323) (lf 954848891365916700) (lf 972874282441244708)) (node (lf 26941055082509) (lf 129207784521898) (lf 116559775957036) (lf 26941055082509)) (node (lf 11732412989545260630046) (lf 3244337) (lf 126456320278586) (lf 11732412989545260630046)) (node (lf 1728595) (lf 14227767307) (lf 15301853284) (lf 1728595))) (node (node (lf 1286298) (lf 131407277777095) (lf 116553870114856) (lf 972878686393663536)) (node (lf 16040452263) (lf 811059) (lf 102262098051124) (lf 16040452263)) (node (lf 1876169) (lf 3391835) (lf 13422805064) (lf 1876169)) (node (lf 103367511432038939215151126) (lf 102264782405656) (lf 118753161674760) (lf 103367511432038939215151126))))) (node (node (node (node (lf 188423) (lf 1108004270019068102) (lf 954846691403137048) (lf 118759604551688)) (node (lf 4228112411) (lf 135805726941351) (lf 8053489704) (lf 972891881070067792)) (node (lf 11879702701) (lf 1859795) (lf 13422362676) (lf 11879702701)) (node (lf 127008023060679) (lf 3514795) (lf 1035937873511891016) (lf 127008023060679))) (node (node (lf 113261375897744) (lf 119311307448473) (lf 774704901304713244) (lf 108856348950548)) (node (lf 29140078370853) (lf 66527500755017) (lf 917544) (lf 29140078370853)) (node (lf 855785096552530086) (lf 206716307161192) (lf 15435874356) (lf 855785096552530086)) (node (lf 129206509478091) (lf 3506545) (lf 8486484175180238897236) (lf 129206509478091))) (node (node (lf 84022336846697872777953286) (lf 120410617757850) (lf 85770363109404) (lf 1044949469739221014)) (node (lf 90067113590792198824411146) (lf 15638233288) (lf 94566456131628) (lf 90067113590792198824411146)) (node (lf 102816283967642) (lf 3293455) (lf 128655075131446) (lf 102816283967642)) (node (lf 16040730831) (lf 3383707) (lf 14362329174) (lf 16040730831))) (node (node (lf 120407194837147) (lf 1876069) (lf 10469965852) (lf 1071984262045827108)) (node (lf 3288719403) (lf 69826438324327) (lf 128654404042796) (lf 3288719403)) (node (lf 1564857) (lf 3391803) (lf 1035930176393625658) (lf 1564857)) (node (lf 14698586323) (lf 702645113209454616) (lf 983152) (lf 14698586323)))) (node (node (node (lf 221195) (lf 48934106603593) (lf 126454038577176) (lf 972891874627551240)) (node (lf 14966579355) (lf 8781695141208057757862) (lf 12482723880) (lf 8560262132181328658494)) (node (lf 3691421747) (lf 2023543) (lf 13690830900) (lf 3691421747)) (node (lf 57729796874311) (lf 3359079) (lf 8486457149184428113996) (lf 57729796874311))) (node (node (lf 3288604689) (lf 119311374549144) (lf 8043555121041219354652) (lf 972870983906312212)) (node (lf 1368103) (lf 62129454227497) (lf 125352379449384) (lf 1368103)) (node (lf 1107989974287311014) (lf 1720444884563640382) (lf 1032244) (lf 1107989974287311014)) (node (lf 128656686547147) (lf 3252619) (lf 128657088397396) (lf 128656686547147))) (node (node (lf 48929945346069) (lf 122610245099679) (lf 837755300651417628) (lf 8560226086891635212320)) (node (lf 102266259734699) (lf 1630363545429098570) (lf 102266124582956) (lf 102266259734699)) (node (lf 434221) (lf 3277083) (lf 109963645616186) (lf 434221)) (node (lf 14966972615) (lf 425991) (lf 14630649946) (lf 14966972615))) (node (node (lf 119857371906203) (lf 195720049893412) (lf 11543085096) (lf 8560226090190170095654)) (node (lf 7449600047) (lf 131407344877742) (lf 1026915280557473836) (lf 7449600047)) (node (lf 1515681) (lf 3440973) (lf 116561655005256) (lf 1515681)) (node (lf 1531272257522515988) (lf 94568200896536) (lf 1035953266674679908) (lf 1531272257522515988)))) (node (node (node (lf 9887797121270329483274) (lf 66526426882073) (lf 10201579544) (lf 118753161674764)) (node (lf 10805813401) (lf 1908841) (lf 109959216431144) (lf 8560262138778398425162)) (node (lf 1387137825643986964) (lf 8121147447) (lf 116555749425204) (lf 1387137825643986964)) (node (lf 57729259986953) (lf 3391851) (lf 8634058123372137234508) (lf 57729259986953))) (node (node (lf 114361021759633) (lf 1558297154224275530) (lf 837755296490618908) (lf 972886377069330452)) (node (lf 15436464295) (lf 66528037642313) (lf 819749693805723692) (lf 15436464295)) (node (lf 1531963) (lf 3547567) (lf 102266795671606) (lf 1531963)) (node (lf 182524299550794) (lf 3449251) (lf 1035944470044786772) (lf 182524299550794))) (node (node (lf 48929945329673) (lf 122609909481630) (lf 8634031075386093895708) (lf 1044926379994693668)) (node (lf 26941055131685) (lf 13355938164155175485482) (lf 109962706092076) (lf 26941055131685)) (node (lf 69823216705591) (lf 3309867) (lf 119859250413626) (lf 69823216705591)) (node (lf 114912791199944) (lf 12482723847) (lf 126459138850916) (lf 114912791199944))) (node (node (lf 1946329101) (lf 108203214782563847118798886) (lf 94566053412904) (lf 8560289140584953397286)) (node (lf 12819226795) (lf 1657386792259289136) (lf 100063074762804) (lf 12819226795)) (node (lf 1679561) (lf 3490133) (lf 128656283091016) (lf 1679561)) (node (lf 52232775720983) (lf 83570937200664) (lf 12348211208) (lf 52232775720983)))) (node (node (node (lf 1695889) (lf 66526426767385) (lf 774704900767809564) (lf 972891874627551244)) (node (lf 2617548835) (lf 57731273498665) (lf 1053962166686400552) (lf 2617548835)) (node (lf 11437512784544503578662) (lf 16577781975) (lf 14630469684) (lf 11437512784544503578662)) (node (lf 57730333745161) (lf 3408241) (lf 13691191372) (lf 57730333745161))) (node (node (lf 46731190542357) (lf 120410684874907) (lf 10469408796) (lf 999917870841004052)) (node (lf 22542605918217) (lf 128108608659657) (lf 981879282806980652) (lf 22542605918217)) (node (lf 11584834533905444192282) (lf 3260685) (lf 117659958689846) (lf 11584834533905444192282)) (node (lf 5436465227) (lf 3187075) (lf 126458199326806) (lf 5436465227))) (node (node (lf 14497022105) (lf 15504023779) (lf 125354795368476) (lf 118759604551716)) (node (lf 11812577450) (lf 1957999) (lf 117659287601196) (lf 11812577450)) (node (lf 12819325111) (lf 3391797) (lf 128655343566906) (lf 12819325111)) (node (lf 5839167571) (lf 6346382606463792283672) (lf 15435956326) (lf 5839167571))) (node (node (lf 1310877) (lf 131407277777063) (lf 119852807651368) (lf 8560226095687728234544)) (node (lf 16040583343) (lf 1666396739890462770) (lf 102262634922036) (lf 16040583343)) (node (lf 15369674957) (lf 3440987) (lf 8486529204579442917448) (lf 15369674957)) (node (lf 122610110881991) (lf 109961363914776) (lf 101166210138120) (lf 122610110881991))))) (node (node (node (node (lf 319495) (lf 1108007568621101254) (lf 954846691940007960) (lf 936857579513495560)) (node (lf 6375858207) (lf 131407143297191) (lf 8456142888) (lf 1044949475108126800)) (node (lf 11879686289) (lf 1859763) (lf 109959619084340) (lf 11879686289)) (node (lf 117661570236615) (lf 3375461) (lf 1053952272424058952) (lf 117661570236615))) (node (node (lf 2214731789) (lf 119311374647496) (lf 6862963500321660567580) (lf 101165807435796)) (node (lf 55528357437477) (lf 66527500754985) (lf 1032232) (lf 55528357437477)) (node (lf 9076653869361651925158) (lf 206716307161176) (lf 15704342580) (lf 9076653869361651925158)) (node (lf 129207314784459) (lf 3359091) (lf 981901274516242516) (lf 129207314784459))) (node (node (lf 84023517438318590189256710) (lf 1826911) (lf 100066027552796) (lf 1044953867785797654)) (node (lf 90068884478223274941366282) (lf 1925227) (lf 6863008545114027376684) (lf 90068884478223274941366282)) (node (lf 483381) (lf 3162391) (lf 12214730806) (lf 483381)) (node (lf 13893198023) (lf 3408255) (lf 125358956118106) (lf 13893198023))) (node (node (lf 120409073885339) (lf 195720049893474) (lf 10470015004) (lf 828759099599880230)) (node (lf 3288719399) (lf 131407411994831) (lf 11543642156) (lf 3288719399)) (node (lf 1564849) (lf 3277119) (lf 1053944574903140410) (lf 1564849)) (node (lf 14698602707) (lf 10200875032) (lf 1032304) (lf 14698602707)))) (node (node (node (lf 352267) (lf 66526426882133) (lf 128653061865496) (lf 1044949469739221000)) (node (lf 14966841503) (lf 9076843046387410583718) (lf 13422362664) (lf 7969930297422576746566)) (node (lf 3959873587) (lf 8523817079) (lf 14227767348) (lf 3959873587)) (node (lf 44535120453641) (lf 3424615) (lf 954875278705459276) (lf 44535120453641))) (node (node (lf 5436219409) (lf 119311240331416) (lf 94568469331996) (lf 972874282441244692)) (node (lf 56628540153895) (lf 66527500738633) (lf 126451354222632) (lf 56628540153895)) (node (lf 1107989974220161190) (lf 1720444884563509310) (lf 125351842578484) (lf 1107989974220161190)) (node (lf 128657491853515) (lf 3375481) (lf 14227996756) (lf 128657491853515))) (node (node (lf 18143619768329) (lf 122610177982670) (lf 109961632350236) (lf 8560262115688654241824)) (node (lf 128654538801323) (lf 1630363545429098538) (lf 8633913990591875072044) (lf 128654538801323)) (node (lf 434205) (lf 3227943) (lf 112162668904506) (lf 434205)) (node (lf 16040845519) (lf 425995) (lf 14630715482) (lf 16040845519))) (node (node (lf 119859250970779) (lf 15571132642) (lf 1026915279751708712) (lf 8191327237512327004198)) (node (lf 11879702699) (lf 131407076245678) (lf 1053936878321745964) (lf 11879702699)) (node (lf 1450145) (lf 3490125) (lf 117661166649416) (lf 1450145)) (node (lf 186922681647124) (lf 10200973336) (lf 125352379547748) (lf 186922681647124)))) (node (node (node (lf 81605370723245044590002182) (lf 66526426865737) (lf 1053925883742339096) (lf 972870983906312204)) (node (lf 10805813393) (lf 62129454243941) (lf 13690830888) (lf 8560262142076933308496)) (node (lf 1499191) (lf 8523800679) (lf 116556286296116) (lf 1499191)) (node (lf 57730333810761) (lf 3441003) (lf 981896877409255500) (lf 57730333810761))) (node (node (lf 1543675923) (lf 1558297154224275482) (lf 900805692213329948) (lf 972888576092618772)) (node (lf 15436529831) (lf 66528037642281) (lf 837764092583641132) (lf 15436529831)) (node (lf 4228341803) (lf 3383707) (lf 109963377180726) (lf 4228341803)) (node (lf 182524098199564) (lf 3473785) (lf 1053958868554301524) (lf 182524098199564))) (node (node (lf 12349341849) (lf 6913040483) (lf 954848890426392604) (lf 972870983906312228)) (node (lf 26941055131661) (lf 130857656139978) (lf 8633977040986658373676) (lf 26941055131661)) (node (lf 69823216705583) (lf 3178801) (lf 981886980865081402) (lf 69823216705583)) (node (lf 114912791167120) (lf 12482723851) (lf 128658162139236) (lf 114912791167120))) (node (node (lf 10738704538) (lf 131407277777123) (lf 94566456066088) (lf 8781695105466144456742)) (node (lf 16040452267) (lf 974947) (lf 900822184887795764) (lf 16040452267)) (node (lf 15369674953) (lf 3359063) (lf 13422690376) (lf 15369674953)) (node (lf 52232641470487) (lf 83571339853848) (lf 101165807435784) (lf 52232641470487)))) (node (node (node (lf 1433759) (lf 119311441764553) (lf 85765396955164) (lf 1044949469739221004)) (node (lf 2885984291) (lf 66528037642343) (lf 15301640232) (lf 2885984291)) (node (lf 11437512784544503578646) (lf 16577781943) (lf 119854284357684) (lf 11437512784544503578646)) (node (lf 15638143177) (lf 3441009) (lf 13691240524) (lf 15638143177))) (node (node (lf 46732801155093) (lf 122060489244874) (lf 1053928081825628188) (lf 101165807435798)) (node (lf 26940786663433) (lf 15638249700) (lf 11543150636) (lf 26940786663433)) (node (lf 104466155454634) (lf 3293453) (lf 119858981978166) (lf 104466155454634)) (node (lf 6376005711) (lf 3219847) (lf 128657222615126) (lf 6376005711))) (node (node (lf 1269787) (lf 15772459235) (lf 126454307012636) (lf 1044949469739221028)) (node (lf 11812577450) (lf 62129856929895) (lf 119858310889516) (lf 11812577450)) (node (lf 12819292319) (lf 3359031) (lf 12483166266) (lf 12819292319)) (node (lf 6107603027) (lf 8633778871607937433624) (lf 15436071014) (lf 6107603027))) (node (node (lf 2214846487) (lf 135805324288199) (lf 426024) (lf 8560289146082511536176)) (node (lf 1450033) (lf 2023651) (lf 102263037575220) (lf 1450033)) (node (lf 1745101) (lf 3473755) (lf 1026930673720262728) (lf 1745101)) (node (lf 9076798002144061571270) (lf 112160387203096) (lf 972868784883023880) (lf 9076798002144061571270))))))
set_option maxRecDepth 524288 in
private def p11991 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfde01e83f68dc7017c08581448dc31b6429244398976054421c4477815211da17ec2fd075d0efe12b8311077d1b7e15884988dbb08f41854433829a10ca36dc20f0b751b6612d82e505991b5e0a6842a8dab04440ae81408da703fc06e4289863a0a2227bc30902810d560ef8354880713dc0a784028da3025403e4375807e0dd2367c05f006d0d5612d831106a91b0612d83170d811b3614f832b0d871b0c1e44575842e15d2365c2170aed1b2615a83228d8f054c02f8140873b0e74178432b862e0b8c19543e585c20b942ee407f808200fc1f2406180fe01821b8c1df006e0dc40f545bd849216f21a1c2b106851b1608380e28d831b0416a43bd877a0c9a16ac25b05ca0b52352c2e10d491b0e1b983b28d830de41cb469385c614c2297c52f029e051c225452f89f2052c21e44f7886e052c27b435b85320d6a023c2990a5d00e601c8046884f0a5c21340fd811a03f2348c0f301991a3e06780230359196603382428c7f019c2c2c2410b030c240a244c380ce0bb21d2c111024d0dbe1b783a48403088c10042b985ea0cfc19442ab839e023c12942a1829e0544261419985560ae20c7c2ab05420ad42f6407f831e01fa030c18f0c1e0184308418f831e0662248c2b90b020adc24842b985720ad4256457d852e0aac15485848a271604289857c85db079412042eb85d6008c176462781960372301c211042a16c21adc31104ae1b0419243558c060c9219bc3370655040e1ad8102801f03141aa800e833b0c840974195867e0bc20c9c313064d063e0c9818f032a1a5a0cdc3bd076506660ce819903361a4a0cec68f033a1a42301c197075d0a4612e826e851b0a4417f828c869b0c3c195433d834e0b5a09dc03f03e1020e05d80bd0c05012602485f4809f020c02780530c45020e313804b0c7d004e05f80bd0cb1003612e828e800304ec06b8013001a00040414013869a0cf4009408381ca020a360c3b10712099a35fc1e305f70c84185411585f6045235ec25904cd1aee18783228d73097c06482d8870b0b8412c838505991ade16f825b05991ad607f82f28d67074c1784341863a0d02356c1550d51183612c82688b070adc192427784ee0c2a1ddc315077514ce19a811e8777047c1938335866a0eea0f6c33303d90d1607980b4801f003c07283448a630c5c196452f855e0aa42c14513853e0a9414c857e877b0ef41d744ff855209b4269c6ad064909ae12c826a847708ec167434985e60cfe19883b68107035c009833f0189011e041800d0692011a267c31f0615037e08380de89030e041e5837f07220b8416682f7065511560ae8111027d11262248455090a0ab42984455856e0aa424044498a66120c158852e887f13fc0a684d2884f095c13443c585c20cb21e0c39105a10e161338385072d0ed60f281f287530d441c4826705f207aa1d3c1dd06a207aa1d1c1e303e50e6e190812885a30b84168439984be0b5a1c9c1a7047d0e3e033824086a70ec419343478022003c168433b81960b6219cc25f04dd0946065813e84770dcc1cb407386e60c9a01bc1df0471009e002802700e600dc1a3833880e701cc009418d84c20b5a0c5c0e9008b0d14022815a825b092c0f3823e81fb08ec03640b1811e03f4128409f801e035404f80b08017039c05d802901b6002a092c125060604b2063c3530696056a058c0e5018d002e005833a802b002c00a407f852a063201bc07f006d01860cc818a801b003403040138016004a003c0070161011e002804686f30ed41bc438b876a0e3a1b0c3b506c10e161da838a86d70f041b54381870a0e021b7c38506dd0e461d18398871b0e8c1c84197878a065a1c1c3c507250bf61e2838c832f0e9c17e40c7832e031a1b4c25304aa079c122404587060da201bc037009201121a1c0a90d5d0d060c28204802f0d0c00b4015868200521b3c3c107520bf21a5c39b06cd0d261a4834a86ab0e0c1aa4403828e11221a0c341002d0fc60ef81ea818b003c06243df828e133a1b2c3c106c90cfe1aa8383067d0f0e1e183f10a2600f421f43c3878600ec01f84548787100c02083de86eb077c10d860c86670ccc1ba43b3861e0c921bdc3c106f50dce1da83b2868b0d1400b435187820dca0cbc351032e040a1dfc2990d5d0ef61e283c3065d07160e28024875b051c2134359828e13121a7c3ad069d0d061a083bd06710cee009810306760efc1ac4349875a0d221a3c3bd068d0d361cd834c87430f1c1cac3c107290d5e081801706ae0ef41a0433186620e82352c30f065a1a9419146a9861e1aa21b1c20b064d0cd619a83628c1b07b41dcc375064e0cce19983b8866f0cdc1e1432f861e0cba1aec3c106b90cde19b83af064d182e187832686330c64197435f878a0d7a304c1e3044207ca1d5c1df03d90de61d582fc86e30dc41e2837886ef0f141bb4607819e050a0ecc0f50199075607980ce803b075400e81d8838f08340c8c1dd03d506360c8860d031a18220c8c18b0c1e06443034197877a0d5a0c5c1970316182a0c3c1c7030d09460e78024840f071c0d54201840e0c04100424f84a2008412746b183460b42357c32504d21ab61d8838987820e22045c3090602022c09446ab834608e2354c3250d4f0cb4352c3af0d470f141e146a186260854193469f862a0c9a34ec53d042614da2cec1d30b39) (ReplayFast.packedGroup 6 0x9b408981ee8b47097c16c45858cd6046c340458184c20cea27bc06709ed15d60d082d6874f043c08e433f867e0c920f6c1ed0645094608882508383082406180dc8143182c1d383b0801f0b8c18886b704b60b3c37986f5038209d4050800e83170adc383400f805e003a083c081031504160838105004915261c4826c8a670c4c10a832289cf15d42d6428d8c621814025864081a3038c070810501a1042616c86910525002e33d865d0c36002c33540ef81de0422000c02900010a16142830a828308fc122812d011a009206cc6ff0a9101be0f2806e8113022403740d78dca173a027c7090a1d012602785f7009217ca047c08f0281035606a86790c32036432d40d581ae035406d861681af185406b865685170a34145818685f7079c17d40ef81de03c416c44e581de0332271c54d042e15421f6c14d07d90d660a48358839b057c0e644c5828e052425f44938c0a19ec05f866a81f303e405a4487804a093612680650481072e18785330c15004e0e585f900261942240c50f028e154223bc3f109bd0fb60a384cc83970fb40e5446d8e1615b20d6c30f03590cde1878336843308642d8440b8b3e068c2e843ed818202ec2fe43e5848e050a1e0c5e90b66085c2bd434d8b4209242d141cb8cce004c30041438d860d32058c25f01960b640588181039502c606f80670b0a02c40a141cb8196097c16d82d9039606aa1dcc2b108e50a2e18e828a873b019c12242cd84b20b3214dc29b0be10dc615782b10552124a1a1c2e106921aea18bc389073900de18b803705ed0c5e1dc831704b20dc41dc83c1061e0d0c1e5c14d08d90f0637383b8877b083c2e243b98a4e12fc295852d061e039423f43a183be0e6e12482368703085420a437f85521b0c37d432f861e0c9c11bc3b1075e0dec351832f046d039612c80e486fb0c3c1de4375843e0e8a072c2b10dd1003e072800e86e313a40a6852a86df05342874353862a0d4a1b1c21b041e102a108c21b0422170a17bc4e1029a148a16ac1110d8e0e92155c4dd029a146a147c6eb0a39094e0a6852c80e70f9403985e68497092c0a68486849711dc262420984b20b3a102c25b06360b7c101c0af04e907361018205039a094a100c1d3036906b6353832682470b8437a410b83421b3a07ac123027d01ce16f85de806f042c295803700ce0dbc0c0810b0a1e03d4039820f0a36079c12581ad048901ce01b806700e60f241b9810b0daa1a7c2794073806e042c294852701ea01cc296410b8dee00dc07a8247029a13ac27284e7061e1bec1e48373040103d6033863f048501ce12386fa806f00dc28e80370a5606041b8803706de143c0ef85270a1a068c296868f0a520b8410480f505ee042c0a983a1051e149415580728217149c0a186070282075407b810b06060a2c16a8524851f0c3c29383a1065a14941e48363051d0bde1878295057a1b841d783248413149c02f870106fe0e0424083910796091c36c82f705a214940a980c3063a061409f8309041100de01b86f685130a2407d80b2806f1bac0c08371006e1c4211ac131073508062c1846c80e70614144403783be0c5c0a684d909d6068c187837507da00dc264810d05aa138c12e82bd046a0df41c080730796083c26e818505120b741a68247040108d60d186ab046a017c123824909ba088c14742d583be0b5406186c0851f03d415e8185063a0a3c0ff81d50b0100de36a845500be030c01b837f0782139a1b8c6ef06de0dc438284f30a56143c28e831507711bbe1b786f1029a13a427584d509be0c3c10b83b987720fc21b8c36f0e1e1c140c087150a1a147429381a30dde0dc238ac36f0a1d1c3e0c0870f0e211c4e0ef86aa8e1f11540ea86d500be0574088836f0e26053426c84df0e1e1392389c19d04191c461b786f08e1f068c1b844cf84ba133a10cc21908251c3610b870b84360ff211dc23b06491286250829f09491c261f8851c843308642bc470782021bd207ac30701e916ae2d985ab05ca16b2382c52b0a0a085c28746ff8a76085c29b46fd83920952106c6ff0dfa083237fc5a10b62084c2b646fd841e085c2b7420d8af208342e1436f8dfa0dbc0bb817d0a561a3c30486ff07de1c0e10e85048dff14ac37f850d0a4e14b4294850505c21aec0cac1d303291a3e28e851b0a1a149c296852903461a3a380c51d0a1a1aac29346ff8a0a0ad429440cf81de033a1b7c36f0dfb07940338245098607240be81ac8df70b841a6436f8dce0dbc37546f982ba0444097436f862e0dbc37bc14d09d10dbe0be8177029a139c26c84d505c2068c0e982b5036a0dbc17846f586920eca379c2e3053e0bc2378c14d09b51a3e0f08249090208d217bc2e1059a0bdc196463f8c7e060434746ef80be1b52376c0ab015211b2372c2490b851b1e0ea813e81eb05140a080f5019d0d8e1b983628a6309242dd42a18542110a219c14f0865121e0538486872f0c7418540a5814a127a112c22503e50e2e1cb838b04e90cbe363832e87430b9436c83a10a61134e26986bc86f3053426e4317829a139216ac1df04b60b9418b86d905aa0e5c1e383790dca0cb2370c3830dc11b8e12c80a904d110b60a6842c85ab096c0ef837b072a0d9c01b86e305a90d4e086836706a51bae0a684de8dd3029c35746e7829a13aa372c153021604fa371c0c30dc5)) (q (ReplayFast.packedGroup 6 0x43c2ac811b023209b208dc0ad063a00e4368808f07f6010c10a810f0ab2123405484f882330ac4246410f82fa05dc2a7822d0a9a157c00e81d30c8502b601c808f036a0c040aa80ad03e6082c1be8249028e1472056c08f036a055401c8301015a03ec1be40ad80720c0407d8039048e0c0411f81b5011e046413c8155021e0c3430581ad075e0b741af8147023a02b408d822507dd046e17f82c5051504660aa810f061a0c0407d860b077606b41be83b103ee0b74123836506ce0bb402f8147023103ee10581f280730c74181830101f6075c24081b5014200e208cc13d01860b2c2d1852681f700e407d81b5063a0c7c18181190b52171c36d82490c160df408f81368233046417f826e823306d4047803901f6069408d831d06060c0408c814503ae072c15e81c6839715640a484e0838f0c04181831d036a023c01c80fb034a046c0a281d702320a541d984c507620d442a681c70aa1046e18e8231049e046a0d2c31d041a083c15e85a882370a541d983af06ee0a0418e830d0236066e0cf8226828b0a3c08cc1b5052a0ecc1d7837706060c0410e8281007203ec047831d061a04640eb8581049e047c15e820d044e046c2e585cd0d4a0b840d2411b83c209241be81fb023619ba08fc5a90742171a08cc1b5052a0ecc1d7835f0d4600e407d808f061a04640878155028a072c0cd81f9023e051c291411f84fe0c7415e82270d1605943414119836a0a541d983b106a200e407d85510ab20af40e3854c80730c7424d831d0232154c07d85bb011e0c7c181811f0072054c09f80b3034a05ec2b7820d044e0aec338811b0c8d069618e83030602087415e820d044e19cc08d8648823f0c7408c855301f616ec0da85c105c216fc05882aa80730c7418083030232154c0eb85b901f616ec2d0808f036a01c418681ad065a083410883c7079205cc1bd83610b26146c086814d023e137401c80b10e2616fa07dc31d061a03ec1d883250562126c1868327041e12620a2c11f03ea0c6207dc08f036a0c7413b82c9014203ec08cc31d0217051c28d40fb863a06d4047827705920dec1a8838901f6046426e85530b72077c0f7810b0b7e09ac089851a82170bfc18180cb034a042c0a2411986a203ec0da8303041e0774305811909be0e6c266411983ba083c1a8808f036a0c0c16f8285023209242e5825906a6147208cc20f0c160ebc1bb81dd061a0c0c1be81fb02320d9c12c82370b950b7e1f8855481f70c74181830101f6075c2a942c989b60b241a683370aa20c0c16f8153027e032c2d6837f0b5d0cde0aa82df8dbe066a164c3030602075c2404283828e143a13cc155021e010c10a81ca84ef0d4418e814d0a3603ec287408f863e0a0c18f81b504ee0ecc1d88351063a14f404780fb0a75023e18f831d0a7a0c04047822507f2085413c8541036a09dc186830309a6151427981470a6a0a162c080cb05ba04fc0a981ac818b0b7c06e82dd0d69023e18f8547063a0c7c34e82790a8206d413b83b3076e03140478544818b0d0c07f80c4811f0c7c29b831d0d3a06d413b83b3076e0cc429e833b05ba0cdc178824903a614fc047853884f306d413b83b3076e0cc418f82790a6e151c14282c902fa14e40e982f105c2151416e833b863e0bfc19d83078a6a051c27942c984f20c7c29b831d036a09dc1d983b106a214f40e3853a850b0c7c141c4c9029a13ca13cc1b504ee0ecc1d88351063e0c7429e80fb02ee14ea13bc31f0a8e0adc24440fb83ba083c0f5408f863a0c0407d839300ca023a12ac14909f106d6296830106060c740da81470ac6075e1c781d70739023e047825483af023437e41b58ba20c742e281e1061a09dc1d7831f0a9614b408681970602075c1d88351071209e41cf836d07e216cc2f381b50bb60aa4141826c836b05dc0be857b0b3e0ad40e982f1036a0b740d082c90732178a141c0a9094d09e61b98277863a171418f854b06021a7c0ebc20b041e07cc2d941a581960b6a093c30705fe049a023c513008e15f42c440f1834a0632019c03301e10716141828481e303c40e24021804200640eb421d84f209da10cc21908da1c3410e840087d301fc20443dd87ba0fa4215803f08490fa601d803d09750f761f583dd00820fa21fbc34501c101fe03f83f7088912160f1839688eb0b840c54385837606841c2445988fe148c05384be814b1bb405284e0874f019c36a439181961152003c0e7000d0d3e22c803f08850c6e18f812e85bf098416c42038636080a11dc25b05be0a7c11d433f81861b4a0e0c0ff038107f60fe8186866b069c32c41c982aa0c54153833f066a0eca047c1cf03920632046c08d011d0cfe05783a6859f0afc139867e853b0b841674297862a160a081c34f020509ce14e8273095a12cc14b84b0866712b424280ab08e90ace19f82f4853b0a7415984ab053e12a2159c299055212ba14ec2a705620adc2f5427384e617bc15185ec84e70a7415685f083270acc2f740b381e602ca07dc1a7048902e607d80b882bf0644199819282730b8c14f86ac826f15640aa8540808b021c0df80448127024c063c15f02e1031617081c0801f0b84187825b07661aa40a1818b07620edc0438395071a0cc41678273001204dc00740a38272028c06380c486af00bc0df835683830e440e040a1841e02822fbc38906a2) (ReplayFast.packedGroup 6 0x1d40f781e902321c14294807f0a4a0404296413984aa12fa080c31502720b8c27c8101016212fa08cc07503de0c5419183b106a20fc40c881490d8a02c4296851d0a36046427c4149897e14740a4807b09f1046607586ad05ba1ae203ac0750232053c294411988c601d608c8075029e13ca08cc44700eb01d40a7845304fe01d40f78315064a053c1db838d04ee0534230811908be01fc21781ef0516113a03ac43d04ee0c5414a827f00ea057c293824d001a146a03ac1ef064a077438283b106a20dac0f880750a1a09e40dc429583ba09dc29381ef062a11ec284823b039e144403f828b0a0109de1478277048a0a3e070852e851b14241f8850a8517074c1424151897a054421d41dd82ee0772126c529039e14920eec28b03ba053c22341dd85160a34134828b03de0c54126828503a60772146c14f08a50a2e2798269062a14340f78529051309e4142c2b3050303fc071427f88fe09ee0a7842284f3074c2824277829a053c217426b8cba1814060867a847708ec21c426984d210bc0a6843c84d305440a784be809b1a1402680b88457146c1098504840f09ec103839880e701cc2e5413d8aca15a409e8566817f0ce411580bf010609f408440f5868a03d2011c5a30732033401181aa84cf103c2068411039e0fe212dc55b039e1572124c21b07f5073e14b82fd023104060808136817302e41fe411d839e0472107c551041e154a121c41708320b8420d4231845e086434642098b3a15e20d4c21b082904b60d4812c840b08c42ef4199858a015411782190d11061e130848481df12940e98496817310440e983fe816702cc05c85a2817f061c13d8398806300c407740838332020c2fd80bf0cb5066633481990ca5026e00d801f0135080e2e085e7049217320eac2fd064906160ea85f6827b096c17282028257061428740e785c21aca006c2bd001902b609e80ad080900a6073802880870b9402140eb83ce04aa051c0eb0145003e153800e828b13a40a284da83830ecc0e083b6832b0b740ca41f9840a07e42104193806e064c10441cb806e072a081c21f020508361068243084909360a78462848b12fc0a8843c8487052421a423b829e1b5a0c2c20f0a3500360c2825d0512003211bc3bd0b650236034823704860c24046423780d20912118c5bd0b91087610e841d029a107a10ec14f02a211a210ac359087d08461088149028e12d2108c4c7029a13c2106c151029612da006c31d00190826260814909f501ee033807a82ab055422742058296052420e413b87620d4409d4193829a051c0c9803709a107be0f784a1056e0a9c2ee41ef83de0a541484155829e1412048c1550b8d01e6048806500f107fe0f3824c83f707ec0a3814d08d507ee23c814908d102d6088815d016907e60a8846a816b02d422a416383ca0c2a0b0c16102c600920fbc3810b8907d60a38558825304440ae812883df07bc0f9c2b1055212920f7c5d9056e127a0f6c451029e149a0f0c0a909fd011617880e9005e01120e0c2e10381077e17382e900490226044807a83bb053c22741d783ae053c0a884b883af10dc0a6842883ab0be4133410984c204220e0c33103820bca0e3c4f7073906f60e78368836b0b0c13741b384420ed2044c08900f9065636482b5032905960b2812e82bf083c0af41ad8b0a19020ccc0c10bfd064e218814f098103de16b82db01ee0332052c0a508b1015602a8371092215fc15d84aa80ab01542c48193096501560cc8491055a1252016c5e50d9616ba013c61d0c72009c325400980120152008c01100590696188823a831f052c0a3844282ab14c42ed4145842e13520a0c14f029a0eb209ec0ad07c201041f94107827a0ce203fc2bd052100ee03f83e908b600ec28c4015836606f400a403d820e0d3c01e803b0a2d041e20383e300820fd2042c4d5029a1412000c0850001024e0988092805b00b4083413d82e60b0a09bc3490649040e0c2831d03c607fa06dc21707e100a605d80db0052040a095c1410352121a08fc2e1062e1af208ec2db05ae03dc177411b84ba0e5a08cc2a30409045609480f90255043e0ee831303d902e613e80b882170b8410440d781ae17a2023c047031e042c15782a50bd5042e0c785ef04ca063c14d40fb85521aa2070c0cb01c103ce1c4835d022a09a2006c185001902d60ea831a815b02b401e803f088102b622b803b0a29002630180ad04361682002c00500121892056c6030b85023e088812880ab023c2094051825203cc18f80b4809b0a34026862300aa17d2026c051009a17ca047c3630801010e36c825b071500e61808303063a06d401c8043011e042c05680d303ae0a3a056c0fb0159042e047830106060c7402181d7007206d408584df01f60c0c056410b811e0c041818043007206d407d860b021606d41808303063a00e402181d701f6182c1d786a307620e5414285cb0b9a0c04181831d03ae0c341e282e102a604fc06182090306171a085c1e1073502b612481e1065d023e18e851b063a0c04181804303ae16e401c81b5061a02b41d883af072a023c0a9813f06f2030c06585bf0b820b8410486b10b7605f42c940ad81f60c9a047c043036a1a8c186832d05ba0c740a684dd0b0216fc1e285c080870c74021810b0aa5010e01c808f063a02b436883fb0086085435083b10712))) (q (q (ReplayFast.packedGroup 6 0xe240c240618a5a0004224803100c2009c1d983b1051e0e2435e852680d7189c07f80cb07660edc198830f0a5204dc06282e30a490186000852280af0ecc02483b0806300040188057029a112202bc05705520ee202bc46f056e13b2026c0a9098101260548548806300c412984ea8063000417b800107660ec41c48030807302a41364031814a09b2015c14d09c1008e359820105ba15d2001c1470a5100060bd80030002060c01c400b809215ea001c183001600c400180d0802b051c2b1400380460004005804d006203fc0f7811102ba1b541d3805f035e000c26781db06520ec41a8837b03d6005415c85ad0ada074c1a18590802b16dc2c786ab0b4d000e00e80d305d60fdc161826f024e04c40b4822f04621844310869b0c9e1a5434b80ed000600ac04080148063008c005804d01fe07bc01b8193042a0d0c08c85268047060c02b804d01a6000408b8031045e05bc0b58022806304c4018405780ae01340058001019e1152026c0e30306002c026803700c201f404a822f04d607ea030c059009b038c000800b009a02d402bc14104190136071800b00ae002c0008061009a0342030c00b00c20004035852e80c300041618131003a075c030852f0222057407a812e80c30c84116818900c1015e01b8042809b015c026406b82ba0b5402bc2ff036901360ae811107ee04ba005c1830015012610985c48073082c01c400b8002002c1058339006a0af401cc2190262017201ac17b0585002e0bd800a804f038c0b7807c8017002c01c80e3004e08bc018c16f00ad009e00e805d0099008e00e80490172009c321400b84be00d4005803100f9002e000833905860c7c01c800b0252008a005c03500161b44117400b806a000419c825f00720b0c039807900e201f404b81df0b461a4400540358072097c19c8001005a0c7c00e806b00e600d40b384e50b4609f4092406b84be008c08886d50616022c0364035863e097c19c807300ea066c11781e7012601ac07b824103fa00d4084809903bd01d619c825f00e60b1c02e8035013603342d180d504fa0f74249862f0c7218ac316802f013d00d60638171006a07640ef85a280e70c7c088815d0daa0e94185827d047a0b5a01cc03902d6038a01cc03900b305b403e403982d60ce40168001026208bc12f81ef0072008c0fc831f04be020c05f812105f500e618f81110616076c19483b106a207ac11d402d85860ce2011c25f0586008c17382e90356033416d4013845618241f74001830600041838001002600b40f78547007203642a5807f061e150c171813701fe03742a280c3034900e6000801300ea00b403d8547026a07bc19483b1076e0ebc1ca83310d4615142a581230df61a9417080ff01d2021c1a382f101ba056c01781bf01860d2c168801707a2068c1e9402d8026000403a80370421004e0008075002602c418340138002152c0f78001005a01d419c817b0166016418783b301b20b0c01c8207029a004a02cc4f5029a132a016c075000201ec10880650a9614ec050853c80030164000802d062a07bc19283b70662038c07f82f501de05ec247405980021292021c3ed027100e63828038805b00b40f78315064a00040c18043028a053423f4043879600e61d88351009d00b603a800100f607ea000c1830001004e12f803909aa13640ca829280030004075801302920c5401681ef025a0c542c183b1072a16ac09b80ff0b5a03740e780c30b1a1ac42d2400180e6085c009807501d60c54016858307620e541bd836b00e207bc021807f09ce0f042b8856b03460b8435486f5036e1c4c00082d0808703ac03a80730436082c133809500b100b6075801300e60404086831503de166c016807f016e16dc2d385b5034602bc02185e6816f17842e683550bb901ce082801301d6052408081ef062a01cc14882eb016e03042d581370cca02ec33b40c1862a0c8c1d8835103e20fc40898655015e1722039c1ef00e60304096c07f0b160a2c2b640c185860bac2d5819f026e184c060866080e707bc19183b1072a0d440f583f105f201cc2ca859706860cfc14e407383de0c8c1d8835107e207c4089807300fe0a2c2b8407385860bac0cf80730cc1041600981ef062a0c8c1d883510b5e0fc42e640eb829201d408080eb0162051c0bd84e281d707bc18a8323002601d40a480b10202051c1d883510aaa0fc42a8401380ea040418a81ef064a0edc1c6801300f603ac082814709c601fc12d410583de00b42f3807f027a07242ee40eb80ea01ec08080eb028e153a075c10103de01d40a48315064a004c03d80eb028e0ec41a882850aa2074c0c8855304b600342a640eb828e157a009c14900ea040400980b100ca051c107406583fe03aa009c07502920ce4059801300ee0194075819b010605ac0b381ac81d71b1409680eb020a032406e401382de05b4009414982920fb4080414980ea04040f7815f00f605220afc14d028b05ec0a24149862a0c8c0a683b106a211dc26d4119829a0f7a080c50d062a04040a4852902ee07bc1444101862a04040a481ef064a0ec41db836b06a20cc406885270232057c382411980ea149c0f7811902bf01fc126411980f604620a4c10100ea00dc2938193042a11d425f4119851a04641f881a30a02080428a41198a06147c0738520820304040c1850e8203) (ReplayFast.packedGroup 6 0x4275401d828e155a000c0d3029a0002003c60906ea01140238043008200fc0f1800702fe00540e2805500fe007431d860f0c8a1a640258242800f011c0228271008605fc00a801d00aa01fc01e866d0cbe19f4003861e808f010c020803f04c61afa022c2c50087010402181e302360c841fb816480870c8402081e302360452020c03f0222034201fc17f007e044402080650111010600a8080807f0c840f1803f036608d411081cc807f0e8c10f81870d7e05fc12f83f70582011c071803d802a01fc00e865f0c1e19b431d8687017a05a41f380530c9900de17380f0804304c43444011816215ca007c009028e0032004c5290a56002401c80330a45002629580370a4e00441c8800d001e149429680330a46052c004843c801f07bc0088271062200840078522806f14ac01b8523002207bc0e0852c806f00cc295401382c20942008c52b0003000423f84bf0a4614b418780e50a4e01042914001848a14b418780010a1a05cc0be85290a0a004c36483b100860d44008804e800306c4000400f801a0c941d786a3076e0cc429480d3079a0f3c292852d06561a4c171808702ae04dc3798357001e01442934021807e1492004c021097e0024038402183de0c3c269852700b2022429581ef07660ec4294803d005e0ea4105803700421c1201ec0d300b200340f783cd079e14b401e852504c2015c00a403d83de0ecc1db833104ae0efc041805f05c602ec01e40418a560164021403f86b614aa006c5610abe00fc020800d0ab1010601c803f8ac214bc01f802306ea00fc246802300820fec0f784f90aa614cc1d8804500921562022c177004501060988225012a01bc03b403f8abe13e4011802f00c6011401f804107f6112c04a856300b602842a9405b8446016a022c06303de0114030820b00ba01aa030c061005e13e40a7832908960ec40218351075601942aa4063805e07bc27c813107f601ac09d832880c300bc2a9820f021d01160f7811707aa0f5c2ae856300f20ecc17083b702861aa419880448047008c0198560801b003424640238ac215642a682af09f2158c1d9807307610036030855b0a6a0a5c1d88351001a153412e83b706620dac15b81810a9e158c01180e70ab900360bb800d005e154c107819080c3158401c85590abe158429a827100a2096a02fc2e3053e1bd202cc005007101460838000807b0c440ea8274805f00bc2d485b1002e00e2017c0330b61005e2d8836f09b6005c1c88480802f16b40f7811707b20f6c2d785b3076601e417083b70286024c198808701d20bc40df802f002e0d2c141815a806f04ac2954035870a074408f402183ce0d02008c067006d002601b8005802200140838015001100460048111000a022c0ae82bf002a004409781ef06020bfc186832100ea0c9412783b10cc60e241028091084e080a008c39101490026088800501160e44004801102d6026c1d3824f01ae008401a8338804309cc15f82cf0cea198c05d833280230574088800501160672004c15d0249001618f8005026204a2002c31f0012004400286d502ba0054047816d00fa01b40dd8175004100ce0c0801480130e4404d86d500220634031800903bd00460d0800504c20c7c36a805f02220e4418581db0022026c0f7803307620dec11c806080670ecc19481f7090a00a2008c05900a1002604b807c800b098418f81110daa1b74002815d02621b5403483a7072206340ef809902e200cc0dd809c800b0c7c36a809f03ce1be408883a701fa09840b1839102ba04d408b808f02d605b40c6822900120b741438005007a00ec05683dd03160872002c63d0c6e18a4319862f000a18d40e18010813f0c7c08882610615027600a809b88660a82009c0130e09020e14c86cd05c60bc407d80830de901e60f78122805301e42f44007813a00a405d8006812707bc354408b868a03e409f406f811601ba046c52701520232026c093009a11ca049c0a70156120a046c527015611c2041c15702b20d5a040c18f09fa053c226407f8412179203ac393034e01d2009c70300250146088815d08aa0144092407b83be0b6203ac11d05ad019e03a830500cd01e60d485b2807300e40bf8014807300e400a826500f6025403c407b80fa00e203cc13302ea066203ac1a70739019e0d3833d066a019c04681bc80e3053412a406b8492154201cc1f300d600e4038406b8a5a00e601c830f09a500e601c8527029e118401cc2690072053c035852e80730ecc1d88389087a00e4211406182a2053c216815080af079419e839305ba0f92018c45d029e148a00ac1ef00ea00c402b806100f2005425380a90bc6096430686af070e0c541c1854b074e1154061840b05a501e602b80010bb501d602b807100c100c6030814700ae00c4070856280e3053c233405780c2015c03883b30762051c039c38900721232038c05700c200040fa405780ae0184018800101c201c4039830f09a60ecc1d883890072128a039c59907660ebc35183b70662175c2ec86fb01ce127c1238573001e130c2ea8103012101c6018805701c2018403a83b307620e24038807280eb00042cc800101c2175c2ec8075067e048a03ac3b3075e1a8c1d88395061e175c2ec83c505c20b440a986b10342071c2e340738b5a1b8c24c405780c201cc02b827e80e700040a7845c80e3)) (q (ReplayFast.packedGroup 4 0x4401c800707620d440f782650046002c00083a7003a036c00b400b82ba044411a8227058a0082001c1750015000600481ef0002000c056803b028e07041e180590019000e0048039000e0ec40f780f3015209ea000c039000e0ebc35183b1072a0e240f781170002000c01782590c1a092c18782e106fe042c1e282cd048e021c05181a1032e076c119802a805f00e40f7800707620e241368039011a00140074003800200e400383b1071207bc026860d09de001400184d0805708fc00e40298052002401c802a8053009c01c8030803b00a401785cf006a00f402c801c807b00a42e7802f03de174418784d30ba500d628f8029807a173c01785d1006a127402c8028806b07bc01a8014807b00242e7802f0ba20c3c0f0402f8b8e00cc2e7402988fa051c245400b80160022008c085001205540148579028e003402c8010805300f40f68579005200f4201802f00721154061800707620e540858576805315e40178039000e0ec41c481ef0a0e161c014860c807b15e40178039000e0ec41c481ef0d7a149c0a6802709ad00be2bc80330ae500a6054848e8047085c017400b828e008a003c1ef06520ecc003823702f2001c0f783b300160ca2003c029000e07bc1d9803c805300a409881ef0652082c02e402983de0ca41d98028807b) (q (ReplayFast.packedGroup 2 0xc000800500510006000802d000500060198029000600540008037000e0064009800e800f000c00a8001000e032c00740078006001c01b80df0049001e130801b003e032403d40018066000417b40038066000c0008030800700040e580010bae000c00085d9050201e2001c5db000300540bf800302ea) (ReplayFast.packedGroup 1 0x1200040a68027000500060a7800108c9000e2748001801e00040ba80148003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11991 : (runProg 5 (evenMask 217) (s11991,get4 s11991 0) p11991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h66 h75 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s11991 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2237 u75 75),(R (R Z4861 u48 48) u112 112),(R (R Z6829 u28 28) u68 68)⟩,⟨(R u7 Z713 7),Z2648,(R (R Z5082 u84 84) u90 90),(R Z7737 u28 28)⟩,⟨Z1195,(R u121 Z2956 121),(R Z5353 u90 90),Z1195⟩,⟨(R u98 (R u66 Z1757 66) 98),Z3739,(R Z5696 u124 124),(R u98 (R u66 Z1757 66) 98)⟩⟩,⟨⟨(R u71 Z331 71),Z2272,(R Z4907 u84 84),(R Z7032 u70 70)⟩,⟨(R u1 Z823 1),Z2672,(R (R (R Z5173 u48 48) u84 84) u112 112),(R u1 Z823 1)⟩,⟨Z1369,(R u121 Z3060 121),(R (R Z5396 u90 90) u127 127),Z1369⟩,⟨Z1871,Z3829,(R (R Z5754 u48 48) u112 112),Z1871⟩⟩,⟨⟨Z459,(R (R Z2344 u110 110) u125 125),(R (R Z4949 u90 90) u120 120),(R (R Z7253 u28 28) u75 75)⟩,⟨Z982,(R (R Z2716 u84 84) u124 124),(R (R Z5205 u90 90) u120 120),Z982⟩,⟨(R (R Z1496 u94 94) u125 125),Z3382,(R (R Z5488 u48 48) u112 112),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u7 Z1992 7),Z3875,(R (R (R Z5799 u48 48) u112 112) u120 120),(R u7 Z1992 7)⟩⟩,⟨⟨Z620,(R u121 Z2544 121),(R (R Z5038 u48 48) u112 112),(R Z7563 u82 82)⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z2827,(R (R Z5292 u48 48) u112 112),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,⟨Z1590,Z3575,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1590⟩,⟨(R u57 Z2095 57),(R Z4748 u120 120),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2241 u75 75),(R Z4867 u127 127),(R Z6865 u68 68)⟩,⟨(R u71 Z733 71),Z2660,(R (R (R Z5095 u48 48) u84 84) u112 112),(R Z7764 u28 28)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u121 Z2963 121),(R Z5363 u90 90),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3776,(R (R Z5705 u120 120) u124 124),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z2291 u112 112) u124 124),Z4925,(R Z7078 u74 74)⟩,⟨Z879,Z2677,(R Z5178 u84 84),Z879⟩,⟨(R Z1390 u75 75),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),(R Z1390 u75 75)⟩,⟨Z1911,Z3835,(R (R Z5768 u48 48) u112 112),Z1911⟩⟩,⟨⟨Z547,Z2413,Z4967,(R Z7289 u75 75)⟩,⟨Z1053,Z2731,(R (R Z5215 u48 48) u112 112),Z1053⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3425,(R (R (R Z5492 u48 48) u112 112) u124 124),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u71 Z2018 71),Z3883,(R (R Z5818 u48 48) u112 112),(R u71 Z2018 71)⟩⟩,⟨⟨Z641,(R (R Z2582 u54 54) u58 58),(R (R Z5057 u84 84) u90 90),Z7584⟩,⟨(R u7 Z1137 7),Z2864,(R (R (R Z5296 u48 48) u112 112) u124 124),(R u7 Z1137 7)⟩,⟨(R u96 Z1649 96),Z3611,(R (R Z5585 u120 120) u127 127),(R u96 Z1649 96)⟩,⟨Z2136,(R Z4768 u90 90),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z2136⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z2246,(R (R (R Z4886 u48 48) u112 112) u120 120),(R Z6879 u68 68)⟩,⟨(R u96 Z787 96),Z2664,(R Z5132 u84 84),Z7825⟩,⟨(R u121 Z1274 121),(R u57 Z3020 57),(R Z5377 u90 90),(R u121 Z1274 121)⟩,⟨Z1826,Z3789,(R Z5716 u127 127),Z1826⟩⟩,⟨⟨(R u71 Z368 71),Z2295,(R Z4934 u120 120),(R (R Z7133 u28 28) u74 74)⟩,⟨Z940,Z2681,(R (R Z5185 u84 84) u124 124),Z940⟩,⟨(R u96 Z1426 96),Z3335,(R (R Z5406 u90 90) u124 124),(R u96 Z1426 96)⟩,⟨Z1924,Z3859,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1924⟩⟩,⟨⟨Z555,(R (R Z2450 u112 112) u127 127),Z4998,(R (R Z7491 u28 28) u82 82)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2743 u54 54) u61 61),(R Z5232 u120 120),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z3517,(R (R Z5544 u48 48) u112 112),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2030,Z4325,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2030⟩⟩,⟨⟨Z652,Z2613,(R Z5069 u84 84),Z7628⟩,⟨(R u71 Z1165 71),(R (R Z2899 u54 54) u64 64),(R Z5313 u90 90),(R u71 Z1165 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z3707,(R (R Z5680 u48 48) u112 112),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z4795 u90 90),(R (R Z5866 u120 120) u124 124),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2257,(R (R Z4901 u120 120) u124 124),(R Z6988 u70 70)⟩,⟨(R u96 Z801 96),Z2668,(R (R (R Z5150 u48 48) u84 84) u112 112),Z7848⟩,⟨Z1353,(R u57 Z3031 57),(R (R Z5381 u90 90) u127 127),Z1353⟩,⟨Z1836,Z3806,(R (R Z5732 u48 48) u112 112),Z1836⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z2320 u46 46) u61 61),(R Z4942 u90 90),(R Z7163 u74 74)⟩,⟨(R (R Z968 u67 67) u84 84),Z2685,(R Z5196 u90 90),(R (R Z968 u67 67) u84 84)⟩,⟨Z1458,Z3372,(R (R Z5457 u48 48) u112 112),Z1458⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z3863,(R (R Z5789 u48 48) u112 112),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u74 74) u75 75),(R u57 Z2512 57),(R Z5019 u124 124),(R (R Z7512 u28 28) u82 82)⟩,⟨Z1082,(R (R Z2767 u118 118) u125 125),(R (R Z5261 u48 48) u112 112),Z1082⟩,⟨Z1569,Z3546,(R (R Z5566 u48 48) u112 112),Z1569⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z4561 u48 48) u112 112),(R (R (R Z5840 u48 48) u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),Z2644,(R (R Z5074 u84 84) u90 90),Z7639⟩,⟨(R u71 Z1172 71),(R u57 Z2945 57),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u71 Z1172 71)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z3733,(R (R (R Z5691 u48 48) u112 112) u124 124),(R u98 (R u66 Z1753 66) 98)⟩,⟨Z2207,(R (R Z4806 u48 48) u112 112),(R (R (R Z6796 u28 28) u68 68) u82 82),Z2207⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2238 u75 75),Z4864,(R Z6835 u68 68)⟩,⟨(R u7 Z716 7),Z2652,(R (R (R Z5085 u84 84) u90 90) u120 120),(R Z7750 u28 28)⟩,⟨(R Z1203 u32 32),(R u121 Z2957 121),(R Z5355 u90 90),(R Z1203 u32 32)⟩,⟨(R u98 (R u66 Z1758 66) 98),Z3756,(R Z5699 u120 120),(R u98 (R u66 Z1758 66) 98)⟩⟩,⟨⟨(R u71 Z332 71),Z2277,(R (R (R Z4914 u48 48) u84 84) u112 112),(R (R (R Z7043 u28 28) u74 74) u75 75)⟩,⟨(R u1 Z828 1),Z2673,(R (R (R Z5174 u48 48) u84 84) u112 112),(R u1 Z828 1)⟩,⟨Z1372,(R (R Z3092 u58 58) u64 64),(R (R (R Z5397 u48 48) u90 90) u112 112),Z1372⟩,⟨Z1879,Z3830,(R (R Z5761 u48 48) u112 112),Z1879⟩⟩,⟨⟨Z503,(R (R Z2345 u110 110) u125 125),(R (R Z4950 u90 90) u124 124),(R Z7283 u75 75)⟩,⟨Z1023,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z5206 u90 90) u124 124),Z1023⟩,⟨(R (R Z1497 u94 94) u125 125),Z3386,(R (R Z5489 u48 48) u112 112),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u7 Z1995 7),Z3880,(R (R (R Z5800 u48 48) u112 112) u124 124),(R u7 Z1995 7)⟩⟩,⟨⟨Z628,(R (R Z2556 u81 81) u97 97),(R (R (R Z5039 u48 48) u112 112) u120 120),(R Z7564 u82 82)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),Z2830,(R (R Z5293 u48 48) u112 112),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,⟨Z1591,Z3579,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1591⟩,⟨(R u121 Z2112 121),(R Z4749 u124 124),(R (R (R Z5849 u48 48) u112 112) u127 127),(R u121 Z2112 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z2242,(R (R Z4869 u48 48) u112 112),(R Z6867 u68 68)⟩,⟨(R u71 Z745 71),Z2661,(R Z5107 u84 84),Z7778⟩,⟨Z1235,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5365 u90 90),Z1235⟩,⟨Z1823,Z3778,(R (R Z5710 u48 48) u112 112),Z1823⟩⟩,⟨⟨(R u7 Z341 7),(R Z2292 u124 124),Z4927,(R (R Z7091 u74 74) u82 82)⟩,⟨Z882,Z2678,(R (R Z5180 u84 84) u120 120),Z882⟩,⟨(R Z1391 u75 75),(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),(R Z1391 u75 75)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3837,(R (R Z5769 u48 48) u112 112),(R (R Z1919 u69 69) u97 97)⟩⟩,⟨⟨Z548,Z2438,(R (R Z4972 u48 48) u112 112),Z7479⟩,⟨Z1058,Z2732,(R Z5219 u120 120),Z1058⟩,⟨(R u62 (R u30 Z1510 30) 62),Z3445,(R (R (R Z5493 u48 48) u112 112) u127 127),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u71 Z2019 71),Z3885,(R (R Z5819 u48 48) u112 112),(R u71 Z2019 71)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z5059 u84 84),(R Z7593 u28 28)⟩,⟨(R u7 Z1143 7),(R (R Z2872 u120 120) u127 127),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u7 Z1143 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3672,(R (R Z5656 u48 48) u112 112),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z4774,(R Z5854 u120 120),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z2250,(R (R (R Z4887 u48 48) u112 112) u124 124),(R Z6880 u68 68)⟩,⟨(R u96 Z790 96),Z2665,(R (R Z5135 u84 84) u120 120),Z7828⟩,⟨(R u30 Z1305 30),(R u57 Z3021 57),(R Z5378 u90 90),(R u30 Z1305 30)⟩,⟨Z1827,Z3801,(R (R Z5718 u48 48) u112 112),Z1827⟩⟩,⟨⟨(R u71 Z370 71),Z2306,(R Z4935 u124 124),(R Z7141 u74 74)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z2682,(R (R (R Z5190 u84 84) u120 120) u124 124),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z3337,(R (R (R Z5415 u90 90) u120 120) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z1928,Z3860,(R (R (R Z5773 u48 48) u112 112) u127 127),Z1928⟩⟩,⟨⟨Z557,(R (R Z2451 u112 112) u127 127),(R (R Z5005 u48 48) u112 112),(R Z7497 u82 82)⟩,⟨Z1076,(R (R Z2744 u54 54) u61 61),(R Z5234 u127 127),Z1076⟩,⟨Z1553,Z3522,(R (R Z5552 u48 48) u112 112),Z1553⟩,⟨Z2042,Z4337,(R Z5832 u120 120),Z2042⟩⟩,⟨⟨Z663,Z2634,(R (R Z5070 u84 84) u120 120),Z7629⟩,⟨(R u71 Z1167 71),(R (R Z2900 u54 54) u64 64),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u71 Z1167 71)⟩,⟨(R u98 Z1750 98),Z3708,(R (R Z5687 u48 48) u112 112),(R u98 Z1750 98)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z4796 u90 90) u120 120),(R (R (R Z6738 u28 28) u68 68) u74 74),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2258,(R (R Z4903 u124 124) u127 127),(R (R Z6997 u28 28) u70 70)⟩,⟨(R Z806 u112 112),Z2669,(R (R (R Z5158 u48 48) u84 84) u112 112),Z7851⟩,⟨Z1358,(R u57 Z3033 57),(R (R (R Z5383 u48 48) u90 90) u112 112),Z1358⟩,⟨Z1837,Z3823,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1837⟩⟩,⟨⟨Z452,Z2334,(R Z4944 u90 90),(R Z7165 u74 74)⟩,⟨Z971,Z2686,(R Z5198 u90 90),Z971⟩,⟨Z1461,Z3373,(R (R Z5466 u48 48) u112 112),Z1461⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),Z3864,(R (R Z5796 u48 48) u112 112),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩⟩,⟨⟨(R (R Z595 u74 74) u75 75),(R u57 Z2518 57),(R Z5020 u127 127),(R Z7518 u82 82)⟩,⟨Z1088,(R (R Z2770 u118 118) u125 125),(R (R Z5270 u48 48) u112 112),Z1088⟩,⟨(R Z1574 u32 32),Z3547,(R (R Z5567 u48 48) u112 112),(R Z1574 u32 32)⟩,⟨Z2083,(R (R Z4563 u48 48) u112 112),(R (R (R Z5842 u48 48) u112 112) u127 127),Z2083⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),Z2645,(R (R Z5078 u84 84) u90 90),(R Z7693 u28 28)⟩,⟨(R u71 Z1174 71),(R u57 Z2946 57),(R (R Z5337 u90 90) u120 120),(R u71 Z1174 71)⟩,⟨(R u98 (R u66 Z1754 66) 98),Z3735,(R (R (R Z5692 u48 48) u112 112) u127 127),(R u98 (R u66 Z1754 66) 98)⟩,⟨Z2212,(R (R Z4819 u48 48) u112 112),(R (R Z6802 u68 68) u82 82),Z2212⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2239 u75 75),(R Z4865 u120 120),(R (R Z6844 u28 28) u68 68)⟩,⟨(R u7 Z719 7),Z2657,(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z7759 u28 28)⟩,⟨(R u96 Z1210 96),(R u121 Z2961 121),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u96 Z1210 96)⟩,⟨Z1799,Z3763,(R Z5700 u124 124),Z1799⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2283,(R Z4921 u90 90),(R (R Z7046 u74 74) u75 75)⟩,⟨Z875,Z2674,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),Z875⟩,⟨(R Z1388 u75 75),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z5398 u48 48) u90 90) u112 112),(R Z1388 u75 75)⟩,⟨Z1900,Z3831,Z5763,Z1900⟩⟩,⟨⟨Z514,(R (R Z2346 u110 110) u125 125),(R (R Z4951 u90 90) u127 127),(R Z7285 u75 75)⟩,⟨Z1044,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z5207 u90 90) u127 127),Z1044⟩,⟨(R (R Z1498 u94 94) u125 125),Z3388,(R (R Z5490 u48 48) u112 112),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u71 Z2013 71),Z3881,(R (R (R Z5801 u48 48) u112 112) u127 127),(R u71 Z2013 71)⟩⟩,⟨⟨Z629,Z2560,(R (R (R Z5040 u48 48) u112 112) u124 124),(R Z7566 u82 82)⟩,⟨(R u7 Z1132 7),Z2836,(R (R Z5294 u48 48) u112 112),(R u7 Z1132 7)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z3591,(R Z5578 u120 120),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 Z2115 121),(R Z4750 u127 127),(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),(R u121 Z2115 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z2244,(R (R Z4884 u48 48) u112 112),(R Z6874 u68 68)⟩,⟨(R u71 Z746 71),Z2662,(R (R (R Z5108 u48 48) u84 84) u112 112),Z7792⟩,⟨(R u57 Z1239 57),Z3018,(R (R (R Z5366 u48 48) u90 90) u112 112),(R u57 Z1239 57)⟩,⟨Z1824,Z3784,Z5712,Z1824⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2293 u112 112) u124 124),Z4929,(R Z7114 u74 74)⟩,⟨Z917,Z2679,(R (R Z5181 u84 84) u124 124),Z917⟩,⟨(R Z1392 u75 75),(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R Z1392 u75 75)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3854,(R (R Z5770 u48 48) u112 112),(R (R Z1920 u69 69) u97 97)⟩⟩,⟨⟨Z550,Z2440,(R Z4977 u124 124),Z7481⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2740 u54 54) u61 61),(R (R Z5228 u48 48) u112 112),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z3446,(R (R Z5525 u48 48) u112 112),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u71 Z2021 71),(R (R (R Z4285 u48 48) u90 90) u112 112),(R (R (R Z5820 u48 48) u112 112) u120 120),(R u71 Z2021 71)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z5066 u48 48) u84 84) u112 112),Z7625⟩,⟨(R u7 Z1149 7),(R (R Z2873 u120 120) u127 127),(R Z5300 u120 120),(R u7 Z1149 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3674,(R (R Z5665 u48 48) u112 112),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z4777 u48 48) u112 112),(R Z5855 u124 124),(R (R Z2159 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z2252,(R (R (R Z4888 u48 48) u112 112) u127 127),(R (R Z6955 u70 70) u82 82)⟩,⟨(R u96 Z796 96),Z2666,(R (R Z5136 u84 84) u124 124),Z7838⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z3022 57),(R (R Z5379 u90 90) u120 120),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1828,Z3803,Z5728,Z1828⟩⟩,⟨⟨(R (R Z386 u68 68) u70 70),(R (R Z2316 u46 46) u61 61),(R Z4938 u90 90),(R Z7154 u74 74)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2683,(R Z5193 u90 90),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1447,Z3339,(R (R Z5424 u48 48) u112 112),Z1447⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z3861,(R Z5780 u120 120),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩⟩,⟨⟨Z561,(R (R Z2452 u112 112) u127 127),Z5017,(R Z7499 u82 82)⟩,⟨Z1077,(R Z2745 u61 61),(R (R Z5251 u48 48) u112 112),Z1077⟩,⟨Z1566,Z3524,(R (R Z5559 u48 48) u112 112),Z1566⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z4393 u48 48) u112 112),(R (R Z5838 u48 48) u112 112),(R (R Z2077 u112 112) u120 120)⟩⟩,⟨⟨(R u30 Z669 30),Z2635,(R (R Z5071 u84 84) u124 124),Z7630⟩,⟨(R u71 Z1169 71),(R (R Z2904 u54 54) u64 64),(R (R Z5324 u90 90) u120 120),(R u71 Z1169 71)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z3713,(R (R Z5689 u48 48) u112 112),(R u98 (R u66 Z1751 66) 98)⟩,⟨Z2196,(R (R Z4797 u90 90) u124 124),(R (R (R Z6754 u28 28) u68 68) u75 75),Z2196⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z2262,(R Z4904 u84 84),(R Z7027 u70 70)⟩,⟨(R u1 Z814 1),Z2670,(R Z5168 u84 84),(R u1 Z814 1)⟩,⟨(R Z1363 u28 28),(R u121 Z3058 121),(R (R (R Z5390 u48 48) u90 90) u112 112),(R Z1363 u28 28)⟩,⟨Z1838,Z3827,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1838⟩⟩,⟨⟨Z453,Z2339,(R (R (R Z4945 u48 48) u90 90) u112 112),(R Z7167 u74 74)⟩,⟨Z973,Z2695,(R Z5200 u90 90),Z973⟩,⟨(R Z1473 u61 61),Z3376,(R (R Z5474 u48 48) u112 112),(R Z1473 u61 61)⟩,⟨(R u7 Z1981 7),Z3866,(R (R Z5797 u48 48) u112 112),(R u7 Z1981 7)⟩⟩,⟨⟨(R (R (R Z596 u68 68) u74 74) u75 75),(R u121 Z2535 121),(R (R Z5036 u48 48) u112 112),(R (R Z7527 u28 28) u82 82)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z2825,(R (R Z5278 u48 48) u112 112),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u96 Z1580 96),Z3564,(R (R Z5568 u48 48) u112 112),(R u96 Z1580 96)⟩,⟨(R u57 Z2086 57),Z4734,(R (R (R Z5844 u48 48) u112 112) u120 120),(R u57 Z2086 57)⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z2646,(R (R Z5080 u84 84) u90 90),Z7725⟩,⟨(R u71 Z1175 71),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5338 u90 90) u124 124),(R u71 Z1175 71)⟩,⟨(R u98 Z1755 98),Z3737,Z5693,(R u98 Z1755 98)⟩,⟨Z2220,(R (R Z4842 u48 48) u112 112),(R (R Z6808 u28 28) u68 68),Z2220⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2240 u75 75),(R Z4866 u124 124),(R Z6864 u68 68)⟩,⟨(R u7 Z725 7),Z2658,(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z7761 u28 28)⟩,⟨(R u96 Z1222 96),(R u121 Z2962 121),(R (R Z5362 u90 90) u127 127),(R u96 Z1222 96)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3775,(R Z5704 u127 127),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2289 u112 112) u124 124),Z4923,(R (R Z7072 u28 28) u74 74)⟩,⟨Z877,Z2675,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z877⟩,⟨Z1389,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5399 u48 48) u90 90) u112 112),Z1389⟩,⟨Z1905,Z3833,(R Z5765 u120 120),Z1905⟩⟩,⟨⟨Z515,Z2401,(R (R Z4959 u48 48) u112 112),(R Z7288 u75 75)⟩,⟨Z1046,Z2719,Z5208,Z1046⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3422,(R (R (R Z5491 u48 48) u112 112) u120 120),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u71 Z2016 71),Z3882,(R (R Z5817 u48 48) u112 112),(R u71 Z2016 71)⟩⟩,⟨⟨Z635,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z5041 u48 48) u112 112) u127 127),(R Z7578 u28 28)⟩,⟨(R u7 Z1135 7),Z2863,(R (R (R Z5295 u48 48) u112 112) u120 120),(R u7 Z1135 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z3610,(R Z5581 u120 120),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2121 121),(R (R (R Z4761 u48 48) u84 84) u112 112),(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),(R u121 Z2121 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z2245,(R (R Z4885 u48 48) u112 112),(R Z6876 u68 68)⟩,⟨(R u71 Z751 71),Z2663,(R (R (R Z5131 u48 48) u84 84) u112 112),Z7823⟩,⟨(R u57 Z1248 57),(R u57 Z3019 57),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u57 Z1248 57)⟩,⟨Z1825,Z3787,(R Z5714 u120 120),Z1825⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2294 u112 112) u124 124),(R (R Z4930 u48 48) u112 112),(R Z7124 u74 74)⟩,⟨Z926,Z2680,(R (R Z5184 u84 84) u120 120),Z926⟩,⟨(R Z1393 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z5405 u90 90) u120 120),(R Z1393 u75 75)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3858,(R (R (R Z5771 u48 48) u112 112) u120 120),(R (R Z1922 u69 69) u97 97)⟩⟩,⟨⟨Z551,(R (R Z2448 u112 112) u127 127),(R (R Z4995 u48 48) u112 112),Z7484⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2741 u54 54) u61 61),Z5231,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z3501,(R (R Z5535 u48 48) u112 112),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u71 Z2023 71),(R (R (R Z4287 u48 48) u90 90) u112 112),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u71 Z2023 71)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z5067 u84 84),Z7627⟩,⟨(R u71 Z1158 71),(R (R Z2876 u120 120) u127 127),(R Z5307 u120 120),(R u71 Z1158 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3677,(R (R Z5673 u48 48) u112 112),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z4792 u48 48) u90 90) u112 112),(R (R Z5860 u120 120) u124 124),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),Z2256,(R Z4899 u124 124),(R Z6978 u70 70)⟩,⟨(R u96 Z798 96),Z2667,(R (R (R Z5141 u48 48) u84 84) u112 112),Z7844⟩,⟨Z1341,(R u57 Z3029 57),(R (R Z5380 u90 90) u124 124),Z1341⟩,⟨Z1835,Z3805,(R Z5731 u127 127),Z1835⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z2318 u46 46) u61 61),(R Z4940 u90 90),(R Z7159 u74 74)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z2684,(R Z5194 u90 90),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u30 Z1449 30),Z3341,(R (R Z5447 u48 48) u112 112),(R u30 Z1449 30)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z3862,(R Z5783 u120 120),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩⟩,⟨⟨(R (R (R Z593 u68 68) u74 74) u75 75),(R u57 Z2509 57),(R Z5018 u120 120),(R Z7508 u82 82)⟩,⟨Z1079,(R (R Z2766 u118 118) u125 125),Z5254,Z1079⟩,⟨Z1568,Z3545,(R Z5563 u120 120),Z1568⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z4395 u48 48) u112 112),(R (R Z5839 u48 48) u112 112),(R (R Z2081 u112 112) u120 120)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z2640,(R (R Z5072 u84 84) u127 127),Z7632⟩,⟨(R u71 Z1171 71),(R u57 Z2939 57),(R Z5328 u90 90),(R u71 Z1171 71)⟩,⟨(R u98 Z1752 98),Z3716,(R (R (R Z5690 u48 48) u112 112) u120 120),(R u98 Z1752 98)⟩,⟨Z2202,(R (R Z4798 u90 90) u127 127),(R (R Z6783 u28 28) u68 68),Z2202⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z2270,(R (R Z4905 u84 84) u90 90),(R Z7029 u70 70)⟩,⟨(R u1 Z817 1),Z2671,(R (R (R Z5172 u48 48) u84 84) u112 112),(R u1 Z817 1)⟩,⟨(R Z1364 u28 28),(R u121 Z3059 121),(R (R Z5394 u90 90) u120 120),(R Z1364 u28 28)⟩,⟨(R u98 Z1858 98),Z3828,(R (R (R Z5737 u48 48) u112 112) u127 127),(R u98 Z1858 98)⟩⟩,⟨⟨Z456,(R (R Z2342 u110 110) u125 125),(R Z4948 u90 90),(R (R Z7192 u28 28) u75 75)⟩,⟨Z976,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z5201 u48 48) u90 90) u112 112),Z976⟩,⟨(R (R Z1495 u94 94) u125 125),Z3378,(R (R Z5481 u48 48) u112 112),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u7 Z1986 7),Z3868,(R (R Z5798 u48 48) u112 112),(R u7 Z1986 7)⟩⟩,⟨⟨Z599,(R u121 Z2538 121),(R (R Z5037 u48 48) u112 112),(R Z7559 u82 82)⟩,⟨(R (R (R Z1126 u70 70) u94 94) u118 118),Z2826,(R (R Z5285 u48 48) u112 112),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,⟨(R u96 Z1585 96),Z3572,(R (R (R Z5569 u48 48) u112 112) u120 120),(R u96 Z1585 96)⟩,⟨(R u57 Z2089 57),Z4747,(R (R (R Z5846 u48 48) u112 112) u127 127),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 Z710 7),Z2647,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z7730⟩,⟨Z1182,(R u121 Z2955 121),(R (R Z5339 u90 90) u127 127),Z1182⟩,⟨(R u98 (R u66 Z1756 66) 98),Z3738,(R Z5695 u120 120),(R u98 (R u66 Z1756 66) 98)⟩,⟨Z2236,(R (R Z4852 u48 48) u112 112),(R Z6814 u68 68),Z2236⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11991 ok11991)
