import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s43362 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 882806691967041556) (lf 90117)) (node (lf 53328528793629) (lf 1117012563415990362) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953868501719538221060) (lf 8486457137089800208438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526599) (lf 1130531060825522212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9195012228) (lf 3375485) (lf 8781650062872800903194) (lf 9195012228)) (node (lf 57727649128485) (lf 8633913981795782049820) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 1026926274868215872) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 8781280757807751200776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1243039678052057092) (lf 126453166161960) (lf 1044936280029069354) (lf 1243039678052057092)) (node (lf 909359) (lf 1026922976333217832) (lf 909359) (lf 909359)) (node (lf 53332287348821) (lf 1026937269984690260) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 7453250292487068925960) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738740763) (lf 1116994970222805003) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 8412580083304722071596) (lf 16711622839) (lf 16711622839)) (node (lf 14967062686) (lf 1130500272888872972) (lf 14967062686) (lf 14967062686)) (node (lf 3293467) (lf 7305631306099873546252) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597573) (lf 3473755) (lf 8560289130689348747284) (lf 1597573)) (node (lf 11208532131) (lf 1117018061242564708) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1053942375477149750) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 1130511270018580522) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887652997285959254020) (lf 136348502523915) (lf 972878685319921696) (lf 9887652997285959254020)) (node (lf 102816082665643) (lf 1053928081825792028) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 9150548936441364922432) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 94567060471852) (lf 8560181059691454447664) (lf 14295474325)) (node (lf 11215908654132681310224) (lf 125351037042728) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 9150611998930776129622) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 7453367386077380771848) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 1026926277485690944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575931) (lf 9150539918246993887276) (lf 4362575931) (lf 4362575931)) (node (lf 15772459235) (lf 1130525562193559572) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 828759097855049740) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 882806692101259286) (lf 4630585349)) (node (lf 15369281699) (lf 85768349745180) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 954865381221662778) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 138004682702958) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 85768349646859) (lf 7969786163542802956324) (lf 1302663)) (node (lf 26941055131661) (lf 1035913683048071196) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 963886874261880904) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 8191047997842755108872) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 981884783653765174) (lf 1071984267011932264) (lf 7896026205551422750854)) (node (lf 12416606373) (lf 126450683084840) (lf 12416606373) (lf 12416606373)) (node (lf 122610245001371) (lf 9150639029324633423974) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 8781695088973470040072) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 126452897726536) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417493144888000542) (lf 9150638997438796218412) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 128108474425509) (lf 1130493676758532122) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244337) (lf 8560181039900245147660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3482023) (lf 7969732114849716273178) (lf 73735)) (node (lf 88859811120685952419553286) (lf 7084369465202851627036) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 981886979791339578) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126029114627145898) (lf 1130531064717836382) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 3422773267) (lf 105562176487464) (lf 999900283486847014) (lf 3422773267)) (node (lf 97318390243469) (lf 1053936877918584872) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 125351037239368) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139157) (lf 954865384912748602) (lf 8781695132953935151192) (lf 14564139157)) (node (lf 101717107859607) (lf 8486322023603420708908) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 138001058430984) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7231799293808627335180) (lf 3178773) (lf 3178773))) (node (node (lf 270367) (lf 117656804655190) (lf 270367) (lf 270367)) (node (lf 13356277955) (lf 8412580088802280210486) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780391) (lf 1130496975696117792) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522881) (lf 7305631310497920057364) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 7305793440084505690132) (lf 155655)) (node (lf 10625756950164884652048) (lf 125351037239307) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369543875) (lf 963870382258569270) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 101166210785318) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 3473789) (lf 6494001599448057430048) (lf 352267)) (node (lf 10920940888539839889416) (lf 7896071240443822080028) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 16040927409) (lf 6124985639985762959368) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295408787) (lf 819749693805658123) (lf 8781623050071129653290) (lf 14295408787)) (node (lf 11745452199) (lf 954868679756480552) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 8634103163766457532500) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 7305703361494888349704) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897410068490) (lf 105562444988480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 954857684640268332) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457348696) (lf 1130525561656688652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 6272640659568023879692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8191048005539336503318) (lf 1597575)) (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8634112154473037873206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1130531061228175402) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907278172292) (lf 819740897712504843) (lf 7305793446681575456800) (lf 774704907278172292)) (node (lf 129205167038635) (lf 8412670146501176623132) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734814781461) (lf 8634058116775067467840) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 7305586267904576503816) (lf 2056439) (lf 2056439))) (node (node (lf 10256632915856606773254) (lf 837769590141796359) (lf 999906881764573252) (lf 10256632915856606773254)) (node (lf 105564995961004) (lf 981901273039798312) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905995) (lf 1117012562409160794) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105537) (lf 7453376393276635529224) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236557) (lf 1053947873035026443) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575901) (lf 8486466138791496826924) (lf 4362575901) (lf 4362575901)) (node (lf 15504007363) (lf 1130493676490096662) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 8191147079233580695564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 1044936278686892054) (lf 4630683653)) (node (lf 15369281669) (lf 6862963500321660567580) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 1026922976333332538) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535475786) (lf 1130525565414785092) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1140957193) (lf 1035913683047514123) (lf 828755801064947750) (lf 1140957193)) (node (lf 33538124898317) (lf 9150611967044938924060) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 1035944469373550664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 6493974564656153624584) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860629) (lf 1026920779927552054) (lf 8781541999571487998020) (lf 14563860629)) (node (lf 12349489316) (lf 1117018059967332392) (lf 12349489316) (lf 12349489316)) (node (lf 9224371956933029609626) (lf 138002266234954) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 136348502523976) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187618913386528) (lf 7896044233139708969014) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 127558718603428) (lf 101165405478938) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391803) (lf 8560262104693537964044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3473779) (lf 8191102050933888303130) (lf 1122439)) (node (lf 819750800901554310) (lf 8043600157037493141532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 9150566947541339553850) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 5534653800828964536328) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 9328721960) (lf 7969876236634862157862) (lf 12013707411)) (node (lf 95119165653132) (lf 100060390408232) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976631495) (lf 1035953265466703944) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 6494001586253917896712) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 981886982677020730) (lf 14564139145) (lf 14564139145)) (node (lf 135801968320663) (lf 837764093523214380) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 5903651734897633214476) (lf 3293461) (lf 3293461))) (node (node (lf 6375596059) (lf 1035945568885194763) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 954863182198407222) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130512368859136032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 828753600833699860) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 8781532965983954173972) (lf 286739)) (node (lf 12953329823) (lf 128649974775819) (lf 12953329823) (lf 12953329823)) (node (lf 15369543813) (lf 9150548930943806783542) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266394278) (lf 1130514568285077542) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 3383707) (lf 8560036935707285307424) (lf 1400971)) (node (lf 58827026571307) (lf 8486367050803601473564) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933395) (lf 8486457142587358347328) (lf 5704933395) (lf 5704933395)) (node (lf 2105577) (lf 7305577260705321746440) (lf 2105577) (lf 2105577))) (node (node (lf 10537312389) (lf 837764098019508268) (lf 999900284157935664) (lf 10537312389)) (node (lf 1450033) (lf 1026926274868150312) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 8412697199984778100822) (lf 66526426865737) (lf 66526426865737)) (node (lf 761917) (lf 882806691161735176) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 963875879145439243) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840811) (lf 1026915279751938092) (lf 3959840811) (lf 3959840811)) (node (lf 1585320401323098144) (lf 1130488178797658132) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277089) (lf 7305658327697637818380) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3490145) (lf 828752501456273430) (lf 1335443)) (node (lf 15235113123) (lf 774704900767809564) (lf 15235113123) (lf 15235113123)) (node (lf 117661100425350) (lf 7822284280641524072506) (lf 117661100425350) (lf 117661100425350)) (node (lf 13282128667113555558440) (lf 1130522265537675312) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385035) (lf 864776894657298443) (lf 6272640672762163413028) (lf 385035)) (node (lf 6862972516324592599178) (lf 8486466129995403804700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102762974726248130400632852) (lf 1053947873035288640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 8559964864919107715080) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 864791193341919286) (lf 972886383511928902) (lf 84023517546408279781031942)) (node (lf 1532083) (lf 1117009263874179112) (lf 1532083) (lf 1532083)) (node (lf 12765570287955625001034) (lf 8634112174264247173210) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227907) (lf 8781541966586139164680) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1116998270033264704) (lf 18143888187405) (lf 18143888187405)) (node (lf 532539) (lf 8486484153190006341676) (lf 532539) (lf 532539)) (node (lf 1876069) (lf 138001058545686) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 972878683977744396) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 8560172038198548529174) (lf 11074084997)) (node (lf 30239321546787) (lf 7895981168451274506268) (lf 30239321546787) (lf 30239321546787)) (node (lf 99135754527523827993837576) (lf 7896161328929044070458) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13355938164155175485482) (lf 1130525565549002822) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 1116978477548142603) (lf 7231916401692590342182) (lf 3288473609)) (node (lf 90671650296583557193433100) (lf 837764092583575592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232775720983) (lf 117654187327560) (lf 52232775720983) (lf 52232775720983)) (node (lf 974935) (lf 7453205256490795139080) (lf 974935) (lf 974935))) (node (node (lf 12416376969) (lf 1116992772206690358) (lf 8560199086184591867974) (lf 12416376969)) (node (lf 12349374612) (lf 6863008545114027376684) (lf 12349374612) (lf 12349374612)) (node (lf 6510321755) (lf 1130484879457419272) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 828743704692031500) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 116557561462868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 8486340043499488362550) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 8781695091172493295628) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3408249) (lf 7969786158045244817434) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8633895967397272535068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663117) (lf 1116994970223116346) (lf 1663117) (lf 1663117)) (node (lf 61030076833839) (lf 6493884492663606050824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 119852807553035) (lf 8560181054193896308774) (lf 14161207443)) (node (lf 3288719399) (lf 1026920777309929512) (lf 3288719399) (lf 3288719399)) (node (lf 135804116066455) (lf 1117019159478976584) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988130267224) (lf 7453232278088559411208) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 972878684649324680) (lf 1026922976333217803) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076626847213796245654) (lf 8412553061706957799468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338127) (lf 666609718516678668) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 828747003226963980) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 119853210615819) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1026920777310076982) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 1130534359092019232) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 8781397857995132813332) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 8560181044298291658772) (lf 1106053)) (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 8634058111277509328950) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 24740957921293) (lf 3506559) (lf 7305703374689027883040) (lf 24740957921293)) (node (lf 90067113590792198824411146) (lf 963856087936204828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 963875879816708160) (lf 14295916739) (lf 14295916739)) (node (lf 140753462165680) (lf 8559955857719852957704) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14295408773) (lf 94567328710700) (lf 7453367408067613327408) (lf 14295408773)) (node (lf 26941055115281) (lf 116553870278696) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564384981) (lf 1053959967663194198) (lf 14564384981) (lf 14564384981)) (node (lf 2105565) (lf 999900281473581064) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 981890281211904064) (lf 120409073868947) (lf 120409073868947)) (node (lf 137451504287914) (lf 8043735273822407524396) (lf 137451504287914) (lf 137451504287914)) (node (lf 7181492323) (lf 1130496974890811412) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 8781397853597086302220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7305658333195195957270) (lf 1089541)) (node (lf 55528357437477) (lf 85766739132444) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575395639430) (lf 8412580091001303466042) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016101) (lf 1130534360165761072) (lf 16712016101) (lf 16712016101))) (node (node (lf 647215) (lf 963856091224653852) (lf 7969741127546529169444) (lf 647215)) (node (lf 8633913991695749628042) (lf 8486484144393913319452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 9150611986836148224064) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 6493947543058389352456) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 954863185889493046) (lf 1044946176573243466) (lf 14429708439)) (node (lf 12282388643) (lf 119853210615848) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 1117019159478976608) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293443) (lf 8781559980984648679432) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 119855827861576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532511) (lf 1053936877919010860) (lf 532511) (lf 532511)) (node (lf 107598678076773038304280612) (lf 1130525562327777302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506477) (lf 8560172032700990390284) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 8781695096670051434518) (lf 11074183301)) (node (lf 30239724199971) (lf 8486276978811053899804) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 9150539925943575281722) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 1130531063375659082) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 100064886702120) (lf 882806693175001126) (lf 1812111379)) (node (lf 90673421238059478307602444) (lf 963864884028997672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215151126) (lf 1117010363385823304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 6493992579054663139336) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 864793392365174842) (lf 8781695123058330501190) (lf 12416458901)) (node (lf 3691307031) (lf 7896026213243641315372) (lf 3691307031) (lf 3691307031)) (node (lf 6510321693) (lf 1130493675550572552) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489035404) (lf 1117009264881107028) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 65427989127207) (lf 1130531060154433562) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408193) (lf 8559964871516177481748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 1044936278955327514) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 7822257242551085383708) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810573) (lf 954868679756546112) (lf 1810573) (lf 1810573)) (node (lf 13503516619794991923246) (lf 7453115184498247565320) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 125353386082344) (lf 8560289140584953397286) (lf 1220629)) (node (lf 385067) (lf 864793387331960872) (lf 385067) (lf 385067)) (node (lf 9076770979996205891734) (lf 9150548947436481200212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 8781397851398063046664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 32437673631771) (lf 1053944574500093959) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515703) (lf 7822284272944942678060) (lf 1515703) (lf 1515703)) (node (lf 6376054863) (lf 1130491476795719692) (lf 6376054863) (lf 6376054863)) (node (lf 3162395) (lf 8559982881516640485388) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 1035947770123173978) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 7896161326730020814902) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 138001058660388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457353) (lf 828759098391920660) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 891813891221798932) (lf 155653)) (node (lf 53330676293661) (lf 1117012562409111563) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 8634031089679745056822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526567) (lf 1130534359360454692) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 3391869) (lf 6125057710773940551712) (lf 1138699)) (node (lf 57727112224777) (lf 9150422815860589019164) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1035933474257174592) (lf 6375989319) (lf 6375989319)) (node (lf 131407344877742) (lf 5534689829625983565832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1243039678521843716) (lf 128652189450280) (lf 1071957877793341482) (lf 1243039678521843716)) (node (lf 11879702699) (lf 1053944574500093992) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 1035944469373648980) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531562716496056) (lf 8191120055436793167880) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85231410240267290920763402) (lf 1116994971498381370) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581241) (lf 8486367059599694495788) (lf 1581241) (lf 1581241)) (node (lf 14967029918) (lf 138001058463756) (lf 14967029918) (lf 14967029918)) (node (lf 3375389) (lf 8781370831999322030092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138823) (lf 3490139) (lf 8781695095570539806740) (lf 1138823)) (node (lf 11476967587) (lf 1053968763756265483) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1116992771199860790) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 1130512369530224682) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10537246853) (lf 85770966990876) (lf 999900283084193824) (lf 10537246853)) (node (lf 129204361732267) (lf 1116978477548503068) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 981890278326222912) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 6272568599774962565128) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 94564442800139) (lf 8560262124484747264048) (lf 14295408773)) (node (lf 11879702701) (lf 126450682888232) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189259) (lf 8634112172065223917654) (lf 52233044189259) (lf 52233044189259)) (node (lf 210014640652382) (lf 7969876220142187741192) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043618172539877081226) (lf 1035933476472012864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124077) (lf 8043744281021662281772) (lf 4094124077) (lf 4094124077)) (node (lf 15369789635) (lf 1130534358286712852) (lf 15369789635) (lf 15369789635)) (node (lf 3424553) (lf 7231916387398939181068) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 891813891356016662) (lf 1409392645)) (node (lf 11611185285) (lf 1035913683047612444) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 963872580610621498) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801099) (lf 1130512371275055172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433735) (lf 85771235885084) (lf 8560081973902582349860) (lf 1433735)) (node (lf 59926672416811) (lf 1053928081825988636) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217476) (lf 981901273039798344) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 6051252706886319079432) (lf 958549) (lf 958549))) (node (node (lf 10805764245) (lf 100064618610742) (lf 7453376426261984362564) (lf 10805764245)) (node (lf 12416606357) (lf 128649974775848) (lf 12416606357) (lf 12416606357)) (node (lf 120410684874907) (lf 137997837049864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 126450682888203) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130494776270176282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260721) (lf 8781541968785162420236) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3359091) (lf 6272640667264605274138) (lf 188423)) (node (lf 88859811120685952352403462) (lf 819740898920677404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 8412697184591615311930) (lf 14698504387) (lf 14698504387)) (node (lf 9224444022773874507946) (lf 1130534363252768862) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5570256915) (lf 105557411561483) (lf 1044936279760633894) (lf 5570256915)) (node (lf 792728653582860428) (lf 1116987273641295912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881943) (lf 126450683084872) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 8191093033839028895752) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458889) (lf 963872580610506763) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669479) (lf 8633895976193365557292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810645) (lf 1130511267736879112) (lf 1810645) (lf 1810645)) (node (lf 3195157) (lf 7305586270103599759372) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 117657073090646) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8486367065097252634678) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1130500274231050272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 8560009907512451268628) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 7453367392674450538516) (lf 155659)) (node (lf 10625756967207516225552) (lf 126452897726560) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182403) (lf 8412679167994082541622) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 138001058676774) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 3506557) (lf 828753601639006240) (lf 614411)) (node (lf 10920940892388331929608) (lf 8043645193033766928412) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5839167571) (lf 8043735284817523802176) (lf 5839167571) (lf 5839167571)) (node (lf 2105583) (lf 6493920521460625080328) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 819749699509993516) (lf 882806693846089776) (lf 10537312403)) (node (lf 16040452267) (lf 963875879145439272) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 9150611997831264501844) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 7453277314084833198088) (lf 2056379) (lf 2056379))) (node (node (lf 87421711769747) (lf 954868679756480523) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 963864884029227052) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 1130531059214909452) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 6494001588452941152268) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3375457) (lf 7231844335302459260950) (lf 1204363)) (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 9150620988537844842550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 1130534359763107882) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253969) (lf 819740903416971292) (lf 8560172043696106668064) (lf 253969)) (node (lf 102816082649251) (lf 8486457122796149047324) (lf 102816082649251) (lf 102816082649251)) (node (lf 51133264076869) (lf 9150566950839874437184) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 837769590141796363) (lf 1044942878038360132) (lf 10256777031044682629126)) (node (lf 1466419) (lf 116554675683368) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 8486529214475047567450) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 7969885227341442498568) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477275) (lf 1053947875249963072) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094009373) (lf 9150548925446248644652) (lf 4094009373) (lf 4094009373)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 8560081960708442816524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 1026915284114751620) (lf 7084324429206577840156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 1035930175722291258) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475754) (lf 1130531062973005892) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 2214731789) (lf 1053928081825431563) (lf 7305676356389798494246) (lf 2214731789)) (node (lf 59926403964941) (lf 8634112140179386712092) (lf 59926403964941) (lf 59926403964941)) (node (lf 990910679573102740) (lf 1053958868151468104) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147479) (lf 828750301493461000) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764233) (lf 1035927978913873974) (lf 8560262135479863541828) (lf 10805764233)) (node (lf 12349489300) (lf 1053968763756265512) (lf 12349489300) (lf 12349489300)) (node (lf 9224362949183415074970) (lf 138003608412254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 136348770959432) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 8043618185729653817398) (lf 106115288670369) (lf 106115288670369)) (node (lf 1044961022799544484) (lf 138001058578458) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522875) (lf 8781623033578455236620) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3506547) (lf 828755800259641370) (lf 1237127)) (node (lf 1035923583015338118) (lf 819740900531290140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 1026922976333529146) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 116557292929064) (lf 8560172046994641551398) (lf 14161191059)) (node (lf 96768634421388) (lf 954863182198259752) (lf 96768634421388) (lf 96768634421388)) (node (lf 118211661586583) (lf 1053967664244621384) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 828753600028393480) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 828750302433935496) (lf 102261024309255) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 828762948696850582) (lf 7822257251347178405932) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 6125012663782550487052) (lf 3326229) (lf 3326229))) (node (node (lf 253975) (lf 1117010364392734806) (lf 253975) (lf 253975)) (node (lf 14161600707) (lf 963870381587365942) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 1130514567882424352) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 7453376399873705295892) (lf 548883)) (node (lf 12953329821) (lf 136348502524000) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182341) (lf 981884780768084022) (lf 125908377182341) (lf 125908377182341)) (node (lf 8781695141208057757862) (lf 1130522264866586662) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 3408255) (lf 6494019613846566944800) (lf 1663115)) (node (lf 58827831877675) (lf 8633941003393546321948) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 8634031095177303195712) (lf 6107619411) (lf 6107619411)) (node (lf 17248886961) (lf 7453151213295266594824) (lf 17248886961) (lf 17248886961))) (node (node (lf 1286293) (lf 864785690750451723) (lf 1044936280431722544) (lf 1286293)) (node (lf 26941189365801) (lf 1035933474257109032) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 8486484176279750525014) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711431637323710524) (lf 891813890416492552) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120409073885339) (lf 981890277923356679) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840795) (lf 1035922479140896812) (lf 3959840795) (lf 3959840795)) (node (lf 1859683) (lf 1130491477332590612) (lf 1859683) (lf 1859683)) (node (lf 3391779) (lf 7453232280287582666764) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7305649325995941199894) (lf 1597587)) (node (lf 8338730055520019054755) (lf 819740897712603164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 7896071256936496496698) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257893) (lf 1130525564072607792) (lf 15638257893) (lf 15638257893))) (node (node (lf 647179) (lf 85771235688476) (lf 6494001601647080685604) (lf 647179)) (node (lf 8633859947400709554314) (lf 9150548916650155622428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726246480931749908) (lf 1116998268757999680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 5903651732698609958920) (lf 2056403) (lf 2056403))) (node (node (lf 12282159251) (lf 100064618414134) (lf 999907981276201030) (lf 12282159251)) (node (lf 1466531) (lf 1035945568885194792) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625000986) (lf 9150621008329054142554) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477269) (lf 116557292929096) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362526767) (lf 8634058105779951190060) (lf 4362526767) (lf 4362526767)) (node (lf 59930162520133) (lf 1130511268676403222) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391789) (lf 1044936278015803404) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 7969885235038023893014) (lf 13221568645)) (node (lf 56627600613411) (lf 8043555121041219354652) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101532535098123534344) (lf 954865382027067450) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 131407411962059) (lf 1130531063107223622) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 1116978478823964700) (lf 7305703377987562766374) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 864785690750451752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1026938369496236104) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 7969714090555602108424) (lf 974903) (lf 974903))) (node (node (lf 14563860617) (lf 1116992771199516683) (lf 8191327255104513048646) (lf 14563860617)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1130485978969063432) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 1026937269984591883) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140750441873584) (lf 8633913996089433210934) (lf 140750441873584) (lf 140750441873584)) (node (lf 57731273482279) (lf 1130522264061280282) (lf 57731273482279) (lf 57731273482279)) (node (lf 3309887) (lf 828744804740546580) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40134925950981) (lf 3424633) (lf 891813891624452122) (lf 40134925950981)) (node (lf 26940786663461) (lf 9150404801462079504412) (lf 26940786663461) (lf 26940786663461)) (node (lf 13624713357) (lf 8634103149472806371386) (lf 13624713357) (lf 13624713357)) (node (lf 7449960527) (lf 828739306377019400) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 119856096297000) (lf 8560199068592405823526) (lf 12013756563)) (node (lf 401455) (lf 1035927976698888232) (lf 401455) (lf 401455)) (node (lf 9076798002144061571270) (lf 1117021358502264904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956300009) (lf 7969741112153366380552) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 972878685320429704) (lf 1026922978950807610) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1107986675685179542) (lf 8633913990591875072044) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510338079) (lf 1130484879725854732) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 7305604284502109274124) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 119856096346202) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1035927976699035702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 1130494776941264932) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 7231889370199221420052) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 8781541973183208931348) (lf 1138821)) (node (lf 2885984291) (lf 1035953265466703883) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 9150566945342316298294) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908841) (lf 1130500274902138922) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 85770966892555) (lf 8560081971703559094304) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 85768350007324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 8412679173491640680512) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 8781316786604770230280) (lf 974947) (lf 974947))) (node (node (lf 1745045) (lf 954857684640038923) (lf 7969876242132420296752) (lf 1745045)) (node (lf 91880723694654925561987088) (lf 117653516124200) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711885015) (lf 1117010363385905238) (lf 16711885015) (lf 16711885015)) (node (lf 17181917404) (lf 1044936277747367944) (lf 17181917404) (lf 17181917404))) (node (node (lf 6862900449933387776138) (lf 105562176749632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 137451504287898) (lf 954857685445673004) (lf 137451504287898) (lf 137451504287898)) (node (lf 6913024067) (lf 1130500273425743892) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3424613) (lf 8560036930209727168534) (lf 872488965)) (node (lf 10773096719422698307588) (lf 954848888546983964) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933166964805) (lf 8486367067296275890234) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 138002266783818) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81605370723245044590002182) (lf 981870489734168604) (lf 8560036937906308562980) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 8634058096983858167836) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 8634112159970596012096) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 963870384875814966) (lf 999917876880851032) (lf 14429905047)) (node (lf 12282388627) (lf 1035947767908483112) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350171) (lf 1117021358502264928) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 119856096297032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3959873583) (lf 1116987273641721900) (lf 3959873583) (lf 3959873583)) (node (lf 107598678058756990325784612) (lf 1130531059885998102) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522861) (lf 7453376395475658784780) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 828750302701420570) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 8633850931400998748188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 8043744288718243676218) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126030764498763978) (lf 1130534361910591562) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1812127763) (lf 102263641554984) (lf 891813892429758502) (lf 1812127763)) (node (lf 97318390292645) (lf 981879282806915112) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 119853210615880) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 828752500516749320) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942549) (lf 102263641669690) (lf 8191327257303536304202) (lf 14563942549)) (node (lf 11437512780695877238806) (lf 8043600165833586163756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 1130494775062216712) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 7896071254737473241142) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1130534358689366042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 828747003763834900) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 7969885237237047148570) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 8043618171436002656284) (lf 57727649128487) (lf 57727649128487)) (node (lf 120959836651660) (lf 963875879145504832) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943847) (lf 7969624018563054534664) (lf 16040943847) (lf 16040943847))) (node (node (lf 46731190509587) (lf 125351036780555) (lf 7969786166841337839658) (lf 46731190509587)) (node (lf 7449468971) (lf 102259413696552) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 981901273442500692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 6494019600652427411464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 32437539397651) (lf 1053944576446644282) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 7896071249239915102252) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 1130493675819008012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 8781343810401557757964) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 1035947767908483083) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 8043735279319965663286) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 1130512369127571492) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490121) (lf 7231916391796985692180) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 972878684514615316) (lf 286725)) (node (lf 53330676293649) (lf 1117012563684425818) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940565910645915652) (lf 9150539923744552026166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008828350631) (lf 1130496976098770982) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 3416479) (lf 6493992592248802672672) (lf 106507)) (node (lf 57727649128457) (lf 864776895194464284) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1053947873035092032) (lf 7449731143) (lf 7449731143)) (node (lf 17248936169) (lf 5682263782215928414216) (lf 17248936169) (lf 17248936169))) (node (node (lf 10537312403) (lf 136348502523944) (lf 8781541985277836836906) (lf 10537312403)) (node (lf 11879702695) (lf 1116994970222805032) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 1053958868151566420) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058409375531192) (lf 828759097586614280) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85232590831888008332066826) (lf 105562176553024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 8633941012189639344172) (lf 16711688377) (lf 16711688377)) (node (lf 122610177982622) (lf 1130512367516958732) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391773) (lf 6493992581253686394892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3539291) (lf 7231817313704694988822) (lf 1204359)) (node (lf 12013838499) (lf 1053968765970890854) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 8634103147273783115830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 1130514568553513002) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11610988677) (lf 85771235426332) (lf 1044936279357980704) (lf 11610988677)) (node (lf 102815948431523) (lf 8043735265026314502172) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 8412697187890150195264) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 828744803935240200) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 891820490707484740) (lf 1237015)) (node (lf 12953460911) (lf 128649974579240) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189211) (lf 1035947767908532314) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105593) (lf 8191237149027105013768) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 1035933474257109003) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 963864884700430380) (lf 4094124061) (lf 4094124061)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 7305703363693911605260) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 972878684648833046) (lf 2483134469)) (node (lf 15369347237) (lf 1116978477548240924) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 981886979388538938) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 1130514570298343492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 1044936279626416164) (lf 1433759)) (node (lf 24741897609229) (lf 1116978477548699676) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217428) (lf 116554675683400) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 6125039683181291503624) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 100062001020939) (lf 7969885260326791331908) (lf 10134659209)) (node (lf 12013838485) (lf 136347495694376) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675210) (lf 137999447662624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 126453166161992) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575921) (lf 837769591081353270) (lf 4362575921) (lf 4362575921)) (node (lf 128108474179749) (lf 1130496975293464602) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 7969903243938975268876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3391859) (lf 828753601236353050) (lf 319495)) (node (lf 127005338427555) (lf 7822239228152575868956) (lf 127005338427555) (lf 127005338427555)) (node (lf 15772246211) (lf 8486484160886587736122) (lf 15772246211) (lf 15772246211)) (node (lf 7315742821) (lf 1130534363923857512) (lf 7315742821) (lf 7315742821))) (node (node (lf 10134659219) (lf 105562444922920) (lf 1071957877524906022) (lf 10134659219)) (node (lf 96768634470564) (lf 837769590141796392) (lf 96768634470564) (lf 96768634470564)) (node (lf 135804250415303) (lf 128649974775880) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8560027915313891016712) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942537) (lf 963872584167505978) (lf 14563942537) (lf 14563942537)) (node (lf 135802102669463) (lf 9150404810258172526636) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 8559964867118130970636) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 1026938369496236043) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8633941017687197483062) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 138001058627616) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178821) (lf 6272640663966070390804) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 7969876226739257507860) (lf 286731)) (node (lf 10805829789) (lf 126450683084811) (lf 10805829789) (lf 10805829789)) (node (lf 15369674949) (lf 8486466144289054965814) (lf 15369674949) (lf 15369674949)) (node (lf 135805189808295) (lf 1130511269750145062) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 3539325) (lf 7231871362397781671968) (lf 1155211)) (node (lf 10920940892388331913224) (lf 864776896805077020) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107603027) (lf 954868680561950784) (lf 6107603027) (lf 6107603027)) (node (lf 17248936113) (lf 828743704423596040) (lf 17248936113) (lf 17248936113))) (node (node (lf 117108525670547) (lf 837764092583575559) (lf 891813893100847152) (lf 117108525670547)) (node (lf 16040452263) (lf 981890277923356712) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 9150621005030519259220) (lf 53332287332425) (lf 53332287332425)) (node (lf 893021) (lf 7969786148149640167432) (lf 893021) (lf 893021))) (node (node (lf 102815008792731) (lf 954868683447631936) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124075) (lf 981879282807144492) (lf 4094124075) (lf 4094124075)) (node (lf 1585320401457348640) (lf 1130534357749841932) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3408225) (lf 7305631311597431685142) (lf 1335435)) (node (lf 15235080355) (lf 1117021359509012586) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 9150639002936354357302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139051561) (lf 1130512369932877872) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385041) (lf 837755296490422283) (lf 7969885240535582031904) (lf 385041)) (node (lf 129205167055019) (lf 8634031075386093895708) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972254741) (lf 1026926274868412480) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7969669054559328321544) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 837769595577647158) (lf 1071964475802632260) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 8634103167064992415834) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 8191246156226359771144) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1116998269764829248) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362559543) (lf 981879283209945132) (lf 4362559543) (lf 4362559543)) (node (lf 15772442819) (lf 1130496975025029142) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 891813890684928012) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 1368103) (lf 774704902646890524) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1053944574500208698) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535279146) (lf 1130534361507938372) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288473613) (lf 1053928084040663068) (lf 8781415882289246978086) (lf 3288473613)) (node (lf 26941055082509) (lf 9150620974244193681436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1117009263874179144) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 7231844327605877866504) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458903) (lf 1035927979182309430) (lf 8781695121958818873412) (lf 12416458903)) (node (lf 101167016476820) (lf 1117019159478976552) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956382669815962) (lf 138004682154094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 963886877550231636) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695649) (lf 837769592691966006) (lf 141300197695649) (lf 141300197695649)) (node (lf 125909249589412) (lf 1130511268944838682) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162431) (lf 8560289126291302236172) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3252619) (lf 7969759136447480545306) (lf 1368199)) (node (lf 1035927981061849222) (lf 8412535038512355262492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663173) (lf 1035930175722487866) (lf 1663173) (lf 1663173)) (node (lf 7449960551) (lf 5903588682303826657288) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 116553870016523) (lf 8781532975879558823974) (lf 10403111059)) (node (lf 1433647) (lf 981884780365135912) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 1117018059967332424) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583272) (lf 7231871349203642138632) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 972865490509791368) (lf 102261024309259) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107986675685277862) (lf 8043618180232095678508) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510338139) (lf 1130531058946473992) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1117010364661170262) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 981884780365283382) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118569510) (lf 1130525562998865952) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162439) (lf 7305658332095684329492) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 7969885233938512265236) (lf 548899)) (node (lf 105563922088092) (lf 136347495694347) (lf 105563922088092) (lf 105563922088092)) (node (lf 1026937276495052932) (lf 8412697182392592056374) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076843046387410583718) (lf 1130525563401519142) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3441023) (lf 7305676353091263610912) (lf 1155085)) (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430150867) (lf 9150539929242110165056) (lf 14430150867) (lf 14430150867)) (node (lf 1908913) (lf 7969660047360073564168) (lf 1908913) (lf 1908913))) (node (node (lf 14295474325) (lf 864785695783780396) (lf 1071957878195994672) (lf 14295474325)) (node (lf 35737416622121) (lf 1053947873035026472) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900407449987498056) (lf 8634058128869695373398) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105595) (lf 909828288926007304) (lf 2105595) (lf 2105595))) (node (node (lf 120407194820755) (lf 981890280943468608) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959775259) (lf 1053936877918814252) (lf 3959775259) (lf 3959775259)) (node (lf 6913040483) (lf 1130493676355878932) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 8191102043237306908684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3539297) (lf 828753600967917590) (lf 1597603)) (node (lf 1351717) (lf 837755296490520604) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8043645209526441345082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835916005) (lf 1130531061630828592) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385055) (lf 954848891969896476) (lf 828753601907441700) (lf 385055)) (node (lf 8633913991695816810634) (lf 981870487116922908) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 102762974726248130400518164) (lf 8486529200181396406336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 6125012661583527231496) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 100064886849590) (lf 1044943977549987910) (lf 14429642899)) (node (lf 1466515) (lf 1053959967663112232) (lf 1466515) (lf 1466515)) (node (lf 12765570287955624935450) (lf 9150639022727563657306) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260675) (lf 8191264170624869285896) (lf 3260675) (lf 3260675))) (node (node (lf 51129505521677) (lf 117656804573256) (lf 51129505521677) (lf 51129505521677)) (node (lf 532535) (lf 9150566939844758159404) (lf 532535) (lf 532535)) (node (lf 57731139018789) (lf 1130512368188047382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 1071957875780075532) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 8560181045397803286550) (lf 10000375941)) (node (lf 30239724216359) (lf 774704904257503260) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098123517960) (lf 8412670162993851039802) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131407411962027) (lf 1130534361642156102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 94567328481320) (lf 7969786164642314584102) (lf 1204243)) (node (lf 90673421238059478307651596) (lf 94562832187432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641372183) (lf 1035945568885194824) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8560009900915381501960) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 1116992772475125814) (lf 8560262136579375169606) (lf 14564139159)) (node (lf 3691405351) (lf 819749695013699628) (lf 3691405351) (lf 3691405351)) (node (lf 6241869853) (lf 1130488177992351752) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084556) (lf 1035944471588290644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140750441873568) (lf 9150422830154240180278) (lf 140750441873568) (lf 140750441873568)) (node (lf 61029942616135) (lf 999883787524096026) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 7231799298206673846292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 909828290133966874) (lf 40134926016521)) (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810629) (lf 8634112156672061128762) (lf 1810629) (lf 1810629)) (node (lf 7449927759) (lf 7231754255613330292744) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 9060483112) (lf 8191327237512327004198) (lf 14161240211)) (node (lf 7449485359) (lf 1053942375476805672) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 8043744303011894837332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 8191102041038283653128) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320413320) (lf 1035930175722176523) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1107986125593821334) (lf 9150422824656682041388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087639) (lf 1130485979237498892) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 7969687071156861091852) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1026940570868416602) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1053942375476953142) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 1130496975964553252) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293511) (lf 7969759133148945661972) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8560199058696801173524) (lf 1204357)) (node (lf 2886000675) (lf 1035953267949748324) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 1026920777310273590) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 101166479220778) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887580933094851559428) (lf 9060024331) (lf 882806692772347936) (lf 9887580933094851559428)) (node (lf 90068884532267570048622602) (lf 1026906483658915868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 8486466149786613104704) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 5682272789415183171592) (lf 974931) (lf 974931))) (node (node (lf 10537312389) (lf 981879285827190828) (lf 8560172052492199690288) (lf 10537312389)) (node (lf 11215841098488869093392) (lf 119852807815208) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885013) (lf 8486529212276024311894) (lf 16711885013) (lf 16711885013)) (node (lf 974959) (lf 1071957875511640072) (lf 974959) (lf 974959))) (node (node (lf 8043492070650799079562) (lf 105559559241739) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 137451504222362) (lf 8486457131592242069548) (lf 137451504222362) (lf 137451504222362)) (node (lf 6913024035) (lf 1130512368053829652) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 7305676342096147333132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 7231916392896497319958) (lf 1409359877)) (node (lf 11611185315) (lf 963856087935942684) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 8633941019886220738618) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 138003608961118) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 981870486713761803) (lf 7969759141945038684196) (lf 1302667)) (node (lf 26941055131685) (lf 9150566931048665137180) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 9150620994035402981440) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126035161941164210) (lf 7305604282303086018568) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118209782145171) (lf 963870385144250422) (lf 1044953873154637912) (lf 118209782145171)) (node (lf 12550824099) (lf 1117012562409111592) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 9150621013826612281444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 8560262102494514708488) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 9060483144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 483383) (lf 9150611975841031946284) (lf 483383) (lf 483383)) (node (lf 107598678076771388835266596) (lf 1130534358420930582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 7969885229540465754124) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 7305631313796454940698) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 9150359765465805717532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 963872581281824826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126030764498763946) (lf 1130525566756962392) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 3422740499) (lf 102258474024971) (lf 909828290939273254) (lf 3422740499)) (node (lf 97318390292621) (lf 1026915279751708712) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 1026940568519524424) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 7305649318299359805448) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416360585) (lf 102263910105146) (lf 8560262138778398425162) (lf 12416360585)) (node (lf 101717107957927) (lf 819749696624312364) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 1130496974085505032) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 8559955859918876213260) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 981902375571374166) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1130493677161185312) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473729) (lf 7231817312605183361044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 8191246166121964421146) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 837755299040804892) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 981890277923422272) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 8190984947447971807240) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243008891726479364) (lf 125353654517800) (lf 882806693443436586) (lf 1243008891726479364)) (node (lf 385063) (lf 981886979388424232) (lf 385063) (lf 385063)) (node (lf 9076798001593970114710) (lf 8486484175180238897236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 828755799051681800) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50029725442067) (lf 1053944574500093963) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526455) (lf 8043645201829859950636) (lf 12953526455) (lf 12953526455)) (node (lf 14967062742) (lf 1130494775330652172) (lf 14967062742) (lf 14967062742)) (node (lf 3244315) (lf 6125039685380314759180) (lf 3244315) (lf 3244315))) (node (node (lf 999887088878043286) (lf 1053962166686400523) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 46734143692805) (lf 954863183003811894) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805324288167) (lf 1130514568150859812) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162443) (lf 7305703368091958116372) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 1044936278552674324) (lf 548869)) (node (lf 10625612834976808796176) (lf 125353386082400) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295802051) (lf 8043744286519220420662) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 1130500274633703462) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 3441021) (lf 7305649331493499338784) (lf 221195)) (node (lf 10920940892388331929636) (lf 7822284264148849655836) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 1116998268757803072) (lf 7449862223) (lf 7449862223)) (node (lf 1958121) (lf 5903624711100845686792) (lf 1958121) (lf 1958121))) (node (node (lf 1220755) (lf 136348770959400) (lf 8191327239711350259754) (lf 1220755)) (node (lf 16040468655) (lf 105557948629032) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348809) (lf 1117009263874277460) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 7231916385199915925512) (lf 2056427) (lf 2056427))) (node (node (lf 85232590957989897477251082) (lf 105557948629003) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2039993) (lf 9150449846254446313516) (lf 2039993) (lf 2039993)) (node (lf 53332690018337) (lf 1130514566540247052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 7969732107153134878732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3211615) (lf 7305604289999667413014) (lf 1335431)) (node (lf 15235063971) (lf 1117019160485757030) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 9150611981338590085174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 1130525563669954602) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11611119757) (lf 774704900767711243) (lf 1071957877122252832) (lf 11611119757)) (node (lf 129204227498147) (lf 954848889352650780) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 8486484164185122619456) (lf 1744981) (lf 1744981)) (node (lf 13651122103079349665842) (lf 7231799291609604079624) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 47832446984211) (lf 1116987274916986924) (lf 972885284000301124) (lf 47832446984211)) (node (lf 12953460909) (lf 136347495497768) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 1053962166686449754) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 8781532959386884407304) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236565) (lf 1035933476740448320) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575917) (lf 8412679162496524402732) (lf 4362575917) (lf 4362575917)) (node (lf 15772475619) (lf 1130491477466808342) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 7969786150348663422988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 999900282413105174) (lf 4630618117)) (node (lf 125905692565637) (lf 6715389547731715719196) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 102261024423994) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830516477995) (lf 1130522266879852612) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95668115947654) (lf 1035913685262712860) (lf 7969885242734605287460) (lf 95668115947654)) (node (lf 59926403964965) (lf 8486529180390187106332) (lf 59926403964965) (lf 59926403964965)) (node (lf 972894631594852500) (lf 1026937269984591944) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991351) (lf 6272613635771236352008) (lf 991351) (lf 991351))) (node (node (lf 12416376981) (lf 100064887046198) (lf 8560181070686570725444) (lf 12416376981)) (node (lf 12416491669) (lf 1035953265466703912) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956933029675162) (lf 138000118751274) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 5903624713299868942348) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 128652189450312) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362477601) (lf 7822257256844736544822) (lf 4362477601) (lf 4362477601)) (node (lf 127558718603460) (lf 1130500273828397082) (lf 127558718603460) (lf 127558718603460)) (node (lf 3359031) (lf 8191327223218675843084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3424627) (lf 7305658335394219212826) (lf 581639)) (node (lf 127005875298467) (lf 7896026204447548293148) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772377291) (lf 8634058113476532584506) (lf 15772377291) (lf 15772377291)) (node (lf 7315742765) (lf 5460866824533992112136) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403094675) (lf 9060286504) (lf 7305793449980110340134) (lf 10403094675)) (node (lf 96768634470540) (lf 864791188308672552) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311441649815) (lf 136347495694408) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028512710705334) (lf 6272640657369000624136) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14564139169) (lf 981886979388424203) (lf 14564139169) (lf 14564139169)) (node (lf 100617327796375) (lf 7084387488397454164012) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810589) (lf 1130514566271811592) (lf 1810589) (lf 1810589)) (node (lf 3277077) (lf 8781325796003048243212) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 1035945571099918422) (lf 253979) (lf 253979)) (node (lf 15235326147) (lf 9150449851752004452406) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1130511269347491872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 6494001592850987663380) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 8560172037099036901396) (lf 548875)) (node (lf 106113677910173) (lf 128651921014880) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295801989) (lf 8634040096878999814198) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266394310) (lf 1130512369261789222) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 3359103) (lf 7305658338692754096160) (lf 1269899)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 8412670166292385923136) (lf 5704933443) (lf 5704933443)) (node (lf 1958065) (lf 7231790284410349322248) (lf 1958065) (lf 1958065))) (node (node (lf 14295408787) (lf 837764092583575563) (lf 972878686393663536) (lf 14295408787)) (node (lf 1071953480082866342) (lf 105559559241768) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526963769429) (lf 9150639019429028773972) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 8560081958509419560968) (lf 892989) (lf 892989))) (node (node (lf 102814874558611) (lf 963875882433953856) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124059) (lf 94564443029548) (lf 4094124059) (lf 4094124059)) (node (lf 1585320401457315872) (lf 1130485979774369812) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 7231871351402665394188) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3440993) (lf 8560009908611962896406) (lf 1597579)) (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 864793387868880954) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500509225) (lf 1130514568956166192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 837755301926486044) (lf 8560181050895361425440) (lf 647185)) (node (lf 129205167022243) (lf 9150539909450900865052) (lf 129205167022243) (lf 129205167022243)) (node (lf 102762974726248130400632900) (lf 1035933474257371200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 8191029983444245594120) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965446) (lf 864791188308672523) (lf 909835988728627270) (lf 10256777044239291965446)) (node (lf 1499315) (lf 1035944469373550632) (lf 1499315) (lf 1499315)) (node (lf 50033349713947) (lf 9150612001129799385178) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 8560181037701221892104) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 1116998268757737483) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362559535) (lf 8412697176895033917484) (lf 4362559535) (lf 4362559535)) (node (lf 15772442787) (lf 1130500273559961622) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 909828289194442764) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 7969876227838769135638) (lf 10000343173)) (node (lf 25841275035683) (lf 7822194192156302082076) (lf 25841275035683) (lf 25841275035683)) (node (lf 12101532535098123534404) (lf 1116994970222919738) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13355929156955920744490) (lf 1130514570432561222) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 2214731785) (lf 1116978478555529244) (lf 828759099599880230) (lf 2214731785)) (node (lf 59926672416805) (lf 9150638988642703196188) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232775721031) (lf 981902372551442504) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 7305631303900850290696) (lf 974951) (lf 974951))) (node (node (lf 14563942551) (lf 1053942377691824182) (lf 7969903275824812474438) (lf 14563942551)) (node (lf 11946721428) (lf 1117021358502264872) (lf 11946721428) (lf 11946721428)) (node (lf 1810525) (lf 1130480481410842632) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 116557293027412) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197630113) (lf 8412553067204515938358) (lf 141300197630113) (lf 141300197630113)) (node (lf 127558718357668) (lf 1130512368456482842) (lf 127558718357668) (lf 127558718357668)) (node (lf 3244351) (lf 8781650055176219508748) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3375481) (lf 8191120065332397817882) (lf 1630343)) (node (lf 1035927981531652230) (lf 8486322014807327686684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810635) (lf 1053944574500405306) (lf 1810635) (lf 1810635)) (node (lf 61030076833871) (lf 6124949611188743929864) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013723795) (lf 117656804573224) (lf 7969885243834116915238) (lf 12013723795)) (node (lf 3288719403) (lf 100062001020968) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1053968763756265544) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583256) (lf 7305658325498614562824) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878685320429716) (lf 102263910301754) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1107986675685277846) (lf 837764095133827116) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 6493947545257412608012) (lf 3211543) (lf 3211543))) (node (node (lf 778271) (lf 119855827910746) (lf 778271) (lf 778271)) (node (lf 14161633475) (lf 100062001168438) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 1130531060557086752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 8560036929110215540756) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 136348770959456) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8486484158687564480566) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1130531060959739942) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740152582149) (lf 3473791) (lf 7231916398394055458848) (lf 24740152582149)) (node (lf 58827831861283) (lf 954848888547246108) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698586323) (lf 8043744292016778559552) (lf 14698586323) (lf 14698586323)) (node (lf 2105521) (lf 8191020976244990836744) (lf 2105521) (lf 2105521))) (node (node (lf 1220741) (lf 94567060275244) (lf 7305793455477668479024) (lf 1220741)) (node (lf 35737416605737) (lf 1116998268757737512) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762043093) (lf 1035945568885276758) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056413) (lf 972878683709308936) (lf 2056413) (lf 2056413))) (node (node (lf 120409073901723) (lf 981890277923356683) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584825526706189451290) (lf 1116987273641525292) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7181475939) (lf 1130494775867523092) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7231871356900223533078) (lf 7158066364012550996100)) (node (lf 55528088969251) (lf 864776894657396764) (lf 55528088969251) (lf 55528088969251)) (node (lf 126458200121478) (lf 864793389479493690) (lf 126458200121478) (lf 126458200121478)) (node (lf 16712016103) (lf 1071953476190060592) (lf 16712016103) (lf 16712016103))) (node (node (lf 647199) (lf 954848892238331932) (lf 7305658340891777351716) (lf 647199)) (node (lf 8633913990596238000266) (lf 8412697168098940895260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307530437) (lf 8634103152771341254720) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 6272586614173472079880) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 1071965575314260038) (lf 12282224791)) (node (lf 12550856883) (lf 1117010363385823272) (lf 12550856883) (lf 12550856883)) (node (lf 12765561280206010400794) (lf 1117018059967332448) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3285391) (lf 8560199052099731406856) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 117657073008712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532527) (lf 1035922479141093420) (lf 532527) (lf 532527)) (node (lf 107598678076773038304280644) (lf 1130514567211335702) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 7305793435686459179020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 8560262110191096102934) (lf 11074117765)) (node (lf 56628540153895) (lf 8412490002516081475612) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 8634031091878768312378) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 1130525565817438282) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 100059182333963) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 90673421238057828838834188) (lf 954857684640038952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 1053959967663112264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 6125057697579801018376) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747849) (lf 864793387331960843) (lf 8560289158177139441734) (lf 10805747849)) (node (lf 30239992635415) (lf 7822239236948668891180) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 1130491476527284232) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 1035944469373550603) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441808032) (lf 864791188845625398) (lf 140750441808032) (lf 140750441808032)) (node (lf 61029942616103) (lf 1130525562596212762) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 7305586274501646270484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 972878684917268506) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 837755297430192156) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613965) (lf 9150620990736868098106) (lf 1613965) (lf 1613965)) (node (lf 7449927727) (lf 7305541231908302716936) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 6442778635) (lf 8560262118987189125158) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 1116992771199516712) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 963886874932985940) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 8560036922513145774088) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 1035930178205564986) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 864785691287486508) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 1130488178260787212) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 8191048000041778364428) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 1116992771199664182) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777095) (lf 1130500274499485732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 8560054943508725055508) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 8560262109091584475156) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 1117018060974129252) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630151028807) (lf 1035927976699232310) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 138001058709546) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887652990688889487364) (lf 9060483083) (lf 891813892027105312) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 1035913683047874588) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 8634040102376557953088) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 5903633718300100444168) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 981879282806915083) (lf 7969885249331675054128) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 6443040808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354006221012) (lf 8634103164865969160278) (lf 136354006221012) (lf 136354006221012)) (node (lf 974943) (lf 7305793433487435923464) (lf 974943) (lf 974943))) (node (node (lf 8043618172539944263818) (lf 1026926274868150283) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126002723126591642) (lf 8634031084182186917932) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504023779) (lf 1130514567077117972) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7969759128750899150860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 7305703369191469744150) (lf 2483101701)) (node (lf 125905692565667) (lf 981870486713860124) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 9150449853951027707962) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 138004280049768) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433739) (lf 85770967449628) (lf 828759099465662500) (lf 1433739)) (node (lf 33538393350187) (lf 1026906483659112476) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307415701) (lf 9150639008433912496192) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 7453178234893030866952) (lf 991349) (lf 991349))) (node (node (lf 118209782210711) (lf 981884780365135883) (lf 1071978769453793374) (lf 118209782210711)) (node (lf 12550824083) (lf 125351037239336) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 9150639028225121796196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 8781623031379431981064) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 125353654517832) (lf 88521223397525) (lf 88521223397525)) (node (lf 450607) (lf 9150620983040286703660) (lf 450607) (lf 450607)) (node (lf 107598678076773038304034852) (lf 1130491477735243802) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 8191246158425383026700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3342703) (lf 7969714100451206758426) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 6863008536317934354460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 8486466146488078221370) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498567338) (lf 1130534362850115672) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570224147) (lf 102263909990440) (lf 972878685722574886) (lf 5570224147)) (node (lf 95119232770189) (lf 1035922479140667432) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 1117012562409111624) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130743) (lf 7453223270889304653832) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 954865381221548043) (lf 8560289168072744091736) (lf 14563844233)) (node (lf 101717107957911) (lf 8412535047308448284716) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 1130500272620437512) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 981902375839809622) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 864791190456238134) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 1130494776672829472) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506497) (lf 7969687075554907602964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083120300038) (lf 3219847) (lf 8191264180520473935898) (lf 9740205152083120300038)) (node (lf 26940786647049) (lf 8412553052910864777244) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 105559559307328) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 126452897726504) (lf 972878685991010346) (lf 10182981046450943836164)) (node (lf 7449468967) (lf 102261024309288) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 9150566961834990714964) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186360) (lf 7305676339897124077576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 1053944576715079738) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 864785692898099244) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177982622) (lf 1130496974353940492) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277083) (lf 6493974566855176880140) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 1053962168901124186) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 8412670160794827784246) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608413863) (lf 1130525563267301412) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 8560081965106489327636) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p43362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb41c187090e2a1c2c6e592f907a91cf639e880ea60b0c148fd5303a382162a97fc717018a07c497f8328a6031b1c37652ff85c2076297ec38306912076442881ca5f749743d552f983e2084c0cf487390ea21ca97bc75d01754bd607c834a902f205c41988989013221440452f382260d2a978c38307a94ba62bb92a2a5cf0f0c383870b25d24b9a976c7070e164bb2977c7070e162dcc1d88b84a5db4ba461e52eb80ca1c1c385920f04b649ec6e252e9877a1c1c1d88be4a5cf0ed45e952e5853e1eac3d4886d10fe1e6c3df92e3a41e0ed419052e1811e1c1c38582b7056a00c406291f4a5bf112c020807aa58b4b146d252dd83e2490296dc61d230948360fb920ca5b3023c384870b01ce07140d047638ec621fc3a052d79b8a19146e85199a332355296ac70923254b4e17782f11c094b460318d5d1c52388c222807ea54b120c23f92a4a59f09fc6f95203817a480a966d2cd259e35cc0d38d76a59f06c40d48d90a59b364c6df81ad1af14b2e0698d78a5930d1c6a852c78e0e1a0a962c12901b6035c6c852c380ca1d6c3ce80bb0cea098a960c0bb24661ea295fc87d0f4d4af694e803b00ed4aee38487071c4a46ec71152b9843a178c13152b780ca483c13085e31c454ad6436879aa56703440668d4ea56309cc13c8d58a55f1e3c956c86d0e854aae0d38206a533019413c9298a553191470852a78e121c1c2408485254b38448dd8e0ea547018c05d925b02614a8638484cd09aa161470a529f8bae178c729529d8e121c1c8dd84711b094a6e06980d11aad498e3d4926306394a6601e8076a52f38442f18e4ea52b21fc3a65209a4120c72949c7090e0e370c6e885e32376373a8c5c6a70e26462c431529180ae02a2947c87f0f51496692c879aa51b019493c528b83ba06a405d809d25131d5443e874aa50f0334166831ca50b1c5c0a5814503a51cee24084851c9d1cb63cb879f0e5a1cec39f87f524a54a0e3ac80ba8e6702ec3aa87590e5a1ccc39f87f124a7494c03d528190da1fc293fc79f10521fd293ec06500ce383a93dc217057149e610e825ca4ef0f7c26a842ca4e71c249395275a482378a939c4ef0b0949c6384870709021214937ce2f237638b2906c08f241949b68dd8e50a4d71dc409452699b9e46ec6e8526780ee000c094526580a2465292bd2570175498e43f87bea4c3024c063525fa4b602ea39bc737017549764368770a4b71dc492cc86d0eb11cde39b875a9c7f35841428e3ea4af1d7418f87c58e761f1292ac1e503d236e2929c007084d49463228db6a49f021c0448dc4839702340e59202a49b21f43b64d95811a06940d380a900aa3652925c063007e033c924c077240f02ec903873e8eff216c3bf404b8436022423b84711c9a396c02583dd002d491e1e18206a48b1e7439bc7370ee604a2911d2230f2d4856384920b24024852921c1e5025149060e0922ea47f21f43cb523d90fe1dea91dc2eb2473088c15c523790fa1fb291ac0bb0ef648ce43f8756a4631e2c104522f8e161c24916c08f033d481690281a9011a3632915c72d0e7e01da914c77310b61e72913c12900ee48963b6922390fa1cfa910c87f0ec5487e049846aa43b1cec3cf521ba37613f290cc885109d485e3cf80bb0e761d72906c70b0e12483290ad1931cc5484e3a787330eca03f2908c08f2419483e10e825aa41b03b40d1520b8636482605d87bd240f21f43aa5205834a069c0d48da31b1a480e02a80a8a4031c24383848308fe47fe72a91bb1cb547f670191fb844209a28fcc37b0dfd47de0299194a3eb1c2c38491f3811e068a8f8c22b045a1af239ec73d10f10dc609d8370a3df1b2431186eaa3db1b5421084d6a3d70cbc1a551e98dbe0dec38051c78e4a471a8f3c13b09f1479611180570495478e08991de8f8f22443e351e181f2477e19891dd870e0d2a8edc5891012221441651d9892a14642b28115098947561c191d4a3af0cc48eac11b06951bbe35f86eea3a7157c38d51d18dba146c39391cf870a1c02433c8670d4d202e43a880aa39b0d2c02c824aa397201c40dc8911035472640d889110dd471e31b86fc902322444084325864a031a8e2c3090565470e2c491c190e621d441751bf8d86140c24584ae844b0894111839ea37b13bc27480f6a377024c1f4846aa3731e5c43e87bc873f1c2c1cf47cd90fa1f328dbc06f08661b8421851b58fe646ce42d8772a36310cc2f8c5f10bf61af28d7c331069146b6389883b10ea221a8d5c225044e1af28d4c06f0861469e36e857ca34b07d42bf51a38e4e1c128d0c6db0e0516362b6858ca33f14848c99198a33b030410a519b818a085227dc107047a00da27ac4fb0d5a13d28cccd670a5a35aa8cbc06f07c210ca8cac0690101464e0fa8580a32301a4219518f8492090401b518d8ace1c6a8c5c8911101462618582b4a30f08a415851858d7e1bb42dc918390e220e64428838a3030b4c8bfc7130f6e2184444517d8d761ab40fb836ea2f7182c8b551798aa214ca8bbc86f111f2244447517581ea06728b9c6b70d5a1854307830d04d145c635f862f0a261bc28b7c6bf0d9a1bba8b6c499093600da8b5c229061209c28b4c5510ad6124c2985167a2ce14242858c7ea2cf31ec2898c98981345945f5851318114596284850b17dd458e6508cb30a0e321a375c6bf0dd5) (q (ReplayFast.packedGroup 6 0x184038808905f202ec067929b1bc64e749c5c64527154e7e9cd87f110da1d641a981f103b601848fd939f1bba022417c80cf01754e861e38320a73f4d348fd8df4a7374e6c9ced34d06a607c40ed80c5018202f403087090e0e1c2c1348031006a068423581a51bd63894067808905f202ec3aa887d0f160ed4103539ba69a0d4c9298177265207c40ed80c501820184045939b0c8a378418091fb1bea492c141826f1c5217442ff92771c4547ee06280c123f54e6e1a99253018a0304030939b273a4e7c2e8927723fa182c8fd8dfaa3fb0d4c06280c123f94e7e06280c10e0e09c434182211c054e76045934d24a607c40ed80c50e0e4e7c341808b269a01842e892770c1637a49ce8e22a73f37c4715939d85f2492a9cdc0c501820184134826f0442174493b937b1caa380c2ff82831cc94dee30592471bf60a0c729536984fe0a147005311887e109a929d20d03f236e49b792451b564d346d682f903e2369c06781db00c2022405d875910da1fc43aa887d0e7e4da49299310a6e717441355253818a018438386830c16491c2e88db51b7611149295369a41a07e46dc92451b564dcc6d7828526d14dce90681f91b721c849ba53699b764c44923c0c50e0e17e4341524583e207e490681db018a01843839247248a369c6dc80cf05fa4dbc9b4937301761d64436879b24f609d46d4934b1b5a087413185d10d064c4293dc0c5017a1c1c385920f04b649ec6d65369a41a491417e81f11b4e033c92386b50d5209341ba80610e2a0f5c6d78279078e24bc9bd524583e201c492293692703033c94d8de2a6d34914923920d0d6a1aa4126837502ee4ca40f881f903b60314030938104f209d47198de31bee4da442d87730f224e349cc936ca703491c0ed82fd244d4dfe06280bd0e0e1c2c907825b24f63782913c06124ce20a43cf825b002200149135245a48e07e40ed80c5017a0184383870b26fe0bf4922938124ce20a43cf920f04b649ec713526780c21d1c3ba9266a48b4dfc17e924703e2076c0628061019e03246bc92d926b6364c6f080d7248a483a9c0d37f05fa491c0ed80c500c21c1c9c0885b0eb61e7412d8261001a174405d8683272b121c9005381a48e4e049c69394a4b34964130539583e21c849c5c68f1be14e069bf9247241a1ad4354824d06ea1c24576537fa70203140f8827504fa4e0c923920d0d6a1aa4126837502ee4ca40fc81db00c24e2c9b4885b27324e540f881f926fe4e3473186891cc14dfe9bf8deea7331c24385939787622f2a9cac27d03f21c849c9c6951cc14e466f591bb1bd14e363c8877303b602f403087090e1604a409780d50ad606840d28208a7174e2c9c8538183e209d413e938303f24e049c693919bfe380439086891c054e3e3908e02a71b07e49c5d34b1c4e38a434493898e4238aa9c3c85b0fa14e166f0934b1bb94e0e06786951bdd4e069238177265207c40fc81db018a01849b4885b0ee61e449b68ded1bde1c849bfc6891be14db60ed80bd00c21c243858129040e03549b6524786b207c490680610e2a1c2c6d380cf05fa491c1eb92ff04f20f1c9bd937d877a255a9bdd20d03e2369c1e381f91b724dbc0ed937981764dde3aa887d0f7a0c829bac68f1b79491e90692471aea00ec0fc8db926de0bf40f88da7019e076c03080c526e602ec3aa887d0f161d2c05e87090e164dd40d081a5040e026c1e182bb06514dd690681f11b4e039c6c781b10139491e90681f91b724dbc17e81f11b4e033c0ed8061018a4dcc05d875510fa1e2c39f92d91b1e00f403b82751b52491c98d5373811202146d69371a6b635d29b7c7090e0e11fc2418db7237636d29b6c1a503414bfe1ac8daea48f06940f8920d03b636a46d3924725fd4dae0ed80c505d237749238328a6d30bdc10e80890e0e1d6c3ce80bb04c6174433786832402398a9b3c0db03ca02241ca835903064cfc9b2d25d0ef94d8e9738c3ca467005c05d92330e5d48e63ae82990f5f20a43d74df78e0e1c2c6fb8e1b012248e29b0d3611bb54d2e111934aa6c30e54715535f88d638ba3fbc7d50fed4d76176935b05f238129adc08d0e0e1c2c16e82b4a6b34a9c3448e18a6af20a43c05289a51202ea9aac75701754d4e3b180fca5bb033c0648ddf25ba35f29a8c0d901ae370c9068daaa69f0e5470d534d81224c5298cd31907914d2e383870b01220b6c15b5349a55e081a9a3c39503054d0e03080c926854d1606780c91bc6377498d8d78a687026c03c9341a55a1d3a99fc0db02514cf61ca8298a6771544249856b0a654ce60369304a66f0c14063533581120a62999d301050e1e9443b53018d7e4c02998c30506514cbe1d3831707914cb61bc834aa6570c0c15c53158e0e1c2c98a5329833e4c741bc920d0d6a1aa41b747c9910a1f22993c061019e077c103812924ba1e3a992c7af264720a43a953219b824c7e1708328a63b067c1bc8dcaa63702341709290a63321cc3ed5317846a0d3a98ac22906120ae239cc7af002e20a439c53139b724c463908dbca61f0c14134530b8dda4be63898871110a220a3d2c8610f49067e0cf83bd25f1067e97392ed0e121c1c3858c19129e4c2c1098211033e30842b691931bad4c3600e804d03b20682985d2e725da1c5497853098e2a055c0ae83d4a60f051c0a183d4a5f31c1c385897f25ce) (ReplayFast.packedGroup 6 0xf0c0678125024e076c06280610522097c6e18087267e1db43b9887d10b61d2c39f875b075e02ec9698df3007e01dc13f8e0706524d7415d93211af94b4e06780bd00c24d0c03b8039007635f498d80a91c0e0b7c9695343824e370c04383c3019e031418a8e0726360ca46be82bb248b00ec99043af818a1c2435a86b10d521c1c9538e190d060dd49cc83c725ce11647038e1126b246ec30a425f819e049c0ed9253075e371c12f8dc12696371417b922704fa380634a8dd884bf033c09381db018a018438382750432489c93382ff1052376c3cf825e875f076c92983af019e0184043933f0eda1dcc43e885b0e7e1d6c3ce8e011b02491401d827500ed494e067827905e2489a700c06103b64cfc3b9885b0f3a1db443e873f0e960ebc06780c50e0e494c700922700ee0bfc002803f24d6097e12f92dd8ba21a0a700c0cf018a018413a827d06520aec9a192dd05fe49ac3448e29269638029a1c087018a02f4383870b042e001415c8d7f264306a404d52dd810e076c3ce80c50e0e098c2e88683258649ae715934b1c05494e03081db267e1dcc42d87ad010e031410e82f706521fb615d933c875f033c0ed80c500c20ebc043933f0eda1dcc43e885b0e7e1d6c3ce87ad0fda09e413a827d248a4d6c194931f057637d4700821d05ee1a2414d80bb04c619bc701524583b603143838df7043a0bdc05d826324e21744706c6831c710a461e181ff024e1c5c0ea8291075e021c38b81ff024e075403081db075e4cfc3b6887d0e7e1dcc42d879d0fda09d413c877110da1df406d81a5018a060c7068df7051e4d3a706c0c526b64c7c9b38df48fdb033c0ed80c500c21c1c913807705e20bdc17f8005007e37dc12f935b0ba21a0c71543af819e049c0ed80c5075e489c17882f71b8e4d6c6e243af824e031413c82752642371a148c71703fe049c0ea81a5019e04940ed80611b86021c06d933f0ee61dc442d886d0eb61df40c18185052211c47084291810e076c35a86a906ea4b9c1d784590175049e0ed80c5017a1c2435a86a90e0e1c2c90681f903e24914929812705220dd496e8e151bbe4e7c7068e0525c20ae415d8031006a068423581a51c22022c3f683c72732381c9c6935b10b635f43a8809a8fdb4e7c96e8207264e1e449a8885b1b2e1d4496c809b1af90a460f880c50e2a1c1c9a687ed24d60a4423f84870906480495d8683248e182c7298de91c9e1a3c94e847108da0f5c1738e2d1c860f1c160844b16ed49ae0448085011635fc6c9c4711c490a469a6812724a607c40ed806105223784067934301761d646c9886d000649aa9a1d34d06020bcc71593318d1e386a6c9d25303e24d346f080cf0fda049c0ed80c5017a0184384870b0eaa1d6443e886d0e961e2c3b8812926da03541e183c70342386c0d283291b260aec04d4291a662049c92981db00c20a44001934285234cc4093925303b602f403087090e160a440d080d5268704a43b9885b0eb64d0a998c1f100e2033c94d80c92662378a148c1f100e20a449c0829105f206943f6812724a607c40ed806101761d543ac8d9310fa21b49cd878b0ee20b04097938b1bc50a460d287ed03b6018414893312686364e093925303e2076c03087550eb221f4436878b0ee204a409780d71b264e2e2b78208a6d70de41b74d939af24b646c9533182ee4ca40f880cf1af211c49c58dea852306949a68177265207c40ed80610e2e1c5404a80c903b24e6c15d8291058a02ec3aa887d0f164cc49b5834707a94e6e06481db00c2026c3a6887f0eae4d0e17c80ba8fdb4d34093925303e207e40ed80c5017a0184384870b1bda389c067808905f21fb405d87550eb221f4436874b0f161dc49b6812907860f1c06a800301ae38cc0d08da10652069496c82bb013636223f6d34d03f2389c04480bd0e121c1c38593ad1cae46ec2358e5100660f8c24281a11c92398c0d28041087e11c46c4868f26860b047194127a4a649140f881f903b6031406080bd00c21c243838353273638546f6934d019e389c04482f923f637fc01f821b2752492c03b873f10fa1fb439593ad1cae46ec2358e51006a0f641f18271002e39242e88127087e10a29d6c0c50e0e11f42408e511cc64eae3058682a7534e6c0fc8353248a38548fd8dff269a389c0bb9329018a030405e87090e0e0a0c1348e61006a491c2358e63274f191472b539ba48a07c40ed80c5017a018438487070e164e6c96e8ddf254a4e7c7068e0525c20ae415d8031006a088c0d0846b1be60694708808b274e21fc3a6809b1afa4d6c70383c705e609fc90553a78eae1e3405d83b3040d3836922939f254a494c96e81772652076c06280610e0e022417c80bb0eaa1d6443e886d0e7e1fc47068e110c8a386434185d124ee383c2fb8e1700ee0a149d1c68f1c0d4e7e01d803d1afa4b646cb539d80c2010422580789c1b49149529253017a01843848707237611ac70783d907c61354212843f1c194a96384870725494e6e06280bd0e121c1c385934d273602cc23f84870906480495d86830c16491c7278e5308d64a74236868f006600ec7218e2d0342112c16081a526854e6e9cf803f27361fc443687590fda21f439f934d03e2076c03093a31bc2033c03b8283273a38a4045924701764e961808e2aa7474e6c3f8886d0eb205dc99481f103b6))) (q (ReplayFast.packedGroup 6 0x14b4633425f8cde097c09381db018a02f403087070e1636946d58db9010e37e49b78df71b5a0ae401a82231b5209d490b8dbd05fe491490a80d101924dc46d75245818217442f184331b69485e12f81271b4a19bc6dc80bd0e0e1c2c0628df71b5a0ae46d582231b5209d49b78df9010e076c03086830ba2486c17e9215a42e09726fbc25f0cde36e49b78dab1bf2049c6d2808703b60314030870705ee37dc6de86830ba2485412e879f10521d7405d921b81a21a3c6d7521584f209f46d786891b7537de12f866f0e4236e2337c1fb04be36ac33782791b5e09f434a8dba8cdf097c0fd8dab03ea369c35a86a906ea19bc1e392e7264236bc9ba8df9024e369404382fd019e076c0308df70f3e20a43ae87470176116424292bd1b6d37de17e87ed876a096a337c25f03f636ac6fc81271b4a021c17e81f51b4e033c35a86a906ea076c06280610e121c1c3f6825d0ba219bc3418daf1b7a178c6da91bb1b6e120405d87550eae21f443f874b0f5237dc6d683950c8a0a7a337cdf9024e36940438da7019e076c030871506220f5c97693a91b7a19bc9bc4df9818a02f4383870b042e087415c8dac8fdb018412f81fb024e36946d581f51b4e033c3f682fd0f2e21f43de8df906424bfa6fcc1fb04be07d46d380cf024e36940438dab05fa076c030879f10521d7405d879b10da1eac3a98df71b5a08741ca829f0ce64dd26fbc12703f6369404381f51b4e033c06280bd0e0e1c2c15a935b057649146ba47ed810e0bf40ed80c5017a1c24383870b24f61e7c3cb879b105221f4436875d0f7a1f3c05d83c1072a36b415c82b5006a0aec235831b1b6e36bc240937484bf076c06280610d6a1aa4092825f24364d6417e835906ea37dc6fc921525d6032496181f50fda4dfc6bc879b26b621b46f087cf1c254b0e1ac81252586036c1ac82fd018a02f403087070e164d441ca932304c2096c2e882170d060ae49c4532383b61c243cf88290eea04c42b7857518254bae0ed835905fa37dc91352dd8e121c1c240848527214b0e093870b03fa38f471983cb25224c8c5e1521584be486c9ac8359024a1ad435483751bee37e417e80610622034470092150fda4b0c73147ed86b237dc6fc871503ea0f5c3f652c3810e0bf438592c31c4e0e5457252c383b6031405e87090e0e1c2c15c82b5006a0aec235920b0902395a90ac06105fa0d646fb80d11c0237e4043812703b6031405e938d26a21c84383870b242a4d848dcc2bb0569380606287070d0617448dc82609bf30bf409380c5017a4d74975879710fa1ef43908ddb0d1e371c06883209bef049c13c827d1c0209f413a827906b20bf40ed80c500c21c1c0438df71bc64e0c9c2821d072a0f043e787d110da216c3cd92c304c64b746f84df784ea09e41ac81f526da03149a883951bee37e41e59291275f15b45ef4df99c3e4d2c6fc53518e121c2c9a88bcaa6f30bfc03080d126f14ea617880c50e0e1a0c2e8825d237346e4190539b857237829ccc1210991219644288650d4d4e3603081db26fe1e7c4148775267d4d661e1921b04be049409386b50d520d641ba935926ba1fb49b6938aa647021c17e80c5017a0184383870b072a05fc71382b9056a4d6c10b82bb1b12096c064803b01364c8c3cf538b8e164e061d88ae4a6db09e413e93931c651fb6043835905fa076c062806103ea4cfc3b9885b0f3a1eb49bf827904ea378c9c28329043a1fb29b3c2bb05314d766eb81f51b7d4d661ac939907624d46385856d1799486e12f8125024e031405e87090d6a1aa4383870b0d66370c6ef81f506ea385490d93210a5a38448dd846b1c1e13f401a84d5057238141ca9343876a2f22990c3b52731486e12f8ddf03ea385495280c5024a1ad43548375024e370c04381db017a018438487070e16486c70282b9056a00d415d846b1c2214b494883271c0e03441799256a5231c243858bdd077a30d290dc25f1bbe07d470a8125024e370c38486a90e0e1c2c3598395252230d429685751c22486c619529184be377c17c81f51c2a4a9410792911c0e0f2c7055291824e370c04381db017a018406892571b2f0aec16082bd1afa4a446f943bb8e423852148c06104ea00fc03b425f83b60eec6cb92530522033c0ff80c5017a018438a87070e160bf4913827504fa4c8415a934301b64cfc9938771034a06a4436825f0f9e0f5c1e083951afe4c6c6fa5343824e38067008dc6a643365c1dd81ff0e2a097c19383d69b2f0eec0ff8125024e07f414880cf03b603140308dc301b64cfc99093270ee235f40d281a710da365c3e792032686381417c8e13872a0f021ddc1ff024a049c0fe8291019e076c062806106b2370c04380db1c164c846be83bb034a069c6cb920305764d0c70282f9072a4d4498d8df302c200fc10d8e1305321eac3d4886d10fe1d0c3b8878d00f204ac283820aa6a3365c705834705c94d0e15d806126b60b7c7038df305e609fc01f831b00ee1f0e95687c087774c846be81271b860a4406781db018a02f403087070e16081c969879107760e5442d8e050f860ae415a935b04460aec7038df304fe0c6a990c1271b86021c14880cf03b6031405e80610e0e1c2c0d4820725a61e441ca885b1c0a1d4415a82bb0076026a969c0db010e060c3b6c7090efa21b43b8812b075f13342be4291876a) (q (ReplayFast.packedGroup 6 0xe5422284711b120b9c9004def85e61c1c062866f0476491c341860b0ba2097c093934d249e076c3858dbf1bc237bc6f48395050a1114399847d1bd611c41738d7924030b045b4473380c21cca337c66f04764d34179825f024e493c0ed80610e2a1c1c38592011bf202ec93d87591b7e37841eb886d072a30f43f8864525b937e62408df8a4f707d412f823b269a0bcc3379201024e493c0ed806101761d543ad887d10b61ef43e8872126ba389c1ca83c106a647ec93d8dfea403049c11d934d249e076c0308df11c564d840fa8e63240202ec3aa875b10fa216c3de87d1078247f493dc27f057a0c6a337c23b269a0bcc12f8127249e076c05e80610e121c1c3378ddb1be24d840f981f51b7a398c06d920101761d5c3ac887f10da1dec3f881890a5a396c8dd846b1caa0f641f184d5084a10fc726466f80c2049c11d825f269a0bcc92781db0cde49ec3228df901761d6443687f125bb37e405e80610e121c1c390866d257a07d46f591bb08d637a41ec83e3084e10fc6f352bd817a018438487071cae46ec2358e5107b20f8c95e4df98e121c1c96e84871bf14b4620485cc8cdf493c98e866f24f7378471fc1f51af71c84713466f83b61c2438383950e4219bc6bd87a910fe1d5c05d92dd1bf312140fa926c9b2b46ec72b4d7b8e0e1c2c14e8317160519be24080bb0eae21fc3d487ff053e005422f425f83fe049c11d934d249e076c06280c100c21c5412f866f0d320f5c1798d7b05760b94173822108e209ac2ff873b078e495a39dc73b1caa11f472d4d7b83fe049c11d934d249e076c0308d951bf235ec71f82c10e160f1c8e692ef24ae19cc6ed4e3f824e07ec11d934d03b601846e28dad03520f1c06d92d3077a4c9a6cac061007e09fc3a180769af707fc11d934d024e076c0308df903f638fc6d48dc11af636546fa839525a538fe11d80c501821ad4354822126d609a26fcc0c5018207f46fc8dfe9b171d5405d466f8476491c038866f26d238fc1bc91fa8cdf49ec96882c10476491c06287070d06182c093934d249e076c030935125d6394c3378d8b08fa11c472c5351a5a20bbc3a1c74310da1f049d052eb80c201fc9ce84451c8611dc6c252d18476031438386830c16491c12f934d00e2389c71481fb050a0bcc6d693a10f864b4293dc23b248e031438386830c16049c9a6924f03b6018493d82e708e24bac7148e231c4a0a1423e82f324114bae11d934d24f60b9c23880c50e0e1a0c3058127249e076c03082ef25d60f1c6e78dd108fa495a975c2ef0e2a08ec923934d24f60b9c23880c50e0e1a0c30581ff024e493c0ed80610e121c2c1eb83c7072a495c18f8c35187a1f043df845910da21fc72c8e4f0e861ea414284450532001403d527b8476491c0ff934d024e1c5438583d7078e2b4c1428dd91c5247361e3839516cd097e0ff823b269a049c06287170e0e097c243847f090649a490092bb0d06491c3058e4f1ca611c4236929d03aa0b9c72181a90582112c526425f8ad207fc093823b269a493c0ed80c50182018438a825f0d3207f4179935904fe0f1c92b82bb271e37e635a822104d609a431983612399097e2b481ff024e08ec9a6924f03b60184923825f05e64d62337d34d1c520bbc9ac425f8476049c03893691c7e47ec1b081fc8477049c0ed80610cde097c0f9823b1bf249ec6e18ddf1c2a4a9404380cf01761d5443e87bd25d6381c9d082850d0e385a975c68f047549ee06287070476097c0f9866f017a018438592eb1bda033c93d868f1c660f1c9d48217043a0ae471352eb9bf20314383823b0d06174412f81f3024e076c05e80610e121c2c93d92eb1b7e033c9349351057200d410b846b242a022c6e85351a49e371410e9214a4d31c24383847f090649a2975d27b1bf20314383823b0d06174412f81f303b60184384808725d64d449b6921508fe120c9c8536d81a21a3c6f15351818a02f4383870b042e08749cd52eb810e49ec6fc80c50e0e08ec34185d103b602f403087090d621aa438580cf25d6186c30a841723764d4410b8005043a0ae495d847f24914d4690a825d08fe1e5c43e868f0f7a4e8471752eb819e021c93d8df90476076c030868f26a24bac9acc0bb078e4dda9a8c0c50e0e1a0c05e870b08fe120c98883c72752085c10e82b925754c4671a85f71c5949ee11d827904fa49ea975c23b24f71a3c3438e349bf30bf411d82f3274508ee11d879586020bf470c423b9bf2097c0f9866f024e076c06280bd00c21c1c385927b1c32376c6f88e632402021c05d875510fa1e549758e2b05720ad410b82230576380c13a803f04754bae0938ddb010e076c030920101761d5c43f87a90ef60e5410e8299057648140c18187000614b472d928b258711c46c6527b9bf219bc09387090e0e1c8470a8dd724f6389c1ca92c309021214936d26d1cad4b0e93d8e27043a049c6eb808703b602f403087090e0e02ec3ab875910fe21b43d487f1053e191472b91bb08d639441ec83e30bc64af69888e48a4f7049c6eb808703b6031406080bd00c21c24383870b057200d410b822308d637fc72b8275090248542e885e308663942922c52d1c5d37de38487070e1637da90bc64518cd37e612f81f30cde049c06287090e0e1c2c06780d1019236fc6f68df11bc635e49ad84711bc237de6f583950c8a) (ReplayFast.packedGroup 6 0x21fc3bd87a90ffe4bac21891bb1b423674900c7211cad37e66dc852d1b6d3686731852d23fd10c672a87211ca105f66d9823b03b6031438487071b4207ec0be8d9f086237e414e91bb23f61db61ca876d1bfb36f42408db68edb0184969429d83f636cc093823b269a493c0ed80611b6a0a7406d876c9bf34d3471191fb1bf5367e17c934d1c4647ec95e443182fa36840fd8db3024e08ec9a6924f03b6031403087090e0e02ec3ab887f0ef61ea414e91bb23f60ebc21881830022036c14f92511b7910c66d0817d072a0ebe3ac886d0ee21d5443e878b04764d349b48de0853b36d471180db268d05f66d081fb075e4bac0be8df91be105f611d934d1b6637ec05c817d02fe069412f8127249e076c0608061034e06a414e8481253a36dc6cf8d871c9e4c6c9018dfd057600fc10d82990f5621b43988771002e38841ec82e1899a10c214ec1a9017205f40bf91ff240a363422c82bb05c20a74701804b0f5638fe43687309bf74aec2408e2a875f36840fd823b269a4dec95e8da103f64dec0bf81a51b66097c093823b269a493c0ed80610e121c1c05d87570eb221fc436877b0f521ffc3b88df51b0a46ec1d78df11bd636767069200875f05f40bf81a503f6097c093823b269a493c0ed8709034e06a46ce83af1c4136766c78d7526364c9a6c2c1a51bd2069c0d48d9d1b0a4c6c9018e3f1bf537d6093823b269a493c0ed806101761d6443687710eaa21f43c58db304be03140608e231bc236b4715937126364cfc6fa835324960a0c13785ff1c514dee0d28db304be049c11d934d249e076c06287070d0647ec6f48db51c4606a417c8d8526364dec9258dfa9b4308ec12f8db327064d349bc8127249e076c03087090e0e0e5417c80bb1b421d5c43f877b0f524bac0c18011053e4dfc7288e6323764e9a9bfcdb326fd4e0e38487070d1e4e5472893ad1b2936860d2823b269a36cc9bc82f9072a049c92781db00c21c2438380bb0eae21fc3d492eb26fe39447318ded2376069c0d48e571b423624322920305760a729bfc52d0e4247fe384870723fd4de695d852d1c4d4c4e92793790312036c9895379a6c20e546bd53679af638aa982d305068e0dba993cdad1aea36a49018e3f84364d9a710c061025536ce093823b269a493c99381db00c24bac95e80bb0eb221b43b8875510fa1e2c6d9937726f238ac7128e3f1bc24dc471093691af538861ef875710fe1ffc397875510fa1f9439f932704be049c11d934d249e01840d2931b1bea00fc23b8e21087e1174201807b02fa08dc00b5379a5d636cc9bb812704764d34927932703b6018495e80bb0eae21fc3d4839526fe0a6415d9378a6ff4bac11d841704be031406082170d621aa49bf826aa6f34bac6d99377072a049c11d934d249e4c9c0ed8061257a02ec3ad885b0fa2105c12f80c501821ac4354937926ff1a54307537984de0ca41a983c307814dde11d934d024e4dd699492d71bb511863228460a6e70e4c1c7918aa6d3049c11d934d1b8a076c0309368a6e308ec9a68de1024e37140ed80611afe06a43908e2726d307ec6d6933f25a64d7e1d68206a57b0be49d24db3a64e4bac093823b269a493c0ed80c5018202f403087090e0e115c235846d08e236cc7158e2106024af405d4db3806a4c9c975812704764d3492781db018a030403082f9017636cc95e87211c994af63ac886d0fe20f6401a8061087e4dcc2134db3824e08ec9a6924f264e076c03082f901761d6443687f1018a03046d981f526e64af26d9c12704764d34927932703b6018417c80bb0eaa21f439f8db326d2379a6d9c2f9264e049c11d934d249e01846d981fb1bae39249b88d889b670be4993812704764d34927806126be36cc6ba8da526e30104945535f824e08ec9a6924f264e076c03082f901761d6443687710eaa21f439f80c501824d7c9b7cdcd26d3010421f8078a6bf4cfc9a8c35304d14c9e975841704764d3409381db00c21214241873b1bb638ac731847103ea07ec6c683951be236f40d492d2a5d71a3c12f527b899a491e06d812a9bdf11ac712425f84764d3412f8e1b024e371c06287170e160e546f792711c72491c8fd8e351c5a1114241847d1c6638bc0fa84711bc607546c081a914ed37be11d934d04be386c17c81271b8e493c0ed80c500c21c2438380bb0eae21fc3bd87a90ffe37bc71691bb1c5e38348fd8e392403191422f51fb8e0e4eaa706c2f9072a004c00a818908b60a7a6f7c12704764d34927825f1c360be40ed806101761d6443687f1017a1c243838def1c6a1114706842707b20f7c9af4e0d818a1c1c2e885d51c1937be3ac886d0ee2049c12f8dc704764d3470d839503b601849238e391bde378c3908e3303f636bc06d812925a60d4c0d281a70352366c6c091fb05ca480a6f7c1f50cdf1c84719425f824e08ec9a6924f03b6031405e80610e121c1c12f866f0d06491c2e8860b05e637bc0f981f5240202ec3ac886d0fe249ec96e8e611b7649dc26a8e59085a0f6423552dd850a1114399527b824e08ec9a6924f05e6076c03080bb0eae21fc3bd8dcf1ca2388c6da8e53072a036c1428189241214b4160929d1c9d480611d934d024e1c2c9008dcf1ca2388c729847f072a393c94e847108da0b041738e4308962da2900c23b269a049c385848308fa4d747138e611cae)))) (q (q (ReplayFast.packedGroup 6 0x1ef46a587070e160c8490483c505760adc10b8223242a096c6ff85e10bba0d54167918a9c8702443aa887d0e9614ac04387070e160c0c9ad82b51b120aec46d4c5b8582236a295c52b0302316c04987090e0e11ac1f183d905da46ec9ca81e9010e018472180bb01921c849614e438e421d6443687f1272a018472a8e4d087e15d42124c5b8a561c1c38480930096316a6f3c0611c32395471c8e4d04f2010421f807a9a93024c02587070e1603248fe8d8491b700ec04f47a786ea05341b6452b830214b415fc7211cb50606043804b00c21c243838181057e14ac04991bb04be11ac7288e2707c63924020843f08e2362406485d905da0c1c1868e331c2a0b0410e8279053201ec95687aa8bb3024c384870718b514ae15f8181010e018472b852b05da0c1c186830b1c66385471380d1043a09e40f385d91ca21e9c22c92e48f4f018405d92150eaa174443e91970e7e1a1c72492df1cc1176623e92150bb61a1c730452b857e395c0c0808700961c2c34786871c66486c73082851c4e14ac92a806b11be031a295c2ef050a034438386830ba201842928e5123f6385410e9279242a1e6c22c886d0f560a7a292c0d108fa4b7215fc8db0a4a14ac29681e90302021c3848707057e46ec23686871bce1764721844b1ca51766222843f1c95174e06880c91b010afe185830d060e0bb40308d491c4a38bc70880d1043a09e433f86871cb2491472791971c8a0104225807b0e7e21f43cb87a724f2096c14c85d90ba60d5416182bf2315491606884830bb64b72093c1270175473613c92149bcf1c2c2b68c4691b714b40c0804b0e121c1c34186870ba2486c9228de700961a3c90d86870e1638bc72c8285239a236c06351cd9c5e1c2c8e652458a5a07a404392bb1b0a4cc4714848301920bcc96e521b8e0e1c2c04891fd8572009c6f751cd811a361c17382c1122137ee6c382e71bef0b048e64def8122031a1d7c00300f106060c08def01860eba6f7c7070e160e541d78e27004e008c15c4de78126316e2358029018d060629687090e0e1c2c1ca8181004e008c01480c3057237ba1d7c04b072a0a74713418180960e540c09379053b024418580c684bf1c2c048870706160ae401a870908d506061ca852d02fe0604043804b00c2105c241823b1c4a361404980c90076031c04e82ed251108ee35886a90e0e024498a830b02fb1a0c3438614824f1d64956807a8097049c02580d1019205f46e38d7708e21a3c9bb417d80960324068823b018a1c24383870b02fa07d412f929d053a1ce46f383af1cae398c1ca9216875f1c8414e870b0e1237dc1d78c5b0ade31821d7c1db024e08ec9a6924f053a05f40f98de7018a012c068825f0e720ebc3be886d0ee236f406d8061099a04aa6fbc3951bcf031411d804b01a2097c39c817d03ea364e9a693668e7347ec3478e2c853b012c064825f253a05f40fa80d1053a3684900825f02fa07d411d804b01a2032414e8da1269a4de41ca852d0c8a012c0fa80c91b12034471987070e16313423b86951c92112c730425f82fa07d40f9804b019208ec9a687090d521c1c38586b3082e13f439c825f26ce0e546338c5b1bea19146f38d929beb398c26a8dbc84bf1ce40be81f5009603240688de71b2614b412f8e329bcf4b0c3908db388e236226c9d2011cb5097e11d934d009603240be81f51b0a0e540f98d9301b61ce40568127249e03141ef852d1cc63624322825f1bfe4c6c107931e9b2737e42388d749b0b389c6bf852d1b251ce6359817d03ea1aa40f9841709fa012c068823b269a1c24385921b0e721a3c9a78e330edb135462d4739809603440be81f501920a763478d811c6611c4922417d8096033c0648d7908e237ac0be83dd08ee379a0bec04b019e03246bc84711bd608ec9a68de102fa37c432280d11bc602b4093924f01821c5c35a86a91bee0e546f681fb1b4e036c12f93451bba4c140e9425f80c200fc10d8739053d05f602580cf26d9012e11d8127018a1c243838db30096373c8dd91fb26ed012e6d9825f024e08ec9a6924f03b60314030817d009607cc0fa8d9f270602ec3ab887f0ef61ea43ff829d23f61c1c384829d23764d9c9b483afa68e36f214ecdb5268e388a025c17d1b66049c11d934d249e076c06280610e121c1c92881fb1b3e4bac025829d23760ebc6c2877b10fe1d5c3b680ba9b0b0e540c343af818a08ec6d98d9f024e4d3492781db00c237ec1d780ba80974bac92881fb02fa36cc093823b269a493c0ed80610e121c1c38581a51bea36149b891bb1bfa036c1ca8c67031219cc3be8df110da06a439887711b1a4cfc02591fca6e337a439d81a9253936160d28df525d6031411d8db324a2367c0fd817d04be049c9a6924f03b60184384870701761d5c43f877b0f521ffc9018d8523764da6969934781b60e540c45327800e01e2969cdb71c1a11826c2c3951b0937d697580c5047636cc9288d9f03f64d346fd8df4a4a308ec92880c51b66367a928d2eb0476097c6d9938302fa049c9a6924f03b6018405d875710fe1ea43bd924f03b649440c3839526cd49460ed936724061c24383870b072a361463391bb240b1c849d352039be248141ca82bb0312004414c475f8ebe02ea0becdb304be049c11d934d249e076c06280610e121c1c0be81f51b3e4de49c180bb0eae) (q (ReplayFast.packedGroup 6 0x85c99082b705760c6a1d7c09104761c1c38583ae9a9b079c04380610f4e1e5405d875710fe1ea43bd875510fa1cfc11d84171a9a0e5435486b10c3203840c080870e121c1c3858c6712d206240c38c65002203640d2866d0532368c6f382bb0582016c71ac0a91b19383615b82bb241135363d38d4d1c3214ac1dd4d4d83021e9c35486b1082e18640f3808700c21e5405d875910da1e6c3aa887d0f7a08ec383870b04f23534048920906420aec99082b706a6085c12d4d4d882e1c243858e2b256e178c1de8c64875f0ae41d782b48f4f079c6a687a69b2f018405d875910da1e6c3aa887d0f7a09e497147a783ce08ec0c0808700c21ad435482f301761d5443e87bd2406381413c832127424c843d38de09a9b0be411d8181010e0184384870b01761d5c43f877b0f5235341ca89690312061c00881a51b2e0a626a6c75910da1e6c3aa887d0f7a018413c920f06a64c8419043af842e0aec905423b81c208ec295866e847703840f3823b269a0c3439c8e1b075e1a1c2228e34847703840f38181010e012c0308c5b01761d5c43f877b0f521ffc11d926f0bc2383470d423b81c2079c0c08087082e08ec70d934f075e062422180d901b635329b6c39506b22f2a937c7090e0e49ba9adc4cd09ce0b3c6de5259810e018405d875710fe1ffc0c0800708b9482e043806101761d64436879b030209e4905825b06a64c82901c04b0bc119be3378e38875f021c03080e105f202ec3ab887f0ef61d5443e873f051e06049a783ae9b3f38cc26a8dae9a9b36bc71881491b350386025831101c24d341828d4d1b3e1ce49ca81810a5639426cfc305082e1764347873a9a9b079c6a680e1060a4d3403683110302021c02580610e72367c05d875910da1dc49019389242f1c2438592169bff1c847284d4d81c24d3404380610d1e4af405d8dff010e0184070934d060a1a3c95e80bb00da060402587090e16485c6a6524781764d6c3ab5203860a4d34036818100961c243858e510b0a480c90bc39512d2031a901c4cd00c2388c27792471b59394638487070e1639447138e6323760e5490b8e569bff1d5c43f87ff01c24d34295897b8302021c7318e2712f6395c230c3df08c1365626a812a9a9b1c846ff45dfa4b202ea0e5c2f7241d0386025870901c2160438487070d1e4e5473184850902365421840e18a5603820d7c32705690386347936d03ce021c030868f0f2a02ec0c087090e0e1c2c0708417237606bc0e58395240a319a0e5c06f0096038a0d7c1e7010e018405d875710fe1ffc3d4877b030237fc70691fe81c31e540c0804b0e121ac4354870b0c3210c407085e313f231941ca80e38e4237bc71340e18eae21fc3d4877b03ce060404387090e0e1c2c7318d4d1bfe0e5410e8c67030e062414c8c650e3e480c06c80e301c20aec1d586670bbe462c6d181af03963632706ce0d08b94de63f7937790fe1ffa1d7c3af031137be1818deea6e3018405d875510fa1cfc03d800524294db670a87211c314da670283551af94d6e43f87ff08b9496e05d925b02554d1e05d87550eb221f4436873f0fe201e40038424a68b1c24383921ea66f0d64998c64517a54c9e0369336a6231c248c98de2a60b1c248c98de106aa35e2975ce2b06aa3632928c6b10d521c1c9284d9d8ef61ea43ff8d9ca5cb0c342ec51fb861a47ea96fc3c718794b0e18380c6a4f701842e8921504f209f498842cf83ce021c167526b86b224b26cec1e7010e3672427c84f110a49564498722a4a30c1c34186890c29491602580610e12383c9398dab24f6161290dc5d1086539661ef806101761d6443687f100961c2472c4e61860647f2725c301010e079c03080bb0eb221b43f8804b0e1238947028e611c4649cc7258dac9cc3012c030870907be39662f18e539c8610b20c0c52b0301392e2c280db06b2392626692a29c8b1c242c04e43899a16126ffc75510fa1cfc7158091262a3864148926a9b6709e46a4c359244d316e17982fd1c0d1786185921a8a571c240258580859f036c1ac92a28303060429582cf0bc225ee62d808703ce25ea62dc0c91b6525ee73182fb0e0e1c248dd8e51090a018405d875510fa1d2c4bd8e3308e2316c6c4497b8e0e1c248dd897b1cc6394424282fb00c202ec3aa887d0e7e1d6443687f11a92012c18285d89a93398c728848500c238542f19327084d17860c0852b1cc61c1c38482cf237639442428093010e389c98a8e1505fe178c6a481e70bc135262958e27059e03446a483031c65178604993151c2a25ec3838709237639442f0873304f238ca4bdc7070e1246ec728843f08da39222f0c04b06061762167c1810a56398c043804b0e0e1c2c72b82cf01a203247198d89011a0d547138645072a25ec99b85e098eb175463a45e181a238cc0648d8906aa389c0568e631c2a087414f87ab10da1e6c2f085d72725178605680610e0e1c2c93c80751899177670a8e630d621aa4383870b1ca218641e2c5e318e90d56181935a859f14ac72b81810a56398c240808700c2079c18080bb0eae21fc3bd87a90ffe0b3c9a68d9d1c4d0b3e0c0852b1cc6120404381e700c20c0405d875710fe1ea470a82cf1c4e19141ca821d053d0b3e2958e150302398c240808703ce018418080bb0a4e14bc7218e3304f2024418080bb0eb221b43cd875510fa) (ReplayFast.packedGroup 6 0x87404480610ba249ec93c847f0f3e36e4414835924cd08ee2188e2f1c5a4bfc6d7823b01164a8c90784cd0871486e02580c69b6736cc6da52179a9236b2907ce1b0476087493d452998b6038402587091b8e37446e78dc301a209e4294858509de36946cbc1eb1a9114a6070804b0bc237140458dc701a206046eb92691b2d14962948523231505f602587090e16149404781a3004a05f4905c30d018d05f6292920d1b3210c42e98c5b02fa0c2c3d38e2f1b3738446d98db69b330384025870913f316040c045d38096033c06892750ba51e9e1ef847d0116316c384870b011e012c0d180d5241a018405d87550eae1d6443e887f10da1cfc39787710f361e9c4fc8d8f9b564a8409549f98e121c2c047804b0346039c06a920d00c2087400b803d1b36363c13c8359241d1e9e384870b011e012c0d180e71c36366494c8e048a4b10c407087090e0e371c6e882f301161e9c18686830ba217e46ec85250fdb07840c091931b7d1e9e21880e11b8e012c384858101c2370c13c817d0616371410e847d01160bcc0688061030202ec3aa875910fa21b43de879b0fda0c820bec4170d621aa4383817c8bb30be41798e1a88631a3c02587a7269a0c1421885d88f4f038402587090e0e1c2c3d389f9012646ec902c46b1b9e00cc0d149f98f4e1a3c3ca80e12652012c03087090e1627e4047920d034610c4012803301aa0c0c9028585099a393490b86451c22393c6db821d06b2482c0965217a41a38946d681eb240539360308dbd1c56386472a81eb06b20874726920b8ee6216c3ce921b04c5481618180e1030237a43ff92038e121c2c047804b0346035490680e12652018404584810c8a38146d6835902521dcc42d875b0176033c0648de1248235fa6f4c0e103021c24385808f0096068c06a920d00c238ac7318e4d01124e543b9885b0eb637a405d49f981c2012c6e791ff00de37ba3d3c7090096160434780e100961c2438389f9012611ac01991f50f4d27e634784170f2a0384994804b0e7627e4218830326ce022490287090e16023c02581a301aa483407081811b7a37d470c8359254637a606780c91bd110c6384870b086147fe07093749cbf022495145d981c24ca40258ddb0bb24b5a3ffc7210ffd394e1ac87369c9b01846de8e031c31392e0f58dbd1b6e39263228dac9c070d640944de99be249046c64d939c56178c70249f981c21e9e6ed866f8e42375a295c2f905fa3812218c08f0346009406343afa46e1cfa0c0c1eb03de36e49068dd681c31c2438581810a560382071c14d06e9038607080d1075e033c07193110cdd038e07080c9075e033c9828d9301c203249b480cf260a0ebc975804b03021e9c218806f01c51e9e38486b10d52105c2f1861913f2038a1d7c0e101a2060402587090e161a3c1d7852b872a2bf407081810e121c2c03a8c44877748f43f7423b9c5e11fc71940e1847603840c087090e2a1c1c38583bb0a564e543bd839518ce19cc731919307ae37c439cc3c7186914ae1dd87a70a561ce41dd80e10302012c38486b50d521c5438583951c06464c1eb8dff186a0dd41e392731bd1380e701870b0e1206041dd83950e72385413c8afc9c0708ec39c92a504f20eec1ca870b03021c2457e452b8e720eec11d848308fa03840c083950a560a3c384870b1cae11c41738d891a9b0b045b64739847603840258d4d061a1ce42ec847d1c5d3536070823b0302012c38486b50d521c546a68e2d24de11fc719919324e60f5c1ba8dffa6424a426a6c23b01c2120c2958e32877708ec070818107764e543bd87a9090a120429587fe92f70f1c94847ff8e121c1c93647a98e121c547158e6301224c548c98e1907ae37c413c83c716191dee9388e38877708ec02585e10ef64aec23f83ba8ef7120c1ddc52b1c4d0ebe2f08e1a847708ec0c08087009601840f383af269a0bcc05d875710fe1dec3d487ff077635344bd82f303ce021c38487070e160e5463389690312061c00880d901b6069414c82bb05820af494e8dff25a61c843228e5124e6393a4bdcd4d0776079c043806104760ebc9a682f301761d6443687f10eae21fc3ff87a90ef6060402587090e0e1c2c1ca8c6712d206240c38013002203640d2829905760b0415e8dff0e4219b4729897a9bff368c6c68e0300b202a26a6c3af269a353470f4de780da17fc21b4d4d875e4d341dd81e7010e018411d80e105e602ec3ab887f0ef606040bb804b0e121c546a6932125220f5c8c9814d262535369a680870e120d4c1b093671b5a161406d8e488777079c043823b075e0bcc1dd87a7861a01b40c0804b242d0eee186934d0e0e1a0c8fd85d10bf2388c96e8e28875f079c11d808700c21e9c3ca80bb0eaa1d5c43e887f0e7e1dec3d48d4d075e06043ca81e7010e1c24383870b072a319c0c4801105320b0494e83bb255238621ddc1e7010e06041ca81890006018413c8076875f35340f3808700c21e9c3ca80bb0eb221b43b883af1c3249141dd43af9a9a079c04380610f4e1e5405d875510fa1ef411d818104f237fc1d78de70186174472587090e0e1c2c3368c6707620c82725c23b04f2021c03080bb0eaa21f439f91ff1caa49648cb807b1c9a112421b935b1cbd37fe6a687a7030238ac95d84571c9637fa6f3c09101761d5443e87bd0e0e1c2c2ef921506a6))) (q (ReplayFast.packedGroup 6 0x1eb470c8dab254e367403180db10fe1dbc09547ad872a01bc383870b00ca0d646de8d8f1bfa36c46ce92e710fe30f43ab83cb0176369c0658081009a35d23d4c45b1ca237fc39083cb1c81116e2968df906b2385204bc3950e121c1c3858929125a2f2c5e984590a5a363c322845b01b63864731821d0b0a133416781310ee61dc442d886d0e6a1eb43be80170532060c01c80970576069471a446b8d521a3c35886190ef64dd435a82e106ea1c2c1ca846b1c2236dc72d929706b22f42235c77b0d1e11ac9ba47a794be0ed453a43c58e0e1c2c1ac8db51b7a363c1e2479780961c1c3858d5b1aa64cdc6b7477b8d1e4dd4170852b00961c246ae8e251c0a36b47158069090235ec2c284cd059e464c6f080cb1afe1c7e02680808bbb38ac6a387090d621aa4383870b1c4618646c98bd1182e30a4292c393071e14bc293871d0c8618fc8c544358e3e0e341c8852487b31ad4354837500961c243858d5b1aa646649b642e185c21a3c9ba843502960b8434793750bba10d42959273082e4dd4927877b0ffe0e5493987090e0e1c2c240864512f2319c2968d9d1bda21fc3ab80bb01960f646c4477b872a49cc20b87090e1637c46d0928507b229ec3b3c1a91b19177635486b10c3201ac384870b072a11ac7088e4f1cb6178c39089771cae0c942c28c3b076a04ec5e8446b8e1216041ca846b0c8a1c842ee446b8d521ac430c8e551cc614b434a846a8ba7054471d446b8e121c2c1ca872118ca38642ed8e64886b012c38486b10d521c1c3858d5b1ace35bc1ca864518ce46649398619078a3592218c1511c790b860258d5d029638943478e2b09023814032804b1aba14ac9278de105c202ec0658d7f07b30134035808085c338ac2408e0500ca1c243ac886d0fe24d9c93985851c4613341ef8d93085908ee71d817d8a5a38f2072c85b0ecd038603080bb00c21d64436877126a204a2025c43101c2012c38480e502fa4d342ec92e513f21c1c38491bb01260384025870b240a1c1c384809300961c2c170823b01c2012c03087091b8e36949278ddb01a2121405d875910da1fc49a283d907c6373421f8425099a13542c28dd685c30384030920d1b8e493c6ed80d1090a02ec3aa887d0e7e4d141f1936e82fb36642188c5b0e0e1c2407291bb08ae03840be926f1b9e383c068920d1b6505f621880e50e0e1c24049804b0e1605f411dc1a3006611aa0becc5b02fa115c07080611bb6371c6e19293090a034413c934507c6373421f93710e5a003412e417d8e0e1c248dd80e10096018412f934500660f8c8fa8dcd1b8e373c6e18dc5008210fc068827900f61cfc43e879724f2176c3438dd881cb0384994817d01ca4d348ff920d1c9605f4072934d23fe1c24385808f0096068c07380d5006610c42e9920d257a08ec0308071086a393c6db8e2501120b8405d93950ef6395a170c06d00c21d64436877105c110d60be80e5269a47fc384870b011e012c0d180e701aa00cc21885d3241a0384994866f257a08ec0308071011610d405d873b08fe1204731877b8b0a464c26f816c886b0384994934d1b1e01b4030875910da1dc421a86451c460b86170812a886b1d6443687710eaa21f439f806d00c2368c72a803d00ee04ac14284cd1cca17fc21a40e581c2012c38489f9086205f411d879501ca174c906877b1b3649ba3bdc17d0f2a10c411d80e501c24ca43d3828f0fda1dec23f848108b21ea23f6d2e10576022c384870b011e012c0d180d5245e06942e9920d00c202ec3aa875910fa21b43a5873f0ee236443f6939f013635f403b82df259d1fb604587ec9b2301846d78e031c0d1e9e384870b011e012c0d180d50066009490692031c990396070804b1bb647fc6e38dd11b9e370c045848101ca07ac0c092731b49039613c80d10122038403087070e1602ec3aa875910fa21b439f879b01ca36941ac825b042e3832072c27901a203843d380e5253236423d3c06f01220384030829100ee370401c8041044600dc1f08dcc847705f421880e1265208ec9a691ff241a174c725870900964af42c087a69b2b0f1c10347a7a3fe1c24385808f0096068c06a920d082e1cec070932900c21e9c04580bb0eb221b43b88d8f1b2a19146fa812a9b2b01846ca8e269b1f39246de47a780c238946db8e570112135492d466f9c5e386c3228e3884773664384804b0b0205f43ca84310476023c90685d30e121c2c02581a301aa105c39d80611b3e02ec3ac886d0ee2363c0be84310f2a08ec9068d9f0e121c2c047804b034603542e984170e7619bc3d392e10fdb0aec3f64d9f8d661aa420b84fd0d6218640458e5b1b6e395c94b84d513d11fb613c806124111e9e71792ff1b5e367c04592a28cdf08ec2e984170e7601843d393671bd238bc044821d252e473211dc4170e7603843848ddb1ba2370c3f6808b01c2371c0688e590cdd05f6070804b02fa08ec036830d23f6373c294c08f018d08ee0be843101c21c24294920d047607ac0f081812326369a11dc70900961604218817d0a52023c02585d30e121c2c0d1802524360c2c0198c5b00c208ec7038e051c1e4e7c70a808908664a942fb80bb1c2e1d54142922a847710c40be8529011e483402585d30e121c2c0d1802524360c2c06a803318b608ec13c92171c5a10cc6dc8d491b6d38b66a48db49b73) (q (ReplayFast.packedGroup 6 0x1c2c15c8223042e009c00f85e105c202040258d5b1aae4a6c9588065078e4ea2170c027003e012c0408d5e85330244185870b23f906be0f380970d6a1aa438382e1018a1a0c2e882991c2238941e281f303ea0dd46db81af1cad0f160258d6701821c541eb83559bd61c7c3cb42998e0e0b8406286830d6a1aa438586b3053207cc0fa837506aa0f141ca83d902ca471c27b82111bfe14b422d8e5d17aa45945e443c58182012c38f8d5c86ab025c3d483c506a90a6617080c1012e1ad4354871507ae10c40fd8375053217741ca871f00961c2c6ad8d5f1aae354c1e38359178517760fd86870e710a6638a809707ae1ad435482e10e0e0314341843103f60dd46ff85d118b6079c04387170e160b9c0ea86870e720e542ee82991bbe37dc6be429980ca087414c927904c609ec1ac8dba85330874032879f0f3620a4436875d0f560a7c14c845905824b2c05d45dd8d6a1aa41ba870b1c0e378c97f85dd1b011ce662d8e1b1c0a37846d68e2900ca0f1c069835904f638022e9c2e70096357439d8d5e88631c5404b83d70ba610c470a852d0e710b8604b804b05c2359c3d6890d82c638ea3d6ce25072a38bc384871507ae37ac1e385810e121c2c61a8e570ada30da3cbce251c5e1c2c6fd42e1812e1e5c3d6890d05c21c248c9852d12f3058c71e49298e2a058c1e9490d8e12464c04b804b07b246640a6817c878b0e5404b8c5b03ce021c38487070e160b9c3f683c5058203345b6890d16e614b422c8e150176087491c47ed80961c2438591991a9a353a1aac7092326012c6af83551c651eb638491930f53389c296817d0096058c6ae4797812e1c2438a870b07ae1e5c7028e071bbe0e541e38c350a5a160470a47978e121604218473b80961c2c6ab8df71a9d1c763ad80ba8863019438a809707ae316c0f380870e0e1c2c2e9871d0e760e543ca87390a5a37b41e380d3187a116405d875b10b61f44709843108b51ce638a83d70d6a1aa439c47958d6a1aa471987678a5a1ce60be87391bfd1cee04a871507ae1ad43548e1b1bc236144bd817d0e7305441ba471d8e2e1c2c17381d50e3a0e5439c873b0a5a37b46fb8d888e771c243858c3516da0f1c1608d788e731c243858de31b0238cc0d4852d14f51c763848e1b1afe378471381a9078e14b454545d380961c243858d5d1abe355c8cc83950e710f166c483558a5a0b860b1817d8d6a1aa438a836d07a637fa04bc7070e16025c05e80c503b605f46e88dc30116019417e868f26ea376c9a58355056a12046e08d770576011417080cb0e424d720bec097018a02f402586b50d521c1c385868f02fa359c70883c506ea36dc1ac85d31c4a1fb415c45d39cb61ac435487070e160e545e9866d17a21a5430843c582fa012c2e98d6682fb1a3c3ca8097018a02f4383870b02fa07d41e2934b06aa0ae43f680870096356c6b78d571ab2353c0328481008a11ae065928a878b025c0be81f50d6a1aa423583750d1e03043cb871f0d6a1aa41ba87970e2e1c1c38581d5078a0e5438e864525ce2a0461e930925991c763858e191be236346de83590bbb06a452f43c58e121c1c3858e2b1a8e38146bf8dad1bc20d640d48a6914be1494538417d8d6a1aa423583750d1e05f420b8097018a02f4383870b03fa0f1415c87ed0ef50f169b383950f520f12235c68f02fa105c04b80c5017a1c1c38581f303f61dec94285dd003e013415c846a8bbb0304040446b8e121c2c9b3839508d639443908a7b0ece37c2235c7070e1614b46d08ded1b1219140d48a80878b1c24383870b17a62f2c3228da0835f0d6406d82fd00ca1c243858395043a2f2c13185750f5a1e7a0bec6a9012e49443588619018a02f435a87070e1606bc04b92510f2a1aa435886190e7649f404381db018a02f438b86b50e0e1c2c0be83750e3a07d449483c5051e4d2c1aa82b50572075415d82170bba25e47078dab1bbe4da46f983df01b606a402280cb002e11ac04d497986b236d46d38da91aea1a542f180cb1b7609dc90a45dd8bba25e470785d50d2a385a4bcc5dd0d2a4a7a2eec7090e162f4460b817f14dd0f1635486b10c321c1c38585dd0d2a0f147078e051c2e0e543228c7492531aa435886190e2e1c243858e191b7a395434a83591cca176c5e88c1726c205fc1aa81d514dd1c7635a86a902fa0dd404b925103fa1a5438e845b042237fa0bec6a9012e494435a871503e607ec3bd815106da0f540be8dfe835f384472d929712520dd46db835917a20e541d88e25035e2f8a494c1fb24010f161ac83c5072a36b22eec7070e1617743ffc39526611e5e0258d5d072a1e5a3f6c027003e020238ec6a90d621864384871d1c32383c70a8e170a5a175460b471d8d661aa427e87090e3a305c603929f1bea395238ec7070e1614b429785271cc6352c94f8c2917a2190c31f838f87260e3c38e918a812f1c2c04b8707012239823bdc04b1ade14ae3908d6a88d738fc3a742e1a512027a04bc09705c2079c9ba42e183ce07ac0c08da524e6494204bd24f05c21a3c9ba877b08d61ad435483750a561c24383870b072a025c7088db71cb6019410e80db06b22f4c390866d1cae098c2c2879f099a1eb641487750261025e1ca86b50d520dd429587090e0e1c2c04b87ad18ce363c32283591c311eb61ca8797012e1c2422d8585099a) (ReplayFast.packedGroup 6 0x2ec21880cd1b0510c67198e3109a23024608423b841e0f6411d8096841f057404b804b041e058c6b382e1811607c491781bf034a4904906804b0e12357c6a992b31a9e3544179806303d6010c170809b0e9a21fc3ab80bb08fe464c6b542e180960aec16092e11ab9083e218806d012e0b840258d67041e0202170c431012e057438a83d7269a176421a820f05c110d6045920d0096357c94d8d531aae018c0f583c7086a354406b845b03f235ac23f80bb0eaa1d6443e886d0f161dc4105812902560d4c2b58dfe88b7012c9068d5300c6022c384922f034a081c3c7879110da216c3b8875b025602ec266847f0b0a35aa21ac04b1aba357c6a187090e164b640738d4f05ce47d416092ef16fa07e45b386410c8e10d46b54431812e012c218823b1acd10c604b815d241a1ad435483750e2a0f5c11d8dff02ee067c22c808b18b648340be804b1ab6357c94d8d531aae0d640f583c701762b9c3ac92b110da1dc496482cf81ae04a20aec15d00da025c90681770d6a1aa4218836f059d10c60ae806d012e05dc1bc82cf833e4c3c00f808102ba4d341674355811e07e4063415d812e023c384870b02ba07c40d1803106aa1c1c385932a86ab025c0ae920d0d6a1aa41ba81f1245e06fc0bb819f0d6a0d541a541af835e36c21ecc04b1ac10d560b182cf8096359c6ae86450d1e35ba14cce1f0c8a39020aec097241a1ad4354837502ba08ee8ca820f809e023c38b87090e164c320d7c3591c1505f603180651b5505760bb819f011e012c383870b1ace1a3c6b786451aba0c0c15c803123ea07e42954097812e4d340d78dd126ea47ec6e7847d07be083c0be934d249e36fc0f091fb1b9e019c6e282f91b8e034c05d875910da1dc43f8875510fa1e2c1e3871507ae0c340258d5500da1ad4354823b04420574134826b06de17441058153084e10b42838dd28477371c186934d1b8a370417282bd15a64b1c14085f91bb105768fd8dcf00ce0c340258d5500da0884134815d02a20d4c962420f835e025c9a6868f26e906be14c820f035e058c0a586b50d520dbc6ff92d5047506be14c820f035e24a2107c355072a06bc14c8097269a012c384870b1abe0b3c10783d915fa30d418b8b6d1ac20b94110843087b3012c8cf420f812e1c541e98431003e083a167c04b0e1235bc8c982ce841f4d341ec808d00da0c34218822105ca02a410780c68863012c8fd8d65061a01b438486a90e161acc134836125aa354c8cc8d6b09fa1db21ecc04b1abe1c2417391930fd90f160f980c686ab025c14c804b269a35740b18e1e85331c540d783d7012e4d34036804b05320d546b342e180da020215fc22104950a6604b81af0e2a0f5c14c806d057d0a669a6804b0e1635746af8d570ba60e5414c83c723f635943438d6d08ee30bc21e8d62835f025c036804b035e0afc6b341af8d1e025c03681af057f1c5c040804d00a611ea0d7d34d257a0c14036804b0d621c1c3858d6f1aba120432283951b3a21fc42c81af1aca1a5433c8d6d0ba209ac8cb82211ac6171c6ac85b518e506be240804b0d2a19e42ea8d6c81c74b0414f4097812e038c0becdcb0096058c6aa409781c6370c0328dd10116025c62d8dc70e2a0f5c6df81e101a60afc0be8ddb090206ba0bec0d3078e370c032931d0d6a1aa4170847d08b2373c4bd817d06a60dd4700927285c3022c06981e100ca0f1c383870b24ae0aec1708dc5071f02448c442e18096355403482c10e3e35da15fc09701c6370c62d8dc71b7e034c6e8808b03c201946eb9269035f02ec3aa887d0f7a4e840bec04b1aaa09cc9328dc081c71c2415f9193057e038c02583c481c706bc15f80970096038c4bc8d6a81c71ad4354852d02fa038c6ff42cf809614aa0d7c715012e0f4c15f81af02c61dea15fc1af012e316c0f380870d6a1aa438a87070e160f5c22d80bd018a0b3c7088e2f1cb637ac03283c701a60afc72b81fb06ea36dc976835917860e543398e252372495a167c45b018a02f438a809707ae06bc35a86a90e0e1c2c1ec81fb06ea0b3c15a82b908620b7c1708ddf1a8a378c6f88da71bba0d64139938b071d0b8615d86b50d520dd46ff8c5b03ce021c17083c701a64bb422c85271b56018c92b452780ca495a1c7cdff0a4e14bc385838f25d90b3e35a86a906ea1c541eb8c5b0e0e1c2c2ee82cf1bbe37846f88da706b21ffa167cdff0a4e14bc0f380870e160f1c06992ed08b2363c03180bb0eb6216c3e885e10c8a190c31f8d471c0a0d641678bc30da24dca2f0c1e71c3238ac1ac8e128bbb1c1c385866f269e4d8a1ecc715012e0f5c02583d90f2a357a22dc1af08b60afc7228e5688b7025c22d8e4507b10e3e321863f071e2f0a1ecc097035e0f643bd8525809a46521ecc71507ae1c5c0ea877b07b237c43908dec87b31c24383870b078e17741ec8d4b1b1206a45458a750a4a2a4a2eec7091cc6363429681a91515116e38a83d700961c246af83d90b0238ca218c0910e0e1c2c91d82b487b31ad435487668533012c383870b1ade35746ab8645072a4b7a0d7c1af05310f164868d66835f025c38381af01220c2c38582b50572088c17583c5042e009c62d86b50d5207cc34183750ba20b8438f81f503e6012c6ad8d6b2562354c032825d01b60d6499142998e0e0a640d743c5812e1c1c0d780910616))))) (q (q (q (ReplayFast.packedGroup 6 0x16426ebc323018d36ae2a98daa9ba704841a74dcd855219726e5d2f90dd5371e15483989b83158c4eb4dbf875624946dec2a91b770cc41cc4db984460aca6dbc08b011236b26dac87310a136ce04380850752080c0dc4db1a676207c6d7c8730ddd36b62cb864e9b57123429b4da980ca1fd4940921d1b4f4a0c006825c9b4b022c24088329b47157c2a54da187c246a23c9c5e910321e4a6cfc1eb03ce07bc8144d9d87be11146cdc427075e01ea6ccc1f5018d364e03184d510a646d40984d918362026a6c7c2f3078e0f026c6c04101a20a14225807a9b17169c32d4d89875e01e26c2cd83223e112488b4d83887e110c88d4d8183ee03b40cd453f8a7e1d9a6bec1eb06b204a26bdc0e703e206fc0cd4d7984960ccc1a54d7787c235d627791a8910b0af410d888490cf0bdc10e839506b2219a2e9c5af0ba5181e30086070d7935be04681d69adb0fb41f586bc81c7022417c839501c535ae1ac84352452096a1e7c3cf0e3535a60e68d509acf4bec14f486790ce0a7a6b2c48d0a61358e19783489ac31a4c38d4d5f8b42171a614cc290edd35761838328878b01ac1e24d5b8e9602726acc5210311355e1ca81e70305355619b839e9aa70ba41944d518d2e1c6a6a7c3db084935363ea87a09a97082404e92950f19351e43684149a8b0bc42eb86789a8713bc21b4c758b421982639c7650e9d319e91080fe98cb224407e4875a55a1d9492e887500f1316e3a08c29a52a027260bc03b00ed2f26095922904c527e68d9801692f71a4438d49798e7e14aa494c04901f924368d5824a91b704ac448d24d0ec1223626a8130911720cc9184889895a03fa3a9c7af0ea6210a443c4cd0ba20a62433c8670f55221617792630535220e8d685bc9103171420a487fa55a01fa43ec3e1082921d607f8503025521b61f383e50d7921ae03b92250ef51c16392870490d31eb441885888bbb0d1c2ee4867a56a072a1b9c395053d0dae1b586af06e5218e93f842681c301b407042e183de0b82430c0652429177e03285de90bf01bc8d8472d80ce1cb242ec1df249513ee08b84fa90b7022499e485985e64e82230c08b08c1215e03392b890a711fc93b484da2ce458a167c1df059d02060378080909701bc063484983be3882423c1df24a5210e04288da80f7018403d407780c201da03ec06100f901e6030807880ff018403f45bb8d8216ea2dec6c10b79060e043818284b7019412d409f810a027a050c08501410a6e044829a830b021c0c24189810e0622214c0670851109e03384268137021404d445f8116117a212c067084910b6033842c8857019c2154187810e061a131c06504c50976032825c84c30194130413180c604c2095c063025504b6031812c825f018c097412980c604a222ec08b08b90276042809c896b1b0c25a44b38d8612ca258c6c309610a7e044829e8ddb1afc37646f18d7e1bc2257c6c3095d16fe36085be8b6f1b042db45b98d8216e241ec87510cd205643a88148f4721d43d1483b90ea20ea3d4c8850f51087e442821e8f6722143d94785910a1e12398c86d0e611d964368764906721f46c5472b90fa1caa3fec87d10ad1f8e43e87fc8fc31f8c3f047cb8fc61f2a3ddc7e30f751e263f18788906320cc41848239066208a407c833101d1fee41987fa8f0f20cc3c3482990c2214a40cc861108d1fe643087f8900b218441e473591221cd23ffc89110991fc644888428fab1f5442f47ed8faa212a3f5c7d50fd51f9e414885c8fa720a442447d190b620623c8c85b0f211cbe43f872e8f6f21fc3f34713911a1c4a3d6c88b0e251ea644187128f3f2204389479b91121c4a3cbc8870e251a9e43586a68f2721a4353473590c61a9a10fc793043d005e39a80168e631cc400b472f8e5e005a395c72b002d178606780610bc11e561ca81e705f20f020e5c06503951dee06d8063248517660ee85d88ef301b49874773812247123b8c06d22f509a603682688cbb1c1c32e427180da09c2136c06d04d909ae036826a84df01b413742b981220ae2158c09105610ace04882b2856b024415a476d8122461a15bc091056d0e6e385839a8a8f1c242a346618e0e19822a4c7090a91152e384854a8a8b1c242a2443380de10ca0a0c06b028102a604680a88cbf1c1c32f46638e0e198a32dc7070cb50e76385839c87331c2c1cc4767811e45d20cec08f0339066e047819a8343023c0d0454d8e12153221bc06f086d1d7622b80968eb71b6c8e3475987d246a23abc06d22d51d560258d6a8e9b012c6b4473b8096359a39cc04b1ac91c7e0258d5c8e2b012c6a9466f80963542323c04b1a9d17869a480768bbb3a4c0d68e788bb3021c06c81a70305174e2d680368a5f21843db452b81a24a62293c6dd0df9116e179843981a60f1c18d443583ce01941ac933e8863069407e42e18aea4ba214cc06f087108ee92e87ce841f16042c1849d0a9506be41487d283474d5c3cf419f97960ec45ee41818ade2e8a0bec145069505763ea8804817721f43bc4097841e38ec04b920d041e08ec0f881770d6a1aa41b7819f01764d34384870b011e068c012803104d20c3414c40bb812e05dc35a86a9241a083c1b7819f0e2a05741e98dff08b208ec17087090e16023c0f881a301aa490404586b302fa06bc62d919302ca060438084f71b6204a43b9885b0eb6) (q (ReplayFast.packedGroup 6 0xac28e6c62322c243dc2f19154a38f165c8c251c5a3061bb28cfc06b233d381624e8e04a373165c2de51b180ba351a8d5d16f074e4be26c4cd890849467e03784f49fe30bc417a8ff0a33314b422e518b8582026c9929334a313182c13851878efe1d4404e517b83ca036c0c1517590621eb28b5c0c9007608540d2809c9113012444451658cba46ea8b1c46d1ead1d8e22484ad0ec601e28adc0d701b63d123b1c76301fd446e07991f2a22f1cbc3a0502980c6496a7e2c0d7035a07940c193650255399602e80369cc7086c16293349cc316a472dc6e30d793966177821b057a0a6a725c4850baa109a724c1f701da0502723c4df086d39060ef925f025d387e2ab8589105a20bc4048873096a12c421e869d0dd5381e3258ddd851e0e626dfc337073136de2b380a703b128a64478722943729e41d48c30941b16542dc49fb8916140425849e9906222624ebc38725e5269636f8639124b1c9437f4855893a151a41ac0e703351ace41a86b310a920d641a86b38d66381c4188ddd145213fc4f48a0c906b381c50d89d70d8620d449287ac906b20d435948c98d5e477241aca0d0e1e381c4fd88c91bba28a40438085106a36cc0dc89a503fe1c9c720483589fe381c6ee8a290f1220d44f4c51b13d2288e2b7858894373774514851d0d6525d63c2882c924b27ec4648ddd14520ea41d583a51b7e2694492897514460e141988db70692091450d4e0793f6387c4644dbf93f623241d28dbf12e93706354871a93f71acc6e089fb141a13fc043808b0aa215b46fe8df7903a381a6e0c5610e12377472b8a288d67377451487250d65270e1f484328d67270c3598e4b1b811ace6fb8e4713ae130c359871a9c8f270c72389fb0e121c6a720c38507a937de6fb89d7081a286c72084c107ea37745148e490e361c1c3548a230dfa19942cb8db70c3616dc72ac83b10a139266ee8725145137de72080f9138637745148e4b141a155c2868df713f61c2472b4e47810e022c7248daa9c83270c72089d7141a14347258ddd1452396450d83fb1caa391c72b4e59938639044eb8e4b1cb2396c72a85c69cb7377431c8a289cb3377451486b11caf1c9438d4e55938639044eb8a0d0a1a11b4045808508ee3f12728c6b90b99393640787ac9c9337745148e4d07ea0fec7248a1a9c9b154c40f880b1bba39345144e4b9c962832726d1bf13d21b741c387009c97021c0458e4b1b563932727c6dd239d392e7258e4d8abe27ea725c81d105a14342a7856d0b11392631c85c70d561bf2720c5631be627ec04580850996131424a89e90aea39042be915b08e63f1a720c507141938d62b68e318aa2162a6f9c55d092e13126eecddd10e238c26eecddd143648646f98a231bff19946db4df3903a021c0458dff0e1a39246ff8ddd143619a4492870d0e0e20746f98e4113f61c6c3c28729141a26946d988c91c6638d2720c087011637f45064dff9bfe283270ac7070e3537fe40e87c91072377450d8df3010e02246ff8e150e2215442ac855713f623244eb84671c82368c264819307ea25d44e183970c521a8c2db4e159bfe1c1c40e87850d7e021c04587a91bfa27ec70a89250e361ca44d28db3074223244ba82a903260e726ffc81d010e022c2a78dfe9c9328346ffc55f1bfd391640488390b6e1a842574e41810e022c2448497092a27ec4f485398aea14e26eecddd141938fe24b84c89c6b0ec44ba4dfb848a0d3a6eec08b1c6221c440e80871be637ec4eb8dab13f6155c28788791062157c71a8e15124a377446483a512ea091471ec331069d37760538ddc9c2b0eac1d18e15119138ee0c9839a9c6b38d41fa808b1c6221c440e80871be637ec4eb8dab13f6155c35f87a91c7624943338a230b42119c2e386870cb538ee0458e3110e220740438df31bf6275c6d589fb0abe155c43c883110121f243c280891c7623240538e331bbe25d435283969c7736cc4d282451c730e0c1a84e35811638c4438881d010e37cc6fd89d71b5627ec38485570a1e21bc447921910121f243c28089095e122435086a50abe38a4511864f0e1e199c1cb892512ea1c6c71988c91b661ca44d24e338abe029c0c981d69c53157c36385a108ce1514714865a9bf7021c0458e351bf637f44fd855d1c6538d62a7855113f6125c719c40d099138c64e186c7141a144c3774e2f827638b637284fc9c571b941b74e298cd615a43914e278f3620a43274e25892a1312710c32f069937ce6f98e2113ae155c5064e21824238844644e23881a1732710cdf31c3f15645064e1b8dca04ec1b74e1985520e7a6f9cdf31419385e2d0865a9c2b25d4708c1931c1f0cc41cd4df38236275c28780f91bd603e408d89d70a1e383c6fb89fb011602242c485691be621c43c287c91012486425886a10d4a3844387864f1446384e2af84670a8938460438085011206ec1cb88c912ea15847024df3823637cc4eb4e0f9bee27ec244849d096227a4706c8090ade381e41685889c0b064c2a34e03a3821bba700c5a5006d37fe4fd8dfd8ada14d26fdc0870116122424b853713f537e640788790ddd37de043808b1b56123440f8df5901612c26f9c50f1be31b1c3774ded8e521c6a6f5c82d105e20246f4c87309621a743774de38b4a168c01b4db38ab236ca6f0c7ff0f3d377e28784b101f237760ec8dd983fe) (ReplayFast.packedGroup 6 0xfc61f886bc8f630bdc131429b8116191410e829b04ba1f543d0429ba34e0a6c3d887d58faa19e28d3c319249e19e28bac70b0e3544b624a90778dca1af2838c3fb20db165c2db506186f247aa427c84f0c9140c61fd8e449fb7119c23d4e4d8dca13ca6eac335021e0d3a4f9c5510ada14c24f1c0a705cd25fe33483a704720c5c16c4977a25a3c7421f913692c33bac86c843f21b524d633685e8925b095c87149118e4e1bfa164d26903a30e0c0e8893513061afc4889273125a237c4b7927712c221c43d482c912d318bc4ae42c9811a024488082c91f6525862ab855112c222bc4b449658d7e144c2ac905e925b0e0c0e88911125a1f2c05f801b005a09a446f896504ae25dc3198973049608e4935903092cb2444046809121923e341608695219d24d60e88911125a0e0c00d802d0e4e24c449a86ff0c6e25dc31c89730496237c11c8257216924d605f86dd0db607544ef91a712ca25dc49a897f0d0619b489f49df812602443558660928308e42df493d93be15b44f149398db61bfa0e8c3bd03a124d62b7857513e524c605f890b805a09a20eac0bd0126023c35685830a9907460ea83830126023c4aa890b0746495c4a38931128222bc49c86c30aae1eb440791d1127a07444fd856901f2153435d834a83a3495c1d185570d861eb4407808d011e140424589ff03fe12c407c81d11156069c7ed4931811a023c49888ab24f224d24ffd1750b1524d649888ab128e154448592570746023404789390d86490c49e856703ae03e472689fa926305fc92189470aa214844859257074602f4047857f127a4cec2b588231baa1eb20eac1d524d91a9e35382cb901e12ba0ead27f05960ef41d186bf011a023c92b88ab24f6494c49c85570f5a203c10981d503a2158407c8930859749fc1d186bf070627fc3e5855905960ef492b89390f3e22bc40d894102fe4cec49e8935011a024404785191eea41b416082c520e241842b183cf129f49940b949358a2624d2466c1ff02dd0b2e2ac927f07461afc1c189ff0a1e0b2c46686cd0dde21c43d4866920ed233628785590d7e495c4a487a910e21bc431489348597024c0488c750a1e15640d283a30d7e023404792852512253c8b788710f52199c394871b119a41ac1658f70929f024c0488c75129e0a4c880862f12694a261d186bf0c364a2492b928b8f5221c43785289817e00b41348093012231d41d186bf011e45bc43887a90cce1ca4319871b144a233412b9064a50b156428783a30d7e4a143d4887122de2362942c093012231d43338902a4ff0ef44855271811a0244938527d8c56461293dc08d011e49e62b2812103ad49de8b8895ca4e7024c04886670cd225fc63a8972a49f1f9c97b5077877a2522466c55f1199417e6d78796a0b702f4049808f24be160c2a450058b2e16e24ffc093012d23364ff88cc9bd3155c35f850f0f5a1e5c4078de89c9f12342584931896212344a048af8126023c2ae84970a951bf631c86fc8bdf17bc35e47cb915e24c43e588af005602f40a090051c9e146c7fa50058e4e3fd2727c8af017a00ac0a087cb1c9e3fd61de89549fbf1e6c40285b68f9749cc457924f1fbe416c1d2854f24ee417c83b8ff5077a1f2a7fac0bd00560504049808f02fe3fd23e5c6bf0126024448588d924ae1e6c38988050f960e5c149900518ea19842d38949129a187411c8a0ca4ef24c445752759052192a939c8af24d224c2802c3bd129d3fd680292731fea1274271854ca4e715741de92529b3b11f46ce5271848a0ba26f0cde10c9549a60468091064e0b9a925c17f052641aa4ffc17f13fd41de1c1924aa0bf1c649834fdfa49e22bc7ef905b877a22aa7efc8af1fbe05240aa905f029e416a82fc02b017a050492f9005115d3f7e4578fdf017a00ac0a0925f200b0ef44a04ff5811a02441ca8f9f035a3fd2498c3bd12613f7e05e802b028249a4712924f115e02340478fdf029a417c1de92532009417e46188b70a1e41da7efc0bd005605049348e25249e22bc1de88ab24a605fc046808f20be3f7a82dc17f1fb70234047905b1ee206c47ed505fa0be06c47ba525781260244333866924ae253a937c0970e3549a693488af24db0ef44a34931876224c2934c02b017a03e40a0925f249e22bc08d83bd115624e44a0855902fe123428784b1100e206c931c56d0a65497e049808f24b712742a55259807601e49a08842a4af31d44a452539272143c4a350778122023c83b839521fd493e046808f24a6050c9275253811a023c928c11303a148ee39e84b0915f48ec4578113247622bc046808f249f159c0eb52418dba1c0291dd24124721ca491d814f07a9492e195834aa47748e4394923a9beb37d43cb52459c9a12ba6e5c6bf1b9548ee05e802b0282490491c92431306023404783d5028625bc91d9004a4871b7428d87270e0149064968383076a256291dc51312b948e64ac83b5125940168029077035a3ec2918c309045209aa917d39d244b4894094522ba43608843bc86e3065e0d2c0a1836ea4370c14907422f845e08c435e5217903a20b42c5521581120bbc97b520f844209aa395c06504321caa906c3cb0651481624083df0bc610b2901c0db2051215690f855f10a94806045847f106547fe17e81ef250547f606680d31cd947ee31e82b2a3eb0c0c16d91cf8446))) (q (ReplayFast.packedGroup 6 0x43543788879106216242a793118eaa25ea986cda50e7d4a9e9bb8798a4870bf46a450d58c86110c25d85b71af624dc0368347120a42e685c827504fe1a5486a50b9a17209e434a90c08c8716dc49b86431fe7144c286811b13b1190e25d8755126e01bc03690ef0d2a3fcc88f44bb8b6e35ec49b84bb0c8605847f588e122af144c286850713d6276437092b29fd710fc221914b22be11b496b915c8c8701b40378613089a112c222864291c3030403791530b061b8489f46438eaa01bc0b091450d164a9a25dc5b71af601bc32184bb089a23840b08159215923860b080cf08961134037806d21de451413e84771f7a00ec03b8741252a02740d2838311c112ee49b80c100de00948ab8feb0a26143422489d9228e12ec260811502b211b42c088cf215e368c101819b135a1ca48ba4feb80de05848aa46438b6e35ec21f84450886190c0b0914a8c87110c49b8d7b0b6e0584222847500da43dc3aa86170bc63fec8b04617944e387c37889d510f2045441888c70ab216222dbc93700da3fac30b843f088a110c7f79021201e11b423a901d08fa0f7c96b930d20460bfc2f19243144e18fc3218e1f0de22754438840d107216dc50c530d8eaa3fea984c05f03be492296bc3df08fa03042e885830b02133429092d70859185e7f5875500de01b47f69019089609f480484750c2e406c7fdc68b0e35185e037901900da3fb433585d711fe184e30b86ab0c253fae3aa89371fd63fec27f85130a1a141c4ec89eb2023158c712500b88e23d527fdc06d00de3fb434a8ffd1fe709e430d89050de221e441885890a9e25ea7f5c755087e3f7634a86910d0e01b48998feb20223fec06882791fba40048054fdd80da3fac2f182ff090a01ac7ea80c30182017c012802701160f7c921863d0c8a3fcc15982bb24121c6c87c81e50ace06747ee500188de25ea6bdc75500de35ec801843f088a400489990069af74c240ad875500de4c346bd9131087e449c899c691254d35ee037930d0eaa030422184492266449423684750d22083c8ba8d7aa61b4c34226844322694c36898844522794c26035806902e64c2449b806f0a3e12fc986912ba256112c21f9134a2574494222912aa61b01b434a930d25fe10fc988530d80d201bc34389770d2a03048978583225144be037806d00d6017c21f804121b6410c84f910d05fe033c0ef80770e7e1d043a38da5252a1f14897832108e2080c04e8faca61313fc28c92fb088a10fc3aa806d26124c3434a929711024c4686c930f84f2442a440c0290032220294bd0bf252d4c3603690e3225609e423a8d5122254c2649b9307920a387c4755305a526003c21652fb8eaa01bc89984e125f54bfe037806d21b609f494c869522694bee060858100de01b486d855f21f225ec6a8868b226a185c94c91370bae23fa97cc085007602743a7874b255a4974419807704aa04a2639c1b118e5417697c905d035a3e0297cc1b1034e3dca34fc6a50d3e135a977c55f25994bb639f92eba49a35f2974c6330dc24a72973c6c70e454b96233865aa5c70d6417e8e40a5bf0d6409752dd899a160a96cc5410b01491e04583df248d4b5e9bc845ca5ab12dc28f52d38aca4e62967c3df08b9480e0f29202a59b0304012918d033903f624684af100e206c29981a701f91d5606080690e1216043aa4eb3a59a39b40d68eb2a59b06c40d38e6a98e7027463980fea5970bfc1788f1d0d123c12964d11700f14b1e404882d0aae162a962c015000a366a960c06f00d2189c2108f2e928319a44a052bd891647b249dc0c10b05244631b893a86ff1b7c1bf8910a577122c25752b9a572140428689b4a57326f428189e091c32384060806f042a228c10190ac9e7f01bc0348f3f0bc63caa89fc0c100de01ac2c1913f0b014ace037806b092a13e24f3c7b7080124de1c3893700d24acc78c8937256601ac03784f5227644cc823844309a626d249dc9e71276095c47752b3818201bc03585830b021b7489fc49d09f143e638491d2934712f438d494b80d601a41ac8eae926f146c49b86fb018201b42c190e1126e252c06085830df601bc34391330bc644fa4a5c9370df6030428e851b0b0600a400c86370c7227044ea8a19082a0fec8944937870e146c28e84ff25624adc4d189371295268e95b80c10a36160c28e84ff25661c9c4d192b90dae108487c52b9876a26124d1c3b513454ade36d89248e4f2444357872707aa056c8ee50f98182160c03689e113ce27342ab85891056223c39185e30baa43e2959c06f22654ac6036806b06d54aa61398f0ea54f11d438d52a59d8a09ec76452a184fa0a14844529f9ffe3a2c13e8fe6a3b7476c257529780da01a477590cf04fe42d285fc27904ea42fa4a1c2451ca20d2249bc933128624ec94b8936a53b01bc036929b8b3e185294cc06f00d23c4c13c910ca52f155c24591ed0b1220444154d8f83c2363a949c2f11b514a4617888608e5b1cb412e52898d6e1aec1195285857249fe19b839aa4f30f6c21d8424a4ef0864939c2ff04b9131e0108029005e00d48b684c6a4db17fc907526ba13609e4848525781b206b40c2525385ea0334941524fa3e209a2921c45f0cf21f9c401518b872a0b049218183000600448c552438f021dfc3d7875110b6001404d51a78a5a06228c5c2ef23151f560f280db0261) (q (ReplayFast.packedGroup 6 0x467c49d806f00da01ac02f9015223e414c8778ee101a207b413c82f108da11dc8a78fbd011611fc90482cd0ff524ee037844d088624ec4f08f410b0e40640ac90ae9277110c037806d00d61344283903f127640e27a0c06f00da278448885871fda05648474f3f9e6601bc79384550ad2467c036806b1e7e44c482290df221e23be26a827911dd3cfe03784550ad2467c036806b0886410c86d929909a223ba799c06f00d23ccc1ec8f131e2e11044bd8f1a9e673fc479384550ad2467c03680691e6605647a084cf1e7e278448885871d893d06037806b00d23d02799c06f00da01ac034805f1e1a3cac7568ef3090607b47f98f3d087a176c13d8f2308da11dc7998e7b10a603349494ff380d21d344bd4ff188aa15a48cf806f00da01ac0348e911d1a3a0c7448e9509aa110474c891193c2144c4f5838112213d067548ecf09a2161c4f04f3f80d2133c22089e10b0e3b52793c4bd1aa13b867709145089a451a770c44908964552727c43f088a110c8a54a29843a2182503c2f725192756025897a9347142c28189d891c30b34421934100ed22fe1ac88468ff70d1c86347558c4623fa25ec06900524d143ae873a8977154c72744558976115449b8a1311c2268c27f84bd1416108431186c913c21bac43888090eaa10fc27f8519139e12d42ad8113117d1d564d184bb02c2115449b8a13097a282c31189a309fe1b24375886f111e238403680691dd6178c39144bd9346238422a84bb005200643fd8a2908aa12ec47089a30ff627543aa80691dc23c443198a0707f612f44e74ee1897605844d147fb93aa24dc03487fb02c23b4e78d843d1e211fee509806902c212fc78d87fb0a3d275649b806f005200644ea8161225612fc28f92e908292756014801913aa28a625f86330829275621f806d11ea058486c8695261d268e4d189d48bcb24dc50985e50bc6287e3758a2910dd27564708455126e284c0368069139e14444ea8ef3143e3c8c21e83fb1e7a3b4c5034a1f88aa24dc50989cf0a2201a44ea8f3b11c200a400c841500da01a4779846d1e66287c769c6870c663cfc5054a1f80da01a47798f3d25ae176c50549d588aa24dc50989cf0a2223843aa806f00da111450c89d51fd6282c23a8ffb23992756440806d13a92866222843f00da452c87486951276360a3fdc6230ff5238622a8937142612ec4d189cf0a2223840b092fb0a3d238649b8a1300de01a4795913114324554470862314152866036834713ab42e447a49a3823612ea4a8c871101212d225dc45509762544034806f1d2201b47f6869512763ff24a8c06f202e030480c89371426188c3148a0b140e4ba42c144bb80d219bc22a806d097610fc2228951201e3fbc810846d08ea407496b8a0b0bc63fec8114951897610fc034866f1fb924ee13c88f48c8706a497c44bb926e12ec034806d1d12115450986431d32176c3fdc62914164ba4503464388aa01a425d8e8d099a01a40368e8900de01ac34388cf1d363a1c2f1816714161b8430c86b709f1138639e86ea897701a449d8e9688ab0304037806d00d601a402f84bb126e190c22a8e911d1a3a0c74b8e9502ce3a1c0ef84e10a3e15fc2b18521092e13242368477081a3a4c733808b08fa0f7c3fd845d01961a54343815d1d163fc43af44e180d23a540368e891d2e01bc748893700520064266851909c2233c74c843d0bb63a3c20a929d1345233e03580691d06077c0368e8900de3a4402f86950d0e3a2c74d8ff101a612142f188a1085a003c009902891431fcc94091b32506002c09547fb80d201b4744806f1d223a6496b85db1432289a22ac643097601bc03484551e2605847954643926e12ec060806f00da01ac03484ff0a261434283915713b227ac51384f5256616043728df312a2115477782571209115649b8ff308a9185e7a0843d1e4d115625d875500d2190c4ea8f1b12f611542a791c288ab24dc25d88cf0c8601a44ea8f1b0d2a3c14069806d1dd61a1c78e85e3090a4b2c0358ea503be3c64060805f0c2e1bc441f88a10ff611541ed928325024b74216464382c2190c25d8069068e3b8230bc9370976233c321806d00d601a402f8eeb1d4a077c4ea86f11e362284343869525963c7478284850bc6034c97b86170fce18cc33c8a1f1c3f165c33285b893ab01a425d8f1700da3bac49b8029003210f42ed8f11097e147c20a92e91347289c70f89d48c8712ec49b86431fe6233e03488cf1e2e056c76548cf82c20564769464389761d5449b806d00d2190c467868b0d1e435477b8f0f04e624142898f3d13464c1a86ac23508824c4413b90d5120a18a447c93138b3e1722988c06d00d23bcc0b08eea919f01bc03680690c264c4c34b88cf1dd63c6c86ac5db21a9233e3aa893702c2233a50cc6230c522862467c71b0ace0e0c98888cea62b1adc35584f8a62701b40378613126e01a444e816126222414513862725534aa477b531180da01bc30980690a26473479e8ef321ab09dc47f464389761a1c34a864302c2227225ec4bd12f52276036806b00d23bac7528f1d1e0a08640ef84850bc609cc069889d252135ee2b1897a8c8712ec34a89370c8635ec289850d13b135ee03680691de63c341399306935b1fec43c48cf919e080c4d646438ac64c422dbc35912a112ee6bd85b702c212ec30d86430886) (ReplayFast.packedGroup 6 0x15ac38d90f90ace22ea21cc1b12426236a16ed149089645620dfc06900de01ac75481591e2611540df8ecf03be035c09587750f8a1dbc034806f1d9e24a416e8043009239dc23b8f1e85bb4a54034806f00d63aa406b806d1dde017c46d8e7708ee3c7c23882dd1e523bfc1ee8e8a85bb006405482bb00da01bc0348eef1d1e0b7476e8f0904e60bc421c48db8362236a747c0191d1b0b7c0544929a4424a54034806f00d63aa476780d7034a3a1c73b847712523c7a745c089043a1cba743c04311b7032c04e41bf80de01a40df81671e550f363728374837f0f34288850d09fe06fc2b4919f25710f36034806f00d613fc07c80c1004a3a1c46d8e77079a3af40ce81c102d90f36034806f01f23a1c46d8e770e723a2c74684790e360f348ce4e8d80d201ac27f80f902d93a2e034806f00d63aa406b81e502561dbc910923d11b639dc0d280ff030a012478f84731e5214b479680c10b01236e034806f00d63aa406b8e8b1d7a079446d8e829d17010c034806f00d63aa406b806d1dde0304012819d034a03fc97587609d0f13fc037806b1be6273427a8569126e3a164e7851313b13a0e02181ad01fd37ae3b2877c9af749746be498f8362352a47cc043019631ca22ac4cd00d201bc0358ea91e261ce422a8f2b11f21bec6bd851e91f301a40378f1300d63aa422a8f2b099a3cbc1c3851f131e23e24d6c5c7120b1adc26448f9920a18a431188f911fe268e206889c931f01bc0348f2f00da3bbc31792c104f6289c78488cf8d1e184a22ac4d1089f141c28581bf926e284a0acc06f00d211540ac81bf089e268c46781611d21233e03489ad119e01a421e898e919f01ac034816702c23a0c74384d5119d268e22781bf08aa01bc036806b00d2017c1ec8f131dd63a9478884831da607b426a83db0d0e1a544bb8f050bc610b43fb89a31ce627d623c897a93df1a1438d49ad82c23a3a4d1c08505e203343af489f85e2227a4c7c1611d31227e17b8efa8eab0d4c097444f82b201bc036844f0eaa436c0b08fec8eab113c0ac8755113e01bc0b381611fc122e62b384c8913f113c0ac806f2006056c84f475591720104225844f037e056422a806f00be07fc06781e30eaa44ac97f86870d2a01dc89b912f0e7e121c17f889f10651d560f180cf00de017c0b090190eaa1a1c34a901b1ffa121c13c80770e7e48044199013010a402a4a8c6e109f924ee166809e9173113c0df815900de44940b09008913b167c2e3466f85e211aa227c43f08aa120c0df815900de01b4034805f089e07b426a866f22564364343869512ee442c2f180d104f24c1449d466f82b206fc21f844502c2012c7ee900e889f01ac82081611fa906fe0df815902c201a4337844f07ea1154035889d09aa3a0c2228fdd1fb12276034866f08aa113c0df83f502b222742228fdd117123d62e2824a91732274241806d00d63fbc7ec846d08ee07b480e8f5d01160f7c01d80c911724814811868f1ffe09e4178930902ce3f8a45cc0c9011601b47f780c300be009c3f7928126ee4a54941845f10860bdc31e82bb05663fda44ec06909060304036806b00be00947418e89113a11d4236847703da3a4c73383df11723a642ed88530fde4ddc22e85210a5a3a140ce88ef82ce076245cc06900da3a2402f86870d2a3a6c74592052502494a44ec0850116399c2398e928eab01b403782fd1fd91cf639e86f0896f01bc03586b70d5613f2227c06f037e056422a856900d611d423681611fae404c0f6847f0eaa12dc2a28519089e27842ba89ee889f056422a8569037e01bc03581611fae07b4236901308fe1d5423a84b70a8a227420683f509fe15b44fa8a010c521bc44d6844e913b01bc03487390df21c6a3aac06900de1ce40b084771eaa021423a871b00de01ac7eb806d1fda01a4748805f0df21a5c28f8ffd099a24ea0dfc06f00da01a41ec8475037e3c4c97f871b12f61c943459135120a184c3aa41bf917211d4034815908aa23bc746806908da3c5423b81bf1e3622040ad86870d2a3b6c44e8eca837f0f7c034806b1d4a07b40368eeb09060f64060805f004a176c42987ef26ee1174290852d1d7606746a881bf1e0a47f413d929291df1154241847708da01b4035805f088a23bc89c904921c63ecc04581ed09aa032447a893b222523d603690e300d64124236913900be1a3c8a082ff11424812477c4450052006445c841507ea056427f88810c721a5494b88eb120a23d4378855712a122e6034815908aa01bc036806b097e3a348018fd31fd2111480386950a3223bc7fc47fb8d76190e35784fc82b31fec0ac864308ea01bc03487178e2e3c4c22491248e2f110c21d8f108c8705643fd806f00d23c5c8988475087e449a1c4c6cb0ddd05663fd84550ad2467c035806908ea158c2b381590c86268c0b683892339190e03780691d2a405421f900c82b31fec38b871921f24b3423784790ace158c23a854f08aa15a48cf806b00d205641c383831346190c45c84d51d5a10fc82748b993c2273445c89eb131e37ac799c2030b21268e95c89a31399190e037806d00d601a402f8f2b20a643bc8568fbd229e41ec0f680cf08fe036c32147fb9e4e11547998f3f13aa1fea49dc0d104f20bc441990290e7e000c03b47fb8ad2467c49d806d00d61fec222912321ee23bc82b47fb8ad2)))) (q (q (ReplayFast.packedGroup 6 0x94420c841d24651156253851e883706c401e80d726a502d60428219016a0a4420c91168033032401e8019004e17144bc824b0eca0aec3a78842816b086413a808501920a4439f924d247e1cac095841b016a0972050c1bf013e163c050856909aa467c22a40a1837e163c0508159013e03e4035806902da24dc221843f088a012c03685b712f61c6c87b8feb0d16289c2f191608b6f01b43a9847506fa16dc874458f837e0284221804b0b1e286423a897b037e163c44080a10886111403690f71fd6179450548818ad213548cf89e08b1f06fc050844302b2111406b806d00be1bc443c88311102393c87b846d08ee45747e4847d07be032412c858f0b2207b42ac92f89103056405081bf087e110c06b806d0d2a22046c188b521d122060df80a10886111437888791062056407c80c100da017c23b8475110237cc712857f1136106426a841d21ea3f1c12c858e910301b40358069110242e447585571bb205b244dc159014206fc222803d0886035c07c806b00d22784378816d10f207fc418858f0b221ff42ab855918ce1dba050c159014206fc269809f01f2226a451c8732601226e12789e10a2611561c389ea849f01bc03584f5202215a449b8e850a1a144450940a182b203e4035806902da027c1c18159037e01a406b80c3018208543a981a5049e39ec02184550ede4a54050809d057603341948f0c88ab01a40368d7d1de50b7641887de849f01a43a6847712f63c8c21e8f3c813f06fc03482dd049e3b4c1ec89f51ce640040df8069049e3c5423e808b02b20b74788804907b63b4c0358ea501ae01b477583d900be027c965869508aa3c1475d80cd03ca4d5216ec15900d201ac1278ea501ae01b477583d9037e11dc739804308da11d478a847d07be027c3b782dd03da3c644bd8d511e364b5c78285db04f623fa04fc08500da01a477580c300be009c9bb92950e5e3a2c22f82191dfa18f476d82b305760b6c04f80cd1e090b76127806902b201ac75281bf01ae030409584cd09aa160c78c42598086021406b81df11b6032c3a7874b24ba1cc441982590251093e0df806f088a093c06482dd225611dc7d942dd849e0344064806907b21a544fa8fa0849f056416e81bf087e01bc036824f2256436429586952215093e03483d9226606fc222824f08da44e2127c1bf088a0b740ac806d21c601ac82480d7007a01dc045847d07be093c3b78d7c849f01ac824806d21c6017c3978251049e07ac39b42dd837e11140ac803d018601bc036806b00be009c39f87410fc64a5416e912b21c6412406b846d08ee44e47d9847d07be117c04f8e8b0c7a0aec159910085bb0b7403483d922651ff60f684d502550b760df843f00da43643a387c50e7e1ff491f80c300de01a401386870d2a25dc88584850bc60bd413c831d251a19e415d91fb21f906fe0ac806f00da01a439c81bf05ba226c86d88a322561a1c97f8695226e443417a80d10a561d1c3e2832107861d4c4bd48a3837e0564037889b00da436c16e803d01820094451913504fa11d423b8fad019201dc3a09295013a06940d6919d20e61ca48ba819a9147226c0df8159007a0b7403780690e7203044fa86871f5a4bfc34a9137019201dc88682f50e821d1c94a87c506420f0c8b5489b85ba06fc037889b114624a445d911f089a35ec89048bb9252228c0ac81bf11ea035c037806d1af622ec22688b521e135ee03780690e7244ca4bcc881094e040247ac0d1007a01bc034873900da01ac00c80272072414c13c844d00ee41543a0929513ea3d8c04f82bb059a23d4819492982ce0b72451c2dd037e226c037806d00d6059c6c280d11176112482588a321cd22ee068806f00da01ac82990ef114709e41788d9691370f2c3a9806f00d21ce46a847538182159c10a42dd837e056403782dd213e22ec84c875300de01a439c88a3215e11e46b0475380de00f47c080c90ea624a43a7809b0576030c44d492980de01ac81680d700da35ec847475380de3e04064806b205a035c036908f0186030401281a520ba066c1c581eb05fa0d646be8d490eea09d40d7908707820f0c19482bb05b64254036806f211e087417b80c90ea64cd245dc15900de01ac16e902d01ae01b484781bf116b4bb429548a3889611dc854489b87060ca237cc06b00d205aa16ec2dd03be01ac03781dd204e06fc0ac806b00de01b481c80cf007a01a439c845520aa112c13e904b00ee11dc3a08f63252a236a22ac97b0d224bba16ec1bf02b200f4060806f004a115416e86f90ac6159c2af8475033a417444d88b51176112c1fb89290e9e236c7e086951f4a09e44514929819e00f4037806b00be4ab403b852b1252415434a903e9253497406b82cf04a21cc245dc06f00d63edc82588db01ae35ec3a746f9819e00f403780690e72017c38d897b1aa21a2c37c844b04fa01dc39f8741252a236c7d28fc31f6e0bc42368da51f751be601e8fc12242236c9a0852a85bb11dc2388479019e00f403780690e72017c38d897b1aa21a2c16e82ff0df2112c13e9143261a01da37cc2ff019e01bc02f9151224236944bc4455837e01bc034873902b201b486d84551f2211dc23c90e712f6112c878445580d601bc036903901ae033c01e80690e7206c446d8c730e9e1d44253925d10ea1e4442490ef0412133428f89370df2) (q (ReplayFast.packedGroup 6 0x21cc37648c7844209a245dc621047219a450648b5860a09ba44fd3470002003c6c4489b8892110c875919721e122061ae826c906b088413647b18b4217223b9c3db0851116e15e845a8e5b4b143964761843a1ec23a9ca1b07420e9454344db8a0a122c26d473b8dca1b8c14c472f8dc6167c307472ba45204ba38ac21905fa096a337c2230495191e0fc88348c2f1af443685e58b5600da295c6c7143d11ae2fb8432889f195c42a443984521dca218c0f50a8647ca20ec72504b30e1c37f424f8b5a119432d41bf8d561ac435b91f102b30c14135409f810e036c0f2923280bf017c4e785091399017e287850513c1009e2f19272803301ac0348159037e027c00c8715004e017c221843f088a413c899905680bf01ac03480f900da3ab475084411d62093c48884cf089d009e03580690032027c0df802700be059c74f405f887e017c035816708ea40aa02fc44500d601a438a816712f640ba013c019037e056407c81ff004e00f421f844504b2106402f806b00d21c54037806d0e3625ec3458f652076416430981b10bc6231a02fc06b00d21c54036805f0e32157c966847508de40dc8288f61204a413434a808508fa19bc81e425988f210fc222806b00d21c5423b897b20a1009e0ac801900d601a412c8e690362010c042806d1d4207fc38a81bf01f2030c02f802711b61d2c05d87e30832107438c84750abe11bc75392cd1d560f6c21e8e9d08fa117c75880d903ba11ac0c1863d0d2a227c1c582b8883b01a4035806d1d421c54037871b12f61a2c75886130bb6231a20cc56703b1096600c81bf00d201ac38a847708f23a9c4bd843d1d6109462b184c881fb07040ce40b582561dbc91081008143154c24684ae80971c8c8bb86ee8053010c4c740198142056404f81bf003200a407e80b5012e059c23a8d510086035c0368069009610e4762404b812a01a402f804b1d923b448fe82f108fa07ac02f808501ae394a025c043010a035c0ef80cb0096236a05ac09702ce035c060806d00d2017c23b8e791cda39bc045847d07be077c1288e7101a60bc42c780b5099a13549bb8e7d08ba0956290857e81fb11b4014404b8e9e4a5492e80b5025602e420c825880530064050809f02ce056406b81bf00da01a402f804b0a5603f421881df08e200a47768f071cea0bc406981b11d0e4a5405a402988e2077c06b806900be0f6c024843d083a15a449b8029017202bc24280b5252a236c73f86871d0100a6238806904aa00a473f425583be01b4034805f0362032c12c82551dee3ba417a86871df1107602483db00da01a402f85e509aa107473e82591de917960ef80d700da01a4095876f252a236c7378e711cfa0bc4241858e886301a4766843d1daa00a60149345200103f60df80a1003214ac025809f02ce056406b806d00d2017c2f2847d07be03f47768ecd1e0e0bc40ef80d31ca503f606b806d00d2017c02480fd1d8a3b2417881eb1afa0d6439b876f23fa48843978e8b04323b1c2188ec281fb012406b806d00d2017c0ef80fd1dd235f41ac82fd0ede1cdc910872f1d16032c10c8efb1ce23b64218c4311d1d03f60ef843d01ae03e4060806d00d2017c06986171dee1bec1e382f30b1e03f426684d5040e3bd40d8851f0afe39bc23c8e3e8c2f034c0ef80d70182017c17887370b1e133426a858312951796036806900be3b447788f211e16077c21e80d305e20d6479b8737090a1a1c79c458f83be034c814452b80d200a4045852b268a1cea295c52b011601a423c84711e421c6c21e86911e6d14ae045808500d239d43238e79087a11bc4bd8e7e88ab1ca41eb40b58ede02d49aa425581ae40a441984cd0ec2115207ec78f0f16497441980b5883a04aa025c0190142027c0df8159097a059c037806d00d21a5434786970c26185c79390f9259a159c23c8eb3118e17542f18ef68033028404f8167037e10fc22280fd003211dc855804b13e9006607e81bf088a10fc0ac803d0142027c0b380d700da02d4848908d1efa006406490830d2a422413f88e0816b03f40df8445087e028404f8167016a095434a90aa84ab012c128c4751aa102d607e80a1013e059c0df815904a202d406480d11efd02d60b38255088a00f406b805f1efe426c05a80192109095606b88b484a303f40df843f02b2028404f816701ae22d484b40fd837e111421f8159007a035c02f80cf03be03f423a847908de163c12a85e51f4644640d8847d25f103f60df8445087e0564025805f01fa09541288d5108ee25ec88e425180be0954222843f0a5617941288fa28bcb077c06780d70d2a1a3c7dc914d0362121497c452b80be09540678445007a012c06b852b0ede46cc94a92210e8a236c1488d511f5625e47c2452b80be095422280d701821ff442484cd0832107412c85831f9a1a547d440fd837e111421f81590142077c067803d09fe035c036852b0b1e11b44ea8f9721e606c446d8c7308fa0f7c3a7874b0ea21d9492e87e30f221ff422e82090aa203f22dbc08501163e4a2c7c06d00be43ac7c786870d2a021446d90ed21a21d2c24282f5106514ae025806d08ee25ec875445588aa03fa20dc52108b909560ef80cf01ae14ac13c82f10e7e4ab4926923f1092108420e8da684a306c404280cf007a035c02f841b00ee31940ef80cf007a035c167884904aa) (ReplayFast.packedGroup 6 0x143470691be9747325c1d38ba2a15f207c40580a0a1570e0438150a999260ed4601509b8d9e335284cc2210c29425e3d49254a12b1b2c27091bea12315a42c44731861a09a210dc21b0e621eac99a503f844640fa2e5c59f0b95423e8e186eea11b12348bc508982760f3272dc59f1cb5421e2469262965f2cbc3118625163142162d285a320992cbe664862f165d300636686c91801420e611850d17ed41ee2ab85531a5141c6646851318f141665fe851117dd3a062ab85531945360e292816a99f341646c18e8119f1376e2ab8dda9cdb154c736505fa0960e6282cd07120be4162839c55119fd41c667b8d070a16331282fc5050a22334282ec08f073541562a89054a0b3339c2818d1a99f333e42838ccc9d8f10347635055a67615ac6fb50538d7e417a763c5651d8e125c9cc50158e16159472b44b78182160425b4ec78aca40540908ec7099141461cd839d0122412a827c08f01220e72826d04b006e063c1cd504b867a0cfc01b4d6f811e35ba824c6cd0d962f6a822d21f08f540fe18182b2a07b15ac6fb91689c0f16643368e06a02b1594385847b12f6171c35b86b9202a0e6a81cc5310aea326281bc5990cda188c9808871076a4864609864b20670cdc6ee45238c464c046e1886f111e148c7dc502fa35218523edc7b50fb60f240ff839903b20a3c04a82d4a05b1ea4815c7d907913b762808edc8a2f125428b50278ab2154455d5025862e2d0a6c2c5591b094086284851319ad25d62ac8974a0071c2c8014ea1862e4cca688c56d1a21145e28b8ea0a03b306c1da8caaa0371b8c2d586bca03315d42b68d1aa02f10e41cc5015838a1322809cc1d0aa23052807cb7f16fa45a45bd500d8c522c1a805c6290a263fdc2dc50098aa228fa803ca8b0aa22a32801c33722593ffe35c83989ffb4c0c3774ff987ea13227fbd1830dd5238631188e11e293fce659855915293fc62cf86330b8d3fae37086bc9f2719947c94fe38aba125c7f0c05d00b213227eec81f1d0a273a7edc70b066e1b7c35e4fd997f615445fe4aa7973215445cd4aa5954a15442aa8aa6954b33ec2ac8aa49faf470c3784fd58cca47148364fd3846a49f27e6c6690f510b2e1fd82cb20d920fe1fd89fb05970b2c41f4ab58ab62ad27e4c5530aae349a7e0c50d07f612ba55ac5530aae2ad27dec70b23193eee02e84149f7319b436787229f6f12347a04fad847246127d4c50f1f4b1b1c1d3905e9f470e9c3d64fa18a1e30727c9c66717013e3e36e86bc9f0b3d5426a8f5a8fa71f4c3fa4ef59dea20fa7c0c56f0e45179e21086230a16179a7bfc55714d5179e2f386ee9efb1fc443745e790ee20642f34f658b2a1b2496d4f638cce2592700c5cf0b9210447004f619062288a293c51b0a4d1bf636e87250df93d0636192449e7f1b9409d84f69e7302540de4f378c6e1bfa793c62913f53b863648ee087e30fbc1f84f1f8dfe18dc6744f158b3219b43244f0da2fe0b5a785c51120bd3c1e8c186f09deb203c25a4ef38b3e18cc2e44eed84063aa22a3c4a50332151a770c61d0dd93b762b792c712ed3b4e38583371cc13b462b789fe9d9f0ed45fd4ecd8b2e1994764d1ad0b713b1e1f7921e968f18bc3118b469d8b1b8430c49e993d21622761c58b23821baa688c56f1a213466289850b1a31272600c89c8930b00644c24d6b8d9635aa75dc033243d3a560628e949d67143c6ef86f09d63127c01b4ead86220f22754d3190ddd36b63328dac9d4f08340634ddf8ace21c443c88091062377a743c5990d9221947434ea18dba13ca74fc30b1d293a6e11882230b913a5615c8035243d228e45188949d27143c2888ce49d231adc35584f29d1f0dbc745c1f701da0672743c8710dd9238636388e110a13a160bb839a9d0718d42cf8e82913b18d444e4e838db6183a67ac56d0ade33d2740c5090a26330273dc48d13e537f624689f30d8e37f273bc037067e39d625086bc9ce704d427e4e6d891a36ac8e584ae9ca715d468b4e4f8cda144c2954e418cda14aa716c4a1027a38b2713c6651959381640d882a9bfb47243764ddb8a1e12d26ecd1c10b2137462cc866d0ca1373e1fd91be9b8b46a430c42478822091c2e64dc38f5221c49804da780c639026cbc37d06d5364e286850f19d93646286850f19e536263639184936700644d94d7b8d8235ea6c2c203036d25d6101859112ea06da6c1c50d0a1e140466c4d7d83e208526bdc6650b2e389a6b5c50920bd31ce179918a81c7079c071489b889a226a014c0cb0051319e950926a925b18944964a2780ca47fa50fc0cf0411286e0f68d9294330bf46b544db8d96136a49dc0d91d050116022893a9417393c77041e983d2469a4fdc66520e127ae2af8fda93c307d42c149d58086364229cc4930a71273e2a88dfc90b70be442d485981a62162230c47d08c1215e17d885690a7019c429458d8aa2163247fc56111fd22061158880939b07e496c48db8086236a0eac6dd03a9263e33291b892f30c348c449778aae27ea47ac5611c09210e0fa8214859f018c16746a98192210a12fc0870e0e1c240458dd12376373c0448dc5269a370c12f8ddb0d621aa447a494b8e121c2c0d080330e0e487c04b41bf8be606fa494c11320c114fe0fc853e8edb0c243b649118bc61cb247fc1930a9123d62f186190d6523ae26f8da091c3))) (q (q (ReplayFast.packedGroup 6 0x19942de86c7123a044c1a78235230a18ac4948b0f107b0ed457748178aea2e7a34fc40709911a4e01a824a8b7b24748f18d2f02420d3c2b28a1320ba16f427f84cb098a01745c6916c8b7b24748f18693196634bc090834f0736064c8f1891d046a05dc6948d3b178216f459e87111a361b4424990190aca165c5dd86c10a462d145cc83170d5a1adc24c87db1076205441e9005131e22ec34f861b07ea34e420b90450c2a028c15f4617902e13622dec121069e08d42b285971426125426483f500ba16f441b87ff1c0e34e43708616967b34bc2b2812123c634ec5dd8bc120322cf43498cb2976712345cfc871103a2d66742853295b7165c3328fac95af3c1c2dc491d95b634bc56b892112392b6e090834b07062b6c090834f073605dc5cf8a2d0ada154411a8565024224a48ec8bb316b20ed45bd4bb38d8e2ecc64f83b5181d301e3329146976719a42cb8b3d17652e7e56d8121069e0e6c0c9823512522e7c65483b518312ece8c2862b161528b62848a2c973f47645cf86cb0d9a301a5cfc5970cca4614805862b16392b6e090834b07062b6a5ccc4c900ba092c5c6c22307312b6e56d91e302420d3c5c68cbf076a24a46164b8d8aa2478c5e0839b02ee08d43608597171a16e4766883710362eca5c6c56d0aa22f042b286c123b22e645c68b3d0c5a321a59ec6c1074e330c3cb8823107614cc4c784891ff12b6e090834f0736064c11a91e3173e34d45da8cab1782159459e83170fb620ec56d900497674cec8ec8ca1074e2eaa5cfccab074e2ed25cccae30c5a2e5a5c6cb17210a2cda56dcb3d0c5a337a48ec50f1c7636bc48e8bb3195219a41d38b8d0c562e7a48ec5570a1e38ec6d786c720ba1c2c3328b9915b62e348a386eb046a21c41a7914b243203e408e84891c0e37a4720891d0dca0e9c35e8bb10b56439a56dc6651c7636bc3158adb173f155c2878e3b1b5e1afc7d28b0c9733199428786c7229a38ec6d7862b15b619942ab850f1c7636bc35f8b0d23562bb256bc921173238ec5cf8d2f1252165c363915915ae38dc2a88ece9c6f1b1c35f91c7047238dc58451598c56454658483b515d53b3e7678c8a9f5b18ac7d64d2f866234ba874c921197134be8a891e30a4634dc6978693197134be68586c31a7e2ef42ab8cc3104638ec8748d2ea2a31a4c8f1915119660ed44948c22a2a30cc449091509fd7127c2d48feaa2a324a48a84bc18cd219945e05151a3c645445c39157876a2d928a8d1e322a238442ab83310d82455c5f38c2d1836330c41190e8a2af455c1da8cbea2af38441988e0f02ee0ed42ab8cab210e207c41d8113069e08d44c783fb190d454634991e3192a0ed44948c04a29f1f8c3a5514da28e08d45ce514b8a1e0cc42ab834f01f2451691d86f09fa708e48a286f095af044c1a78fd315ad45261988b9c973f19a43328b9ea28f1bac8a2d1832009447e41c8809200a447c2584de98aae143c3778871101225dc258848d174637a28a1c3b5182544e608e912f81461062088c5610326118c08851238472448a896c33f073544ae2b38e56a2470c5c1694f378e4a1b7c1bd8f36a23f03e498b511d8d3a45e288cc3f508f5185e0c7808f0e160cc409086170991445e2ab8aa6830315b40c050fd822a147426250f58b2e192a088c111209543ce8d6906ca1db0b5c3dd88408223044405181d6a1d714341fd80a0a1cf16a482650d58f36165c93a50a984ae17a2842d33b1046330a81bc1471f4705340e94f0b994a0e9c5d74ec787e2487a727d0af21190b2e28682ca9c832df411c8b0c9bef35b414c4db18d823b3267fc30d249d330e3338fa28a4738442914b9d82260d3a5c6c6c30aae4a2a516c6cb1b61283e18b87130f76266c1694a01893e463a4cdc28f1b7526564908cb0923b247435f8fa5132924861c192f285bb0b7499748e1893e1af2291c5230d271ca47de4523a3c63b1c34989211a0e2e6c6828cfb191a331435f8a2d0cce0e9c3198d030a462382490c6931f7a24845078b8c92431a4c8f1892119b62eb46518d2921d6199c31990371a4924862a986c31f7a28043638b8d0aa61b0c4cd8921137a0e9c3338f0a94030cc45dd8cb31426199c1d390850f3e18cc3ff8e071a711a4e7638a010d262e6649490a88d2728048f183311d8e1a4c67f8cc3173228b428986670c3618cc37890d519f91a4e2a88ec70ada1a4c516861b0c662e743338df720e239046484b9d9712393c5ce4df78d7e37dc2898b891c6f0e9c6e14df78d7e14ac945866d074e2e72516c9b321091a4e7de8c9513b22e848428667074e439c34286930cda3ee45988893062e38dc3d44a01a3c628045168ca9076a24a460c4a2d9f7a36bc5168b8d8d224212500d1e31bee28043338b7d076a24a45ad4a019bee155c3618331171a143450090eb0c3618cc378928b10e248647038ca7074e2ec2500c331176a280465583a7210a1e7c31987ff1c0e34ca875c019210b0cc41cd818f2172417484285c70b9210248c74df79b5e43ac3338df7172d36be2ab86c70a1e36bc40f908702ee383a875c33121d637de286856d0aae0cc41cd81771bee421a875c5570d86321c5cb83a70f3e206c874ce85210d3f764398fdca1cf18cc68650d590e23ea690c8e06971b1b0c66f8b8d1f5231f2868c37b23d5431e40d8532a1730474124834e9c1b) (ReplayFast.packedGroup 6 0x63c0c549178b8e029c2d085228723030c19892450c36030c3858477011a148c2d085cd0722063c0e4871b0d0a19741478a011392245a500c523046a023404a86f110e21ecc40f8917849e463a40fc91711ce261425bc3a723850e4670780c285b346ac500418b8ace093c8ce81d2818749ac23b80c3031613fc67c8c59093a11dc7f8808d086649f42e386ab262a13cc89f8135231d062e0c580c324d648ec23b8c590ac2023404a823500ae0b648c79189021606442528e2d06950b6616c89848317030c91d84770b42173423391a6818749ac91d84771fe202340618c6900ae159c12092630b8e1ac438d86970d1610cc0c584ff19f2207c25b418b8d72164c35b8241056e015c292808d1bfa26148c7810b0316160425b851f22f20e447858c8714163cea1c8c6bf0d8e37c45978e7310de247439a83911ad539ce61d8623185d35ae8848721220d062e0c58d6b03a537f635c86b704820adc02b82350a4a023404a82d9231e042c6fe81c101da062c2c084b724a537f60858dfd01ed0b6648b801911ce0c5c16c4e2d9f4603da6fed25503e60c3a6b5c1f301ed31a623b8c598b9a2b9635c8b9c896f1aac35b8e73096d207e98a81fb0b01190e35f928a818749ac91d84771fe2023404a87070b4217342e3823500ae186c8d384571386159c120918d0d0a197414782b1018603148c4918f0b022b9480286431e16321c6558cb3187e32f464a848d1cf60ef440f8be7102a38b48f68ca08c87042c1a593011ad621c443c87b30f92207462c83a305ae1c346348177206e24a432180f7091237f41de8bdc9bfb27cc81c4c6987460ef41cb86a50a6e2f746518e2d1ec2325a62ccb7916fe37f45be4ae58c3631640ff89291f924c0443d87e107624a341da932f15c93166085809503a605dc8bb83b118d22dd462c8b05074e36ac18b88210a5e0b428bbc3b112524c04438881d211a45da946cb6f16da37f45b5508d876a1c845e58bc7211a2f328d3c5a11c2e198411191a6a4fb1c242b0897aa4eb0cbc83b527388d2385a937c09712f542fe2d1803508ca42fa935c4770b46171c931c56712f611c404b430f818e0c3c4948834a4ab044c0e952538a3e05b2927d3af17b945de363930122ee420a91dd23b0d7249161228b9c9e5710f479544b7896e00da91dc4771a59488625080f6a4272fa45f7850f17ed47ee8c7918923f54826371916b0d7933de7e48cf6a3f7042c1a542d985b237c48e542d9a3f621c43d982d90cce32141d88c4ca3ff0ed48fec3b1178947ee1d183a7185d2f4e1d88bd2a39b00f403c51cb990e0ec462751c9881246228aed15d238f4e0457351c5856e42fe8d38e169ff33fe476d90bf2169470e18b82d0a3830c5c14351b98a2631028d6cc95076231628d5c6e51ce9469e330867d0561467e2e486b90b4616941a7919d821600da5c4cb8f0a1e2e228c5cb9d23130ccc19a8036a2d70ce48b551838d0a49ba8bfcb97177614345d04643820a04d4250864301ed452e2e28b9c9d0f1afc7434ff9a2963fe28bcd1610e42457a8b5c33b006d45761da83bd15f1239e00c88e6a2b30c34135429b85fe0a6a025c6c7009535866b085c899ef30fc1de8be699eb33d467b514d88160454823cdd5069e0ccc01b4f19a08e43848888f19117e428a8a5c27f04e63baa874cf1b222609e48715083a1061c8a873caed0ada2bba086c56522da00dc08684c4a18f07640eb820d23e542162b488a2879b16042be81fb0799420e1da83b1179a15b45e5507198e231a42b68e4e86e31b941b8502582260d4280dc6bb06d938be717851ea0270ec49a1500ba1063012802d005190e32542868cb2a00b41c4288850f18fd33ee2888c4299ef33dc2ba8cfa9ff3433c85f8f04913f019c44f41cd839a1c6a7e4c3b507622f527d6cbd91f4b0ef46184f0b995615b46594f078762256a767c0e901d61af22dec6c70b7934be69790cf04fa3c12766c56708f539062b085449c6f0e041b64de9968a095c69c4d6b986e30d46fe8c309a5f09ec1428eea9a5b09142e648a391464b9a255c6c70d823f542558dc29a5331e42858c889a3f0fec8794d1b891a154c3694d19849634261118dba99871b843084bb99b7236ea48bc019122d193e147864e974f064c2a5464f88ae193a324c5970c912d0e3718610923b12342458c968da7431c3cf46178da2185c39145bd8da21b4c6084523866216f4291891d124224a465683b5183924762de852316862e9c48e8d2d23c634fc198839b02ee28b48ec8d1e923b159424b81930a96048448e4ba78a46478c2de8b431a7e34247088daf1a592d0e1988b42973316643254b4392420cc45a191d917312d0e5a185bd0a4638ec4948ba7076a2ee25ccc9290b7a148c71d8b99202615445cfc3b519492e6671d8b430b7a148c1cd817717322e7c7c98667076a2d7a5cfcb9f19360ed46054bb997fe36bc60a4ba7991e36bc6524b9f8d7e35aa5cccf0b145a326c1d38ba6968716f48f18523066243a459ec3b51252309a2dec3310b7926562a98c12923b1594264847303ad1f6e37086bd0bcb16a42f245bd923a16f43638b43167a2ee44ca81210cd215943ed84ff1c4a346467247db874e04842b286ef10e640943ed4b8da03600da5a1c921123a2cf45dc86691a0a16f43608cb1074e38ec5a18fc90c56370a59ec9210b2e)) (q (ReplayFast.packedGroup 6 0xddc6b14455864e1152945c05d18b149f61bc8e1aa1ab1b0486a50fd8a0a43f46f8526f8bc6175c89a526b855a0a84291452983e214a2093c061024d498e2ff9196a4ab00f406c81a7019e06146948078a4a7220414c8df7006a0d8c136524583da1344490523b890649e2901c3e9237645942d38298a3f7024418480c6a3db11f41ef8424a39303640ee81848ec700f43b1488d83da22328e1c3db087612b420051b98b4219728d6c2570bd9469e068807a9b9b169c6e6519f8fe646cc0954863890a0864431518b88ae196a4dac0191369365e036806b1b2d460624584d6a2f319ac02549dd937a15bc2b689dca2a7144c98191ee9ffb155c2878ffca29b15b45d9514b9dd6178c789473586561cd289fc3371b8d443e33288392432283455a8235051e0b9287fc729064e1a624dec019137943f64388a1390124aea4eccdcd05523ffa02fc4cd00be27642808a12a1f71a3417550f58c1645626c2c3a91b0942fe0538ecc8c9319943244ba78ac22e9a85ec56521f92ad633290f4954b2ad45524e9f8cae3a7a836c66520d90116066804493ab032c4ea433d867a0e6285cc06525c51cde03187369143018c45048638bc6218c01350af83be2482846c79d0e8a01dc002825ca0e3021c9014fcd8d823f3282ec6c10f5141662d491a8a07b050419a834aa07308d42df500b860e366279ec2030ab2162a749ce931996144c6824f2b811a024c23d4f23811e024c2a54a0b94163c8c7958f3c9f6f457c8a984451e7538362ab8e0c9f6345ac8d54f9f8d5a1abc07b4917a09600dc082818f0942245a7c3c5a30816171a639c0cd18e53a6e2a98fb69c4b320c3368c849a5348f43a049b98c121af240fc6e30c29043640f900a8187030c0868e25048a0bac2b389b906460ba434a8d289c4b043412291489ac3169411f85c89a533a6c15c4b9d83e247ca5cbc33b23e526e638385a11ac1245e09a80f691c31b9447048698ade21a20e4d0af1cf505b61978e60821b072427f856702da0484712810d139200644de8509136905b60e489171a5207242b38917018640145cb8e750e0e16845ce840913720cc47cf905d02d939d64d980190a1e26f2694d00512520ed48054b978a4626e61d88a00930b0a4c16948ef9a5214142888c7a861f154481e41c9861e245c0e4810d8ace04846b788ef0e9a030c08681d891df132435b88ee821b104c8a6824123f6059c08648ef8e9a13242e6849b231d1d36205849909910d1633d865c861f0d144e489170ace030c4dc8523061e3fc477983f5049238b420491f711de40e43a68d51130a0d041a38d6f03ae463c07a8e5b19ed23be124859f124e2e845dd8b972312463c2ab8e0d11de2eac3a68e6d8dc239d2187c9b9068a27242b380c3061e11ec82c897b0d621ad42e688ef21f50c3e4dc8523068a272448b8567018639b420484111f623e1c71691f7061e40e628f88ef2072497c8c4430f8e9a1c6c6a8868b130a0d1c6b781d7083207c4187503991de0cd485e4f878b92467c35c8091220e23bc7c34fb1882210242b385c524de024c8c54e6d8a462b965ba83b1170d26e61a289c90ace1c1c2d08b9d1cda16842b390bf137231d489f8e9b238926e620883f50b42245c06184570126119c8c4914b0b92463c08581d702ee2b944dc4e6d8662417406185671f3e1c1c2d0816d08122e764bd85c682db0cc485c85a1231e00dc8cf82af02da1972572d1ad076241c24dccc951cda32aa4c2d0ff221e0b047d843458ace26e45ce8ae50492148c48b898520721ae41a285c71ade472281cc0c30ace26e45ce8ae5122e148c4c2905911de11ec20491f70e9a1c6c34581130a4637c44c2886f111e21c440e86c71ade075c0ec918f02ee40e4494919322f246041d8908ca30346043178f07985e0ef45eb4985930a00647834ae595ca172287dd2650e992e762b380c3173a25ec93286b511de1d325cec567173a1ad44bd4c59812631624dcc5a10ace030c86085c90b8e26e423691a6937337c443888090e0e1c6c7cf89b90d16385a4dcc5a10b8e0fd42e4809307c6119c4dc918ea183159c383897aa17b044c8634fa7939a0e6a477c11311de4bca7cfc18f0216075a7c3cf8721f63e9c16290c09f0f3e1c15e82cd1f3d3e1e7c382c12179460e1da83b116a1460657c83bd15cd45de5bc855716fd44fe3438e16a213155c2c849b99366006405089b8a20f02fc194508da11a420a82cd05920ef168c20485c6a0b3024c90f9039231e380281cc10b0322075a81bc61319861d62726c49d20ed38be7178e4c9f930c0c183865c9f47095c6534e7380ba171a597cb2f0a1e14446718625163d38b611182b69bfb0cc41a54d6b85264602634c72925e131661f1803694032804623851118a5280628791b89243035c09540c38186245e39485670e361ad44904391a68a025a061c08d08ee030c2b2812109921adc24c849b0b9a463c0e4c929031700644c283b5126505b63429183268a1c6a061c0c303160cc4922816c83170704707416d88ee030c38585230b4217341208917072233e427f833121721494046818b1392044c0b68135073600dc0e4871b0d0a093a0c5c4770186148c2d085cd122e186c98088710f66062a40fd0590a26484a16cc2d924e9062e12082350a46168419890b9011a02547de86850cba093c147881f231e) (ReplayFast.packedGroup 6 0x23c7c89067216e06b41a38fec84130264046808f088a08241ca8f6a84130a4c0bdc0c924b105e60308093011a020c048808f21ba3e3483290db2192032401d817902f611f41ef8295052e48ca04cc0bf012200b404c9351041212cc13584b9100228bc515898324e2249c14986830d1a175c2ea90ca8d1b44142ed90cc897302440478d5489670264104861b0e5e2494188880326a202fc048808f1fe23bcc34683f5046a24c4194837f24fe0ddc1978a2f124e260c1a586670526261407c871f0f6a1c6c72d880b0a9e12e424484b313b52496401927126a2024499b904f145e241c4c1892705263bec18b89b106ee3bf2104c209124a24c69388098924b02fc50e83288413249410489308a2f413c4c142098132214c49280bf005a186c104893d04e2269c82789591292176c28b42098132214c30d893d129a02fc04c93510d0600b41388209138925361da894c927b02fc49e49498122023c77f83951d7908262ed8208927b167c36d8615118e4c4a498c8cf136124960468091209e0b9c0e848cf92aa413c1d689828b6b3d242da8f5281330264429c01b2329200e371906106f20cbc0a2836e8bbb092c94645178122023c77383951d69026628b80990bba28ac400c6df1e51177682785170c36177431089070e731b7c96045dd944225cc1bf854d8762268228bc0990a9a08242ed894d143a0ed44d34209817e00b41388091011e3b9c75a82090d060e7435c8a1d073e0e5491c4209817e00b413880931de202441048ef90baa197c512439d8126024433042099dce191477c41878352082204cc54d00ce024c04680830122023c4a48f2d073a27b46cf85171d3a39a47518eaf1d5614b424183df08ba0be42968395100620040ae87af0efe1d7c0f481870132004442d45178c363cb4492839d0ba20234048808f0a2e39f47608f03072a0be42ee87ef251e48f4731917b1dc606b41a38e968bbb024c79a83df08fa00bc00d861b085a109c269843d1f6e3c9428e84148a2f1744049802f00360244047848309aa1ce475f8f01072a0be42ee842d07b63c8420a88af0a2e24f22eec08f01263afc0488f01011a39e43f7928f247a398c8bd85dd1dbd1ce62e8808d011e214c3f7923d0e72233c735839501b607a239cc8530fe646cc26a8091011e3adc06d87d5077a1ce2467c5d110a64a0424181eb00ce020c04782f91e624a0c0668eb91262233a1cec091011e0e743e549ed812600bc1c880bd011e27b2798c1e501b613548cf8852924b1b6c30d89249e5b1b6c794c61b258125264a4837912aa28741da89b0943b413c1644949811e383c4c18ff5011e383c4c186e3065e0db448083b11361240600d928d24d20afa39cc091011e3adc7518f030777214c1dd81e88a9b1ce42a6861b0db6107239cc9010e722524310861f11d1252650e80bf005a23f41358eef04ae0dec4a4473994421884483454d8e7202f4049808f142e15344f6c20f0abe16022a6c08f1d7a024c7968f290ade28144f6849d0a99287630d8925017e00b44ef86df0d0609c44e2cf310bae3bba480c901143a18b44e249058ac610344828e22a6c34d8453e855714f14d862ac855b18a54d7601984a325df368c9778544a6b732342ac8a869fef3fdc8364ac58c524ca2557caaf0aae2b12554c5590aae2aa29abd35718c2156453d53578aaa154453e5007a00e15642aa8ca2a6a74144152905ea0a300dc0cc9050a6a302440498c74a69f169411f8e22a04f409c56185551a4d4cf68d78dfd00b24cf20dfd231037e19729a6c3ab0ab21ea2254c865095216ea9a5c0d703da04aa8d2c54123490ebe1d791eca6934a5446d53478e7e01da9a2c1eb12413f7e2ca8fdea1e719948794d939a16364c69b53418a224d029a1cce11b26331a9a0c5131a01470e02491c2a67f1b8c1ba533d85520abc12550a98dae42a245ad2cb116a1a6299bc37b13494cc611c8e1ea553137c3ac453d87de14f490f46479b46191c2a249858746261286bc3330691430e12293129f633ec401b48ff88ce23fa85dc1f907353b9685d92a91dc942ee85d827904ea430a85dd0bb04fe435a18dd2ff04fe0c6a8f3c4950dca479a995c56d25cd0f8e1c883e3012d4ca679385111fed4c9602d84c2868b169c1a253238cf6362a990c2fd04c1406e356901aa63b30ec1de8be292231214488511d86160ae2391c56d111e206c88e8722a6331b0c2ad87a8a047176c2f19022a62f46a498ac0212329242e48580c69f2f09e47cb52ff807e4bfa988c28500fd423613c908ca61f019c20f8832a61b036c0955309845e0ac2794cf2d0a5a3ca2081c76502054c1e11485f904d51f0e290819c86371f0c18d53058be61af297fc27f00ed4bee17e8832a5f300ec03c52f188ae1512977c1f903353db604480871ed9219e7a18f451e96219c7a652ed85de0c82975c35921b54ba6114830904d14b8e1f48298a5bb0afc96dc32f06ee01641a552d99b52109c96bc00f002a2182950c06300ca0d6a4fcc35b2542018c4fc52cd88ce368a965c30d04dd4b1e08d83509c6315ac71849ff8ab227fa962d189006e041c1a552c186f6249295cc5a9085e18528a2c48b0a0a451293ec32f24f94ace364866d0e454a861ad81eb0255158638485611cad4a7610883d0a53309341b648979032225a94bc37723d54a4e1d287a8a51b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160c7ad420b878e082a131c1eb00c60d645e4928325464ad400882629793002c0068bc89d6f0bb41828f4b043a0d6475ac26324521f52749cf5f090a121c7aa8f5b09be3d6474985a70cb93a4e26f90110eb619cc7498cf31a761434687429b89020a6a757c2e3057a09fc56a4eab878e20cc3c592f7035e0d4c1b08d8f0f2a3d0c1c58f450e6e252406a819a9d2f133474b8f551cfe3a742e88ea3a62a464273fce7f0f393a7693b8e99a4ca3d2200ac013002a04ac914825c9d2f133417f85e30fea48142fa8a4d1ead1fd63f987f523664874095801104b93a262668f4303be058e8fb8f53232a058c7aa85f50fe639fe8d992de82c701447a489c51e863d440b18f4703be09dc7ae8219004211ac7af82ff086646a42e884cd06b21cac1314e7d8bfe10ca73cc069018d066e0d2819a9ce34ab45138f4a86cb022417c928282eb0d940ba8e6b829a3d421b2c1551ea10d7e0a9814b02eb04ec09b806b06a63d646b989c51cce05d41b0836506be3d2c7358f551cdf35b48d44e6b815e02e4221847d090a3d5c7af8093018e0c2c1838f4d1e9e087413c825b1cd3488c03f4e6590da3992731c06d1ae64bfc03b8f4900720884020803710da3d4a72cc1eb1ea20d847a14e4b85da0bbc17882f51e9a3d2c9838f5e9c430af47a64e1d844208ac1a74add9e9a3d247a782e3057a0a0456e4dc9a4f247dc7a94d9f86c23d423dfc64505de022472c82bd251e1efc9aa83b9063d1f4e2ea8f530b6a10f472587d30c61366603e827d05063d2c4638f489ad71dec7a24a29811228a22efc1db03c6077c7ad8f4309c6160a000c2610bbe48fc00093469a9b058c7a84d4984e609e47a492651ccd34be2f1848525024ad42138015004d319e7ac8c5582d23d425e8c43f149b11b47a94a2b8a8246ea512c06f0bee3d74011867f1b3128866a48f42942f079c7a24a059a9a09724f6cf5113bf05440aa8e6708863d624edc0cf029a3d1a4e5c4ef138f1c847ad49c582a23d422fac5e307b6121421645ef8bea17ba4ddccad0a1e323a4d3cc8f076231524b9c95d17c225a61de8c3892bb0ed41d88bce92b34c741da83b117a113b68c18b53077a2d9a274c4e909da47c24a6cbdf077a30da4a4c0cf040d13c627886bc827304e40b8493d83be134c097429781120a5a498c4871065249658c850f163d24660cb8e0e921740a4450890780261092480c901218a438c13a8f1a9203240413e82771db5240685a82831dd523f647e89011ce209ec737490184fa0a147c548fd9f563e5c73f48f39a5e43a2472cc67254a3b5246cc3c717c523561d888d3876a2f32467c5570ab228ea461c58120b6031a104d29f04123a6413c8fee916f03cc0cd4209841209ec74441799dca230c0bc88b71dca230c0bc8ed891873b94140828304ee3ba245bc27b1dad22ce24984d6914b3f2433e869890170ea41d08a76900706d44bf480187622bea2eec6d12135153636f91f88a2f0e9c1d48a4c8307036c3a7874b0ea2497405d87910ef64d7c0c144b38a3615f2016c0350829008e0168023209e25a446f402d805a008c1d888e50c5e2622016c02324d200b446a862f123100b6934802d209e0744494837d0b6212cc048808f0a9a145c452924b11bd153682780230c5e17742a6895c8bbb00b49a889c68a9b008c317829324d2413c0e8892906fa12cc048808f20d605fc459429587622572016c29500461534315802d11c90a562a680230c56413c14a454da09e25cc2a6802d803600b42ee47cb822635ba38fc3791c41177650e92690bb912ce2598023137618bc479468d8916141425846418c82156c2ac89d08c8322dc2ab88c28a2f240c9a888fc8973158c2068f2a83ab023404882e680470754011802f23520dfe28c811b2021075601181d5005e0e742d3843283ab07541bf84b38abe416a1bfca2f142e02f4502858113b612342b686c30126023c1bf88d30966413c4c1817f074a41fc3208d1a8967234c048808f20de05fc28b437f8ace0dfc28689ca86ff155c79583f523b50756011802f0866008c017861b0db646a428d81d4852f0be439b420984fa0a147f341d5870e1c0a04fc3b11305026635786b90c1d008e04c809f10020e1c01180bd017e242c104809300560244047861b256e1c9437f86af0dba277c0ea839f02821614341829704fa438481a90dd20ca436c87285d51e610a5e47288d9075a237a14ac3b111bd082630d837f143905e613e8285050642ca04fc907041205e4259809f130649a4291409f896649a404c890704fa082451784b3013e05e450b8283050a0244493866705260e8c1bb92971c3a04844ed85570971027e1c58061017e02f40118093011a0244047890b0f960e0c86e8f8d20ca436c8649035019200ec23e83df052e0a5404f44b39362233c49481798a2e234c4838209145e0264141828504fa02fc016817904d212cc4698907041228bc05f80bd0122285c34689b1042a080c9388329124e0a4c849468d8ab20e941048a2f0d1a12e43339269124d1a3604786c313b622bc1bb8a0502fe372225cc209145e49a46b58926896702fc0168269120e08245178099050a28843608665142e12cc48089b0896715641d28203205908260489351144218841a28a2a82f3234c04c8179096608240468091011e418c7c490b1035a0d1c7f244b3811a) (q (ReplayFast.packedGroup 6 0x76c06080bd1ae63b8c7af82831eb20c849ce829100ee3d4c7a48039000a36841f091970dc213742e886010d7a2184948904b05ee3d3c8fa8f4c8643022c0078e708507003c7a5827d058e3d6c226807f255a289a03dc3e9001e3d2c13e82c70c3603146b989c30eb246dc2e8846d1ea60104225807b0e7e48fc5038f4d050646ec42a849d032e08bc15c42838b4e195c3084011801e3d2c13e80af058e3d6c23f8f570022112c526401185063d7c05782c71eb6120c7aa80110e7e01fa163c00f1e96076c1634283815e02e40078f4b03b6121c7ad81fb1441004691f80bb0172003c7a582830ba2281c12e82611e9a085c008832106b23d0a190c1db018a07dc0fd8f451eb611fc7ab83e90cae0ae490f838b1ab10a0e95f80af001e3d2c0ed82831eb60b1e0fd92431e850a0e05780b9001e3d2c0ed856908fe3d5c1f492e3144207dc7a28855089e18f47a6821d06e508ae06980d11e8e353473341bd85ea0c82070c07d089611147a991971ea900fe0f981f11ad63d0a007c00f1b3e3b9a007c22b1dd23d0c00781db018a399c0de80cf01c23d641e5812f23661d1403f8077089a110c01f8f5d1eaa49b47a4422b98aa0a0a0decf4703ea3d6c00781bd0ee608a63908f5e837b3d1c0f88f45001e031406080bd1ae208ac11082291e923d341cf83951d4e084457f8a3515f215641d481bd0f121e1c38987df058e2b4475682e281c3399c00780cf08563d7c3b9822104523d247a6803f00ee1d1c3e280e108b63be2215ce671de210ac01f853d1e9110ae0078ee9019e076c215807700164892215c061001e076c067830124910f2e733800f018a3d6426884d31eb63d540fc81f51dfa3d147a38f5d019e49b4774886b007e3d22141cf431dce0d4c6a68f47001e076c6b9816f06ba0d8c1418e1d1ada1dcc73e8f5f1daa0c047a780d3078e0c843e0925d1cde133409742839a9a05bc7ac8f431dce0d4c7a38f5509a624f43b787750eee48f40d787f705063d6c2418dc885073d54773836306ba0d4c6a68f47001e03140fc915b050608a491892850ee6169c7af83cb0c1d0a0e0fc8f451e9a0e7c1ca87951aae080c57f400f85060314134801f232a003a1e5c3531a9a3d1c42e80d31b390a0e1bc8f50801f031473382831eba003c9078ed8801f0a0c7ae85f91ebe003c7a181fb138d003e1418f5d0bf23d7c2ff8f55090a399c1e5800f1eb607d421543cb9cce031413492e904423d2413f8f4f1aa6399c7a8827f1e9e0f2c215c89f1e8d003e7aa84d51ebe17440ed8353025e1ddc3fb842b085a01d4007801306021cda141ce6703b603146b98efd05060a147ad8f491ea23d3c463920f06c20d741a983631e8603847a381f1241a3d148ad82db0ef60d147a6876f072a48f40f481891eae14847634773818a09ac2fc90f51eaa3bec3b94efd83f607d47a180e11e8d3bee7ae80c504d204dc7a18efb09aa3d6c0fa8f4718aa038277dc0c504d204dc7a18f5d06a609ac2e881db025e1ddc8d987f70e8a3154733844500fa001c2144773818a09ac2fc8f5d21ea3d5413483530ba2076c7ac8441026e3d0c269812f0eee46cc3fb874508521dcc0038f5300fa47dc7334ef99eba1a247a74ef1890a121c2408f551eb64aa47ab442b89aa10aa774c3531dcf031470e8268913f03847ae8e67018a227c1a988c71db33d2413f8d9d8d2a3d3a44fc0e11eba399c06780c51ae614f47a4827f1e9e3d443448f5f060221747aa85ff04d648c49298f4d099a13a40448f5b090e369a42ec1db0602121430484d51eb607e47a2915b010e1cda304c8a11b4e02240078f4d085a1744918453d818a418446340e19cce033c0ed80c501c23d7c76c853d05063d24463921b113e0d4c2e88f55088a21747ad81f91e8a456c3bd922f0eee46cc7a987f70e8a01e4003842708fa458a29eced901c23d7c73380cf03b603140308d731dce0d4c99c8f49007e4b2c13492e900ee1744304860b042e3d3439f92ad23e23d5417c8365257e36742418f571eb614f40fc863d06e63d12773c0e11ebe399c06781db1dce3d2401f886b00ee3d1439f81f9249a3d6c09784cd09aa3d5430584369dcf03847af8e67019e227c7aa844510ba01fc7ad873f03f249346b54ed981c23d7c73380cf03b603147a782f3078e0a143b8835324ce1f1419047719cce0a141e382f3019e231c7a4803f06360aec15e8f4d04521dc43ab82b31eaa174432b8d9d1ead038673380cf01c23d140fc89c6913f0314305920e90bb033c0ed844509aa120c44f830105e63d7c0fec68f1e9d038618081db1cce021c0fe8f550baa1214222873301c20a0c1108f4883fb07fc092817703fa021c180866b1cce35cc7738035045a088411484e91e920a64141860d10ba47c42408ed91ead3b9e06d8301018a399c07084811eae3b9c1f481db018a03040118e671ae6231c1a9922f1ea601748cb8c5922d618148d591a881c3036c04381db018a0382773cf49007e0a0c4358ee586a609a2771c06105fe175c76fc8611db720cc00293469db3197429e4ed785de4c9c7a74ed5860a09ac8ca830500da3d441ae8f5d00a63d4c0b48f59088e01442e585b506fa32043478f5f0e420ec47ad8c4906aa0e6a3e9cf5307b61f4a760c35903961e843fb84d30ee53afe2258ebd88660f847a94eb9861a3d7c06287211793) (ReplayFast.packedGroup 6 0x224031800b00661dfc38e80ed1e960bdc219830d006603c674991a881df09c414c8353099a1f52076c781035e1ebc3be92b5043a0d6442d825b062e1e52013c00b01aa00cc6b980ed01de03c47a2808705ee17840138f5f060e0c2c1868f4f1e9a3d2c115839500ca04f40d18f55089e3d6c2158f5703d211fc91a41a385ee009c7af83071e9e0c347a581a30456002c7a881511cce277c0a6807f0e863d1a0d1c27903b504f617b80271ebe0c347a5830b1e9a08741838f4f045603b47a280f101de002c6b985d10c0e17bc7aa8f5d04f614f40d1825c804f0bdc07880ef1ae6009c7a78303060a3d347a5813d0f320eec2e88a07138a399c13e8f5d04ee17c47aa43bb827a0bdc0138f4f060a3d2c03280ed1e8a1784043800b07764d544e28f5113b6399a09ec0ed1e8a0bdc0138f4f06063d341ca83051e9608742f0800b01aa00cc947923d053e062431e86450a42487c7ab402781e203bc01980311ae6009c7a586011eaa0b1c14c813d04d918060138f4b045627147338485006203bc07886011ea203b47a285e1010e002c018836104da17444ef87328c0335cc1428f5d1ea20d8413685fd2609009e6a4822b0bc203b47a28087001618047ad8487004e399c6a68f4700ca08ac9ac40278bc201940768f45010e002c97b921d0c1a3d5476d80268c1b00cc09a91a88c0300cc30084851aea3d52300c22b0bc201940768f45010e002c94180331aea3d544f68d2e8bc303b450b453d83ce002c06a8033043a0e545148a07031211f43cc85211eae4a3c90f863d053d13c6002827d1cf2399a215c299085613c2227c4ef05310eee07780ed090e12142408f5b1eaa3d5c8de92e285ef00940158005018d0b1e302860d0d79002e1768031001609a41808f5f07763d54163800b01aa00ac0028d7306a60cec22785d10c0610d48d580f1094a3d0c2c28f5b14363d5c32b82f71e99113e00582ed006209aa1ddc3bb06760b1c00580331ae60c0417c8f5f1e9a182c32a91ab05310eee00582ed006209a2163c2c706023d7a163c2ed00620eec15c82c6877700ac1768025001600cc00e80311ae6412c1dd826b086b180c4dc43bb80660e2c00582ed01aa001407884a501ea12847a1921f1e8a3d5c34185d10c163d541dd85851eb50bde76b82f71e9510ae329885487970bfc26a85e31d690dce24284811eaa3d5c049884a8643077c06a800322b6066c2f042c785f23d32040c279234d006e00283071cf2006c040429181c23d6c002806910a64b0c114428385063d2c13b8d491e9d0a0e02083db090a10ec2e884270fee1d243f991b305063d3c0688078850710ec02082811e8e0c1434a8e6b1eba3d0c9ce8d9909a602ac3aa4281819e01e213bc4170cd61a5430942738f4248fc3fb873f084e001c03e4163a4623d2a070cc6702563d546a68f4700d200140b18f5d0046110406382731e9e034c13b830d06163d2c7a683c701c2176c50392b50f824bb213bcf4f1eba3d547af91f724ca3d2414087d284e701a40028f5d0046031c7aa9327060e3d2c811861301c22c8a0b1c12b1eaa35347a38069000a49947a482731e9e47dc4298f53018e4c9c1ed843b060e3d2c7af81e110c627147a184d302c509ce8fb926502563d5403480051ea60f6c21d82831eae024c0638f511c9635347a380d306223d240a88f4303be134c14884851ebe0c341858f4b1e9a0b8c139827685232284212428382563d547a9843b1c9635347a380d3011611f47a881511e86077c269890a84ef0af456a412ba62a10cc0958f4b0bfe3d740118069000a47dc93291fb264e172c2da8adc84330d643959320825735347a391a909de3d0c0ef84cd086617440348005001e3d7c2358f5d00460d64063812f06161dd47a6807ba43a1d82007cd4d1e8e3d0c0ef8e891d2d002e17e8f4a800b003c7a580051cce002c7ae807b01c309dc74c407b80f63d3c0028e67001e3d2c09580e11d3a1a3c7af40e180163d740028e67001e3d2c98a80e083b72714733412b800a399c63387a100163d740028e67001e3d2c8fb919502560084070412b800a399c93287ed00163d747a985b5088e18c2070c5d10bb646447aa407b801e3d2c178800b1eba09ec0028e6703b647dc8ca92651ea616d40108f490432173c590843d088e3d547ac91a902a646442668f430ba239fc12e400b800a399c6a68f47001e3d2c34a8f4f05e2034c0078f4b05063d6c008807b010e002c7a281f71e8603841ac812a85070a0c0fd8f42850707e47a2800f1e960d6421a812ba45204aa008c48300223d52095c00f1e96001473392651e921c541398d9c80f70014733800f1e9601940ed871d236627147a1807b1eb607e421a8f4480f700147338d4d1e8e003c7a5807b217103860028e6703b604ac03dc4d118cd00fe02092488023121c23f8f5f007e3d5a002c0051eba00446ce403f87d211aa008c0111e8607cc7a380cf03ee3d1404381fb1eb600147ae800f1e9609e40078f4b05fa01940ed868710b23d7c49887bc8023003c7a580051eba004413c8d9c8023003c7a580051eba076c92180d11b3900160078f4b04fa00440678f4703e607c47a18f4506b200fc50c87752366001490e874501c2174499040118022003c7a5827d03b601ec7aa85db088a0bf496c407b80f63d5c045800f1e9609f41638f5b0022))) (q (ReplayFast.packedGroup 6 0x86409484cd000601f42258da11ea50356002806d0e8e1f1439f80610046031c993830d1e9e3d7c11582851b4a0ee40de40b983c64802013c587041500967a38e67004e00940fe402780f60014961802680f700bc04980231eae3d7423e846b1ea900960368024804f3d1c7338f4f117e3d2c05c83531e8e0f1c7338027016e00146b985830b0201ec26686e50a4212748ad8f45025e47c43b78775247a06bc0c4879507163d3415c86551c9a0d747a840b9878e399c01380af01721dc44638f5d1e9217e418d87571c4101ee0028d730b0627347ab847d1eaa182c274826a804f0c34012c8bf1e95002e0718f5501da3d14005848308fa3d6c4e68f5680170bdc012815d1e96038c7aa80271e86002c03d813d1ebe178c131407b804a05747a580e31eaa009c7a180d5015608ac7a78271060e0c0c0988f5f1e9a1dd42f1807a827b00940ae8f4b004e3d0c00580d506163d340f583591cbd00960ae8f4b004a3d6c0718f55000a133409e822b05ee3d3c1388307060615fc7af8f4d0bc61d849538158827b009c7a184cd004a3d6c09e81df13c23d1a09ec0271e8613340ae8f4b06b200947ad80ed1e8a001409e808b1eae15042c2413d804e04f47a1415d85ee00947ad83091e9a0c347af808900160c147a7822b004e3d0c03181eb0ebe05740ac80d5000a390c814415981da3d140718f550a4215042308f56804b00947a5815904563d3c18282f682b3038c7aa80d5004e3d0c0ac888d24ba00947a581ed09aa018c00592a306ca3d3418481a3045105660128f4b06a6009c071856901da3d1407a803104da09a44a88eb8804b05647a780e31eaa00947af85e305ee038c7aa80271e8603541818f4d06b2072c446402582b200947a741a381da3d1401980310112022c7a681a31ead05660138f4303da038c7aa84d50016035411581591cce35347a3823b1ebe40a4018808901163d347ab81db0cae447211dc22b004e3d0c0f680e31eaa135400581e98bc6352407841db81c63d540138f4301aa0e2c1ac888d0476363a0acc22b004e3d0c0f680e31eaa13540768f45001600cc018827901e2178c7af81590112022c7a68f570616068e32b82b90332487a0acc0271e86002c0f680e31eaa135406a902881e336a496b842c81db03c40768f4e81e303c47af8025804a00ac077c005258503b617b822b01e23d7c0778f4b004e3d0c0f280e31eaa002c06a800506163d341ac839501da068c0c484830a4216047ad40f181de3d2c0138f4302b23d3c11580f082b30bdc0718f5501de3d2c2f180271e86079406a800506063d3410e8eb7072a0d641e584cd10ae3d6c3cc923d04aa0622078c35901c6076c7aa40ef806203bc078822b02b23d3a078c0ef01e200c412d81a281e3038c7aa802500560014242920b1ebd03be0778f5d01e208ac6ce40f18ba203bc7ae85f30bf203c40718f551ebe076e24281a3804e3d0c04381e5027b0354005873681e3038c7aa8f5f090a009c7a181e5010e018c00580d5006600141a9813d1e9e08ac97493550ebe3d3491e87f7072a0624290865d243e3d5c1ef81e9085a390c7ad40ef804e038c0bb861b01de0c3417b40ef9f3e026430786b701ed038e07780271e86076c14d8e6701e2068c0778353004e3d0c03180310bfe1de49748f5d1e9e3d34115828503d6038c90a83ad0f8a4bb214dc01d232903c60d180ef06a6009c7a1803306b23d2c30592e901e10a669938f4a84ef13348d44271804e3d0c0158005264e076e1ac8f4a81df007407791951ccd03be0778f4f006646a425084cd0866009c7a180d503b6137c7ad81ed026246cc11585d1004e3d0c0058d73211a3d2c163860b01e63d7c7a2848720e1076e0778f4f045600cc21985d12352002c7ac81db23661d148468f4b0bfe3d74226931083b7009c7a180d5099a04b2077c0271e86035401980ef060a0c0c7a58f4d235210cc26685d1025a072e914876081df00ac002884a81c702240138f4300160354018800503d6038c7a780ef1e960c1409e873706e63d7c305826a827b0c140188ee481df009c7a18359043a038c7a781eb0112018c00580d5006600ac07787ab25060a7c31e86731ebe0c1c00d86831cce17dc7ae84f1244d038e0138f4303d60224031800b01aa00cc0718f45027a3d5c0e58f4b06b203bc3e792830782363c23f83c31e8e3d6c42181912325072e6b980e31e8a03cc07a82c7034700cc219413d81c63d1407a80f3006635cc09e8f4b058e10ca09ec0e31e8a009c7a181eb0112018c00580d5006608741ac80ef0f561f3c941829f266a0f0431e83171456072c7ad879d0af246cc09640efa4ba4ad409888870ec1038e0138f4303d60a3c03180d5006605dc09e81890a4203bc7a5821d03b63d5c8dd863d10ce038c13d81a308d63d720edc0d5004e3d0c0f5813d0312002c044852101de3d2c1ac82e11eb60874031803303b60a6426692a30faa11646b341db8ba20a6c3b08f5f0f3a28949c38d8f1e8d03be044800b004e3d0c0f58063051e05dc0ed871d236648543f38033006203bc7af82710ba218148b28f570c8a19e2138c0271e8607ac00580d5006600c414c84cd2546096e1a9826c81df0c3430580ee83b7009c0198031034625e4305833b24420a620d1cf5f090e12047ad8f572406459435c91bc827b009c7a181eb051e) (q (ReplayFast.packedGroup 6 0x281c3d0923f0fee1cfc21480070101000e00a80111e960bc40078e6704f208ac7a18f510072174403f8f5f01da111402984831eb6009406a827906b24c843ce923f23661cfc09680030101035626981671eb101fe00a80111e963d0c178822b000a12140f484cd09aa2f2201cc01500223d2c178800f1cce09e4115806100723d7c2f184850d663b7a01cc01500223d2c0078e6704f208ac00280ed0bb6111401c8f4d1cd2281a01cc9c10539006e29d819c802300e41848f4d061a3d7c00a822b001e399c0088f5d050a01fc7a48885003619143e08f57255a11b46c68f5280ff005401c830d1ebe00447ae800f1cce0a141848f4d05da01b4115800b044201fc9458f5308963634070874701aa1f1418e82931b762bea070c34513862c8c2ea8f5481ab003c733828508da3d4c2258b2480ff088400a800f1cce0a1401c83091e9a0c347af82ed017e01b40058f570c8a03546c68f5300ba00dc1f083e71eaa198c2228b24802300e41848f4d061a3d7c00a8d7300223d542ff8de70866270c1f68f570cc6191403f883511c222047a8407f9e9a0c440078e671e920b8c13f80e2802300448b1803906123d341868f5f002201fc24280150456003c733806101c21efc7a440e18b8a20d4868863a8023003c7338f53087e01fc01c83091e9a00541888011106a3abc7a44011801e399c7a9843f008201fc01c830d1ebe12141848f4d01120bb400a80111e8e038413f8f491ea2059c09e40e18456003c7338e59024d01fe01c830d1ebe12141848f4d01120bb405f806d002a08ac0078e670ba217f42f9826500fe3d5c2368f5300820f6c21f80e11b3501fe7af8f4d01120c440078e6708ae19141ef866301c22c9421f8f5300fe3d2417180e3857a2b8203fc00b1ae601fc7a840e18ba21214115800f1cce01840058d7304fe3d247a8807f1ea610fc14184271eb24a040aa928303d63d0a03fc3411cc900e603680150456003c7338061000a35cc9308f57011601fc7aa803908fa0f7c142827f1eba03b47a48f511ebe483c463836106ba0d8c17a85d10be63d0c35e81eb25064a04213842d088610fc2668f591ea61bec96a407f80da0014063802f004639f47ae403980da001422b91fb018e3d3401180ed1ebe191401180ed0cbe240a00dc2ef025500567a780150d2a3d7200ac02302a2005401180050bae176c7af8f55060e212a00ac01b001e399c0368f4b04fa01ac00a82fd02b1006e011800f1cce001400d827d0531006e00d8f5f0046186c0078e67000a038401c8f4b0c2637bc0638f4d01c6022450392b5247e1cfc03f800f1cce112c2268f531eb223ac7788a271eb500e6011803881c3008c070815180723d2a077d1f104d5038600d8f5f0046003c733800505fe37bc0638f4d01c6281c91f873f01c23d54242805281c3003c7338ebf001e01fc7334053888a1cb200dc02301dd003e02981510ba2006c7aa80e11ebe003c7ae80231a9a3d1c034800b000a08ac8fb80c71ea60bb4186830b087a0f6c7a58f4d18aa09ec044821d140e07847ac88610f423b043fb8f43085213340c4415180363d540078f5d02a23d2c2ed80e11ebe008c6a68f4700d200141488f4f04f647dc0638f53061610f47a68c55078e3d645898ec103360f420a8c0e11ebe003c7ae802300d20014905401b81c23d7c00d8f4f001e3d740118d4d1e8e01a400280c705da0c341858f4b1e9a09ec10e8ea30ba2097495a87c108b63a62070c00f1eba03842e885d51d463d52095c2bd063903860078f5d02563d548fb8f53087a31547ac92650b6a03847ad84cf1ea2054427a8cd50b96334a095c72102563d6a0cdc1511e8506261af8140801f003c029c2911e9d003e029861b01da3d7c4e29195004246a473e800e80a7392c115861b01da3d7c4e28f431a9a3d1c0708f5b090e077c7aa919509aa007c02988a11ea617d41ed8f4b085a174412d860880f7078c7a34039800a4c9a008cf5100223d3c18282f901120784067835300da00141b08f430072369c14b915b011e0d544258f8480730c140028373264e01ec7af401185f20a3c04481e1019e0d4c0368061001600141888189050a09fc7a88f5d1e923aac110819b007201e40088f5300ba068a01cc06d001600e40208f53034731649318f5708fa3d520cdc3c70e7e066c3e6838b1b1d004621f844900223d547ac8f5b0bfe391a0cdc00b000a1cfc3a287cd0f221e544a4819b1e8906260f083531e9e08ac0058005078e068c0c48f5106c20d8c1ae8f431cc60c8491241a39e9a023c7a28d55072a237a0c4c1e106a608ac005838b066e363c3e781af255a499c73183691e85058e13c822b10fd05667a181eb144104f62428f5905ea08ac221813d1e9a02240ac8f4b1a9224420accf59088620d41b08f4309a607ac485413d85ea08ac0ac92310279003e0078f4a82bb16842e64159888624440b1413d9a923d2a098c3e108d503b63438f5c802b008c002807101c6212c7aa80cf1e8e3d0c00a84d31eb202b60b38f50802b3d0c011800500e2038c4258f55088a02bc05580ad018e01b47a584f10bb600543fa842681c7399c1158f4f015e0c1c18283031ebe3d2c7a685d704fa281c0718f55088a09ca071ce67019e3d1c7358f4304563d3c1828f4b06b209f41838f5f0bae0c0c7a68a07247e1cfc3ce91b30156) (ReplayFast.packedGroup 6 0x1dbc3db84028feb1b043618d0a8fdb45b426447e791c23ec23eac9e70fdd1f4e237871a8f9f1b8c3e047bf87021efa0a2c14520c11f362498c8a8f830de43dfc32f06dd0a7e365829e894b1c2435e83ef894a128c01b416d87de05b203bc5e71a5201da3dec6bf261503de0cc84a501ed1ebe8488e128f5714442878b8e8f4f127427b41a1a28249bc87140c1916e0684060855f0cc6462203bc03d019e01da3d0caef15ee143c575479d811202147ce479997822ef43338d3e8f2b0a9c11947819cde18623bcc6c121e51dd60fc922c8e871d0c43847738d921894376473d8c521cf433c4771953e189451c47638546197a3b0c66507811d7e3af862b0c5e32023afd00d16211d563d383b1077a29823a3c0c9182d1d0e40484ba8e6f1cb41d893608e67080c4ff472da6b6156c2ab8a8c8e5734043328d048e2b32443368c928e2734e47dc8d3a8d63389c65842fd8cb21af217cc2fd05f24322353cfc702f63cea0d0c0f303410466249857509ad04260848119006d061e0ee818686771b3c19d444f8a06113a34fc1dd24a919f60ef812e8cf3155c7e046738da23e02331c46326b9194e33389848c8b079c639463188fa4b3a0acc6e102b1183616f91e48c13158c34f460581924be2300c32705c917fe28c91e68bfb1b8495c45f5899e48ea2f3c1a723910df61be929c8bc302147b645df83ee4842255c6650955172e36186a68b6b035c43a411181260442165c557059516163928f1e8af70ea44ba45798d96179a29ec6db1b8914ee3848e4c8a67154c84345318c522d1a27cc3e107d61322278cccf0ade336a274d2571bd624ea093c541024d061e0658186838f0794986401b83f2039c0e3801a89830c2c32b8db8890b1aac35c86b11bed11ce07c8d84884b189c21244618c5a1b64210859504ae17aa1c4d3030711116e36d8e8325364c4c18688c683574cec0d58e3088b31b2c2878557211d113e2ab8f6088571c942934429a4620e62213c2670465109636c842123590cae195886487971b0c6fa43c18d7e370a1ddc40d1fe10dce313825721e10d9638484971fc62432070c72901c10d8e8818fb5058244521b0c6e109f10d7e332866917090d361bc92c5022e47aa19dc59912690cb636086c3198d0c861578232863b0e54864431ba5d236ea184c37b1ac50c161d88b6885b30cbc16c42ff876a2d5217bc559149d0bc6196886485df127470942e3807e1adc96642e18cda2e6215ec3810573146c920429f8a12451a14dc50907110a663948e14852f125c233864709910a463328d1e8507168401f815d13d6015c746427f8bf24b2a139c27314960e845244273874e0e8c53a427187560ea45bf426b80b6351a057c7ef0e821094057807884d311fc2c3857a84cb03643b1426388fe4662075c0eb1d610986197816d171909766f18d2c84b7039c0ce40d5848a0354728834e84ab1294251918e847746241c886bc8457404c5ed42298b163814298421d8aa215b490b85328433198423982e8841700d415882b70616093a0c2c50f1b95011e02380cb0352461c0c241fd8062007412541eb85520ba20f4c2491c79076e33290d4827b047409e4137826e0cdc1b741cb8cf637320dec67d018d06be8c4834e8347103c128419ba5b64a320c4c32f06f2045c1a64175823a0d3a0b1c3791ac505662d4842f0c1d05461979088829b0cbc2cf82d91de504f61218e3c825b0ea41d08a7a8257344c2b78d24824f07e42bf40f1866e2e5a076c6ad0d760dba071d1590cb9038619383d281ab102c20984c1208d02b6249881681031abc3568121117201fe1a783f5207101ee1d38fcc80a70aa4330403f88ce198201cc24302460d3a013caaf0ab615646834025806e45b420388b8802b41ec8398d0680231c64007c0a908f5002e3618d1a800f4c6c2b38ded263d001638c81d8800714242878c888003000c0008f5500de00540088f4b05e2003c733827904560184002800701da008c063830b1e9a0224005928314524ab42e88d8d1d79002e000800b1ea9001e0008f550016001c7ab808b004a00540088f4b05e208ac0038f570116003c7338061000600047aa82790ba2465c01f8f52804b000c00a80111e960bc40078e6704f208ac0308ede801700140f581ef1e863d6c2778582800f00047aa89c30ba23d7c0008f550eb2000c00a822b00223d2c17884cd04c6272c7a14003802a00447a582f1001e399c13c822b02b202dc0008f55001e399c00a80111e9608ac005800502ea050427384ef1eb23d6c2438f5f01da11340b1878f1ea205340138f468003002c0028001016e000c01284cd02ea0502000c0111e9600e400a82f1001e399c13c822b0016001439684431eb20004003835300a63d0c0a084e3029e01ec7ad40538002003c733801500223d2c13c82f1007208ac39684431eb2077c0568f46800f00447a58039001e399c00a827905e2098491f873f0f421fdc000822b0e5a110c7ac8077000e177c2168f47099a053c7a181ed13c23d6a000c0111e9600e400a82f1001e399c13c822b001600140018025099a05041a980008073178c01c4025800601ac029847d004a3d5a029c01500223d2c178800f1cce09e411580f103d200e62ed80ed1ebd00960078e67000a49845e8801500223d2c178800f1cce09e411589111ebe03b418585db1e9a)))) (q (q (ReplayFast.packedGroup 6 0x132a1c8c80b11d631221bac4f10c5e18a46888b3e86cf184c82c861082472cb4091862b19a6141466341239636141458c410f821e048c2ff860b02a10d863148b0082b30ea41394123821e1464091410f821e0d9c2b491790c3605641b3802306c20cbc371861b06ea184a1b3c6e900460d9c1c882670c1638bc24f834c87230cbc374861b0bfa4cfc1c88bbd17310d9e30d8159004605441b0c267069904fe03681d8821f008c27f892506c212541978367027e0f342ae8df30a762f0408785e486cf125437184f3085e0e443034361924a13fc091c61b02b2008c0919011021e179402f80368247048c808413f8c16180c1b0813f06ce14ec2c04bc1a64a1312492c6e9165a4d0c3158924965b18bc31485111659269e4d3862918810dd62778374977b1adc275881e9733181c717473387521cca5cbc3371d1e49fa22cc56f08b12e562aa80ac971f0de48eb4b8d81f241825b4c6e306d909861f78260968f15bc284804a957f2aa42ad8abe89f70cbc830837909f60d225a1c3a926312a5e24f87da94f74cf46dd4911922229ec54b4a9f953e0eac5c94ae19c3e2b761fa823511bd2abe1d383c094ef08d48a44a17848600da470ca270c2a285c53b83bd11c129de50b83bd14ed29ee4888559198929de22a8a27142e29dc6f88879106221c440e88090e52310462390f9188a14cc71a81a7097529de1de8a76942f289c30a8729021a43e450b4455944e185422a4a1797de1b1c5f68a170ada423a22aca7b077a289c53d86cd1892084c394845516d22bec56d8c4d1537159c70a4a7b944e2fc45e28be924262fbc6f8855710e229d44818b5494eb0e8c7e644f189e229362b6857519a123ae37c88ea9493029c9284a29a5d240da09ec0a70279240e10989028d031a040634a27a3fe3c1a30cc6191b1508be11782b6944b3a2c1ba485f9ada217a511c2391ec928862ac87bc94370de44f64a198c4a33a250bcbef0aa22fb2503c8370ffe2ad24ffc93709891c7e08d871e93db046c8f5493194c615645f7480b94ee156462344c98992221c24d8499048608f401b47ed901624c46174565a58e0d2c121823d0d7618244de413d8aca37cc262849b218d00962b280a703ae063c6b7813d1c7a08f401246f98df230bc1d38b688f031adc35d8780803300643f6429d80320a72425c0191095129600c84a487df00641f747e780321f9a30ac0190c29042600c8108869b00641a640d5803203520a6c019029906be00c81ae84ab006412a425d80320972075c01901d5179600c85e48fb700643ed423b803208ea130c01904c106f600c81bc93cf006493049df803239924eec0192585009600c802493b700649a949cb803248224e4c01920a1271e00c8de29187006446149c5803239da4e0c01920bd14a600c8528937b006496249b98032402a4dac0192099245e00c89169367006475349ad8032316216cc01905b1261600c918892f300648b54111803204424bac0192095256e00c8e0092a300646f749498032375a1aac01906a90c9600c832489f7006427d493d8032463a063c019018d00de00c8036926f00648b64935803245ca499c8452151145e28b8a8507562dda329c3170ca518663ac861892630e841d28a849223156c2ab8a9a921b12242a2490b9e821a748294903822636da47ec929153923ae7e68b6891cf0cbc73748e19402313a420c6690cca2e523ddc7bb1c3d0ba605382e88f771eec42048678c56187459146f987460e845bb468580321684233866125ca0abc2e983ef23a610443428d5e8ba7006496681971c26119c2af88c3037a0ab432f405385523ffc02944bd867e04d407b432380aa015c71e429b846a062e08d8e3c823b00642e9406f8082033c964406d803204748ce406b8032029c44683230ace36dc29481d680bf099c5a14019831600648e8893713ba157c02f40198032239a034ce031445017e0c584bd1bd900664e48867031601ac03489bd0032133402f851f053626cc43885570916202425880f9070605c200cc9b510ce062c00c88e1137a39d40c5838322de21dc40c887110121b344d985570df212c424486a100da15a4847406d803201bc036806b09fa1b844e082570c4a42a43fdc72121c11be64d980f90df207fc7fe85690ff60d2a433c18b0032219c470cd971265219e0c583bd10cd221e443834e91bf04846e986bb11711fee037806b0ff522de2ae8e3e914323940d888fc910f1aec264418b910e0de40c543898a120e2244fc6cd0f79223605382ea815702ac03c4887a562062a442c55b21f9220697a84ba90ff199488f4875a5ca1adc7094861892e1d9a30ac61510ea475419a86bb10c2046c71c83830ac6132402e80370e9a35e230fc61f10fe34f43168cf090ff189c3108cec8c3f2c9c5a4861f1699218e2b78ec28c2b21d48ea83350d76218408d8e390486218a04cc6b90d5e1ad435d861519fe026243ac11b070647ac8eb82c890d7196c330830b2611219e8ea86bb0236094408d8e3900ba0e0c8eb91eb0592475419a886110d600dc00c886690d7046c8ea86bb0c11219e4ad803690c7182401b48618666475242ec40d0ac626b242dc565099521662d282210b91013e02791948c8b06a432241898312465242bccf922791eee3dd865290a704341da90049097023c8be84a504b51efe36f87be902f) (q (ReplayFast.packedGroup 6 0xe845b54b3594c20eac5a94b2f84e22a3239ac5970e692cb65e183a514c12c0e6588c9312ee327a39ac48b0e6a21fa580cb01170a0e8c61e4b01874e0e845b94afd96f20eac5434a5b94b62e141d58a9294b70e9c1d48a5a95bf2b7c61e83a515251e06356878095bf0ea41d08a8095ab02b465443438d760d0c56a489f9b96227c6044ad98e12497c24e87da955b34142ac8aac95ab18240d14ad1951e15646564abf951e15546524aab97fe155c60e4aa9948e15645ae41a3866604240d18984932b3f642ab8994928f327c549888519251f363e68c88915722ac2ac8946954f02b47088c8a94ff1c448a648df91be29fc1d48c38953f326c3468c8e892b148c24a48df87420e9454748b9851e4a221ebc12111be22e412483d694af1bbc754887106221e1479c82ea946b28d42ab855b158128d66818559155528c660e855914d906367078dbb031a286693580c69427065c2a585490d7642ea2a5c1970a95282e1c180e093bf090c08b8e3c892b282c24a44c3995a155c647412b825615b4729436189860d845474391872218743158b1293472a9c51b83a7146124d649a8a59074e2a4249ac3a907562e0a19fc199225903de19f80f692230cc4703490b9842155c60148cf80da26141a5484188b230ca40fc81f074e0e845a8481f97860e8c5a9477194ae2ff42ac8a648ebf1164544467f8cfe2d7c3328b628cff199c3348c248c530cc48d78db907310d7e1af8f93196d184e84c89348bfb2aa455f8d0089372b444678b2a81330264374862909351156374852301861152279c203265d126e08780990cfe13cc24d85fd0c261b24312891115aa1dc43af8b2f0756207a309c91117e6184c54f8ce319921b34287905289e7026433f84f30dd218a233fc0230c360df42e7c2451ac217242e786b90b4637ec02d8107006d13ce311862f013213cc56f83ab148513ce33f86cd013213ca33fc6230c5e026433f475f81322c943128cee89e7188c31784f316962b7c7b18a428cff043c579462981860df224dc09906f910be65d866717050096090802487af090449b4133893624f204cc0990c36268c1eb81330ebe043c5f8862b085d0f8e4208b910cce33aa1ebc61b07ae268c04c43d78c5204cc33f436187562e02099c61501330d8430d90c31426026408791510c5e31e41da8be881330d8408786e9013233e40878361142602647f883f50dd2030c1eb87110a2e18bc553813287af043c1b080990d8e3fc41fa86e90186242c377862f10e224441eb880925762e2c3338cd681333bcc1208ff100ba008c2cf86e101320f8c35e84a113bd242e01183610dd23bcc1208ff107ea030c5688a190662242c3858ef31fe201742cf86e114692866374836101862b447f883f51432242e3638df912152b462ad85571481242e48592bb15b2199c59a4a199426043c50c91c6954f0eac1d48ad294af156c7bf419587de06546d14a3590da271250cc02306c21b847798ff100ba0fd437480c30b3e043c1208099094a28641de8b0294330ef45688a3515fa199c1d58e9a94170e841d38b7087af2444829436186c2282c1eb867f8cfe1d7e1da875e9417043c314862b07ae1d7c492c3b515d119fe0878af10c5e2fc21ebc0230c3643fc19387290cfe0f5c10880c686c3284c3af83610a4624946f88a0b10e2043c50c862b147b0ed45f84a1996422c6451c88411685282e3178a0a9427008c1c189a78e52269c1e94a0b876a10be0878ae90c522bc21b0c10f0dd22384317862906c20ef457840998046186c04c842f1309269e1ea8211064923ae88b8aa70aa62eb20ecc9b303b1239e2cf929b07c240ba433c40d0b8d21767208d8090970fbc2a2481f8cce414a405c3371c0d1a9e78a856925e114662d185188c2733bc3338b9281c748c4071460f96fa0eac54545ff98a21424629436f94722c6c3018b1e826743f451e410f86f2008c08785ff081210444bc927d0dd217f428f836f0c1e04cc49e460f804625e41b7860f020e24f21b7c0230c3617244ad86ab02660dba307d26502e1182e120834c8bff043c30d85c70d561ae401185ff138e04cc9b546038ade3cf22ffc10f0c3609242e745fd8046186c298cf87081a21742e385198b4a0422279c62f0c462d02265c37902e1130e1d383a914ad12565c083a31871043e087837c872332d43128b1084e709cc0ac83a507562d9a077c0350042092a076c0ed01dd0df629888670a622864590410f821e008c1c8868f0cfe0df4063443582de013c0b94391821e186c87f86e307210d861b08afa87230cbc1bb928d25ba0db21baca13112509ae67a92e68247017402d8e3c821f0cbc087811b2659043e08786e30246160c0fd87c08247043c261832f09961b8c4738495086a180c335826b09120de449486e90a3e048c3af80231be2012c898887106ea0ec44d387371012128c25784fb087a0e42135c26706f224a426186e311ce1ba428f8123065e008c30d8dfd235e0d3408b826b1096499415f84a314160e7c15d83750c1a1a9a24ac0230c36207c2d584948997043c26584c38e1215f426144cb865e1b8c30d84cb04ce13cc2d48d6d0c1d13ce011834c89970cbc37180230c36184c3088d6d0b560d32261c6e90a3e048c38483751cb912562d4834c879b158c1e684c50986101c08443cd8ac6126449b8109081e) (ReplayFast.packedGroup 6 0xef461e424780d2327c03486cd013232c428486eb014e009464982298916276a10dc113027906be2928eea80d30ed4034418da09e0632075c665085d01a604c86cd00d20dfc075832b035e1cb4139821a835f06bc19580eb00d20264366837f048e1cb419886ed10e2207411487bd0cce2dfc1cd817706ae157c2998b7c86af2dfc827870b1b5e2df41a1c19912f61252114c6cd0dda21c490c8228848f2de4333824686571ba406181af835e03ac034837f0d9a1cb41af8099048e1ef41b08ac50a2d091e3968afd0f7906be0d780eb0d9a2ef45628454835f01a4075852306fe3e92075c06906fe02641eb80eb05e204f436686e90e5a40143758871101206ac7d2413d848a0d3c09e86b925a106ae07c8117020e0d0c25a413d848a49c41a781af0d72091a075c09900d20f5c1bf872d0d9a026435f86ed10e221dc4048819035603ac4dd8cad12d20cc44ef8daf162232942af813d097a2b645e28cb4827b03e408384b115b21a841ab8cb481d71b34376886f0f8e21c41bf86e90d7e3f5456283ff07f240141bf872d0cca1ea409e832b091a2664075854a8657165c195887e8a972a2c9498c3481d720e470f82350cca4864385833113be38f460b887f020e03ac24687db173104f624e855f24be1fb42af88391c3e08d490c82bb07160cc443f86a509224a8409e84570a8a152c461894905420b920d5d21910720dfc4c68c8f0cca387c3d482350ea61c2c19889df1c7a041c7038c91152e06aa1ebd1d902260f5a217c6ed10e2486441c842e87af36dc0ff86cd00d60914376887110f20f5c41889bb09861644656442f8b2e3f545c08e1e822312745d381111c75104e2468ae087af48643749005172508a6387827312221c2c82783310dc23fc4779859f10da0174120822886af19b485442f1848a49c44ef8e3d020e0bc412e42fb8d720cd419985cd0812104401b421b8f7a199c276413d9bfe19246d682fb043501a61da8068804b49ec08d849903464bcc0128db702ce04f2178c4090357305c01b40d5923a1f32034d16705e21b3404c86bf0dd621c443b886f10f22064408806901aa1cb40d58b5107ae1ef43338a4b16f22ddc442835707ea3fc421743d795fa2cbc227851683571b3404c91670dd601a443b8819035609147798c9d178a2c2a1a1c3f504b906ae034824505e21b3404c91670dd621c406a872d10de204443b881910123bcc56e81ab110a1a341fa80f90b9a1ae46fd41ab98f232445e08b0881ab046c1eb834301aa207404c86bf16a206ac44f43d7a00e0e2620688b68687035433389150267103428c8499026609420d5c0d504e62cbc82783311c7a0e6c0bb933b0c1e15740cc874d1279035606a9271048a23846fd874d08262612034c0990d9a459c0d586eb10e220e40348c7b19363c9c644406985e206ac39680990d9a459c1a1889f00d21ac21a1c6cd22ce1cb45a586eb10e220241c4872d0dd621bc43886bf0e6a01a464641ab8d9a0bc407bc11b22ce02641a180f706be1ef4443836081ef026408d80f722ce326463d8c9b15121994443896481ef026408d834322ce03dc0d54343a00e22dc1fa8fd515a106ae08d809922ce1bac44f86651342158c2b2849909920d0c207897313820f5a07bc11b0dd621e44188871103a221c65689a1151e237c0d591d70316277c652823d1be6055407b8a9f893200da443c70f0b2e3f5456b83f5046a158c4434389995a2a7c0d9856f07112d2e376886f10e21afc5448a8f0e6a2a1a57cc1b322112b765428a89150e0d5c54847f58812261224ad077127a1fd21ebc0ad19490bc617886e901850bc61eb849501321b3447786eb10e2486441c86bf191a326465686b10916165c8368e1f05e20fd411a8c3705d2148a24ac0990d9a0f5c477849515ba323c64d818509163e4c570c0a716952b7604c86eb10e248643328b93030a148c5bc8be915f1125604c88ef0dd621bc43886bf0e222b742918495167e1cd461983a316f52b7638786eb10e248645c480a7191e326c2458b4a87af459c1eb80990d9a1bac438883915ba32b4570906c95bb026436686eb10f220c408a8add12e6148c6db8e3303fe38d46524add8d9a2b721ebc40d07ad2b766038add1fa931461d38a54982f0a946dd4be98cce3f4a5d6caef175a28ca5e8c235048a387c5f04bc9848a146257ccb0f16122b4c57c83a303092f1612b833a9783166412b84210bd52ef62918968975b15643214b999c0e329a488c273122224d25c9c66517110d5e24586cd06ad2e2660385971fee2e0611a83f505d1293e1d483a7149d0d5e2cc8e87084217ac1ab84da96e70ea41d08a5e96e30ea41d38a4696a32dec5448c9912b7199c9a645199c4612e428c890491c3375412e85cd0d7200e20d1c6bb0345187e37488e086fb0df430f41198da204623fad07712b50f5e93d83d682b30f0c0ac405f8b56017a331c55f0cc5182635f87f4893312643044b4b8aae3aca4edc5571bbd2716030924884531c2c4e241e78aa208a20c2c5570309060e0f381828b6b00f42da445b8c6a116a134c1e304d10a5e2af82969393413c4e446478abe191a3d5c7ab22fd0b2e33282ca81ab49c406a425da4e209724e0d04f13b5193e82789c085d30ba432790be8f572e243d58513173520fe38893290d3a20fa59fcb3f16f20e8c6184b3f874e))) (q (ReplayFast.packedGroup 6 0x157c82d8036896b1194330404f896a49f402744bd8b8a18ea25ac383143a269a255c7070b4e12aa104c8a1041112ae7368a97006d02d606b80b4895315bc58f449987f63832027c615009d115633d932314520d12227c5a50b9910be974827f2371074682781d087ab15f41ea429f8e2e0a7a20ac4150bae176c89b4415a1b617548724413868a46e431d42c98cde0b221ffc7590bee385a1eac4f122750ac618582b08593197432f8093023908461c287272345013e1c1804f04220e0c94691af0592269a108c3ff04220e0c394834b0d5e10741ea421187061ca4634821102860f4c915872907060f4c1b58a1d06490fe6011849506f90d8621b836123510f568f583d50a3e08441fc43518b8a0d42162d0b51f1a0b1486443ff87061ca434a83d2809f499402743f9a07a05c21ebcccb228a33ca1a8c69308290b6e16d903e809f013c1a843618bf635b2000c03d007600021afc6b70d5a184a14fc29f224d0d5e3f8880686870fec77a89fa85231b04148432b820e125214fcf17087e44c212ecf7d0dd9006648284b9081a158c3a6904500ae00649a780a88453323c2828c9a830b2b042aa8d24822b29042aa8b3880d70cdc331897880d339842f289ca804b01a40128c2117ca01ac538855904060454601850f0406156404c8dd90de10456610809906fe061460786cb10c501ae034802518421ba408a91d912162fd4061802500d24764601850f17ca026461283fb02261bc44388839101201ec33c8b630d4201ac11a85ba822b01a40128c210132303c36585090dd621c441c82290e1a242c2a88115183222dc1fa840d184a16fc11a806b16c6250457a4229804a01a460786cb0132308428486eb10f22fd4114844f180508a60128069181e2f9461081150452148c5e942298a121b2c04c8db703fe218a07bcbd907622f1a012c02501ee01a4374807f01861dc20d1cb570aae2d72075ca6b0aaa304a012c0f70e2201a404c802501d6061455584ab01ee01a40c287710a460d5c04c86e916ae2f1c3d08239062e1eea075c09900d203dc01280eb1556068c2ab8b5d17d22bba0d1cb5717d22baa075c09900d21bc443880f7004a1c3438880eb14622aa45f48bac81d7046c24c87b3107249ec29181a31ba608d470f8be115e22d7c3298bce804b00940c2877115561b1c075418586fe3022012c54f0de20614438811b004a20e451888ab20da0fd426441858de221c490c88390e1a1dc4555859715ae2e048364111827a49c412289430692045c3fa40f780d21ba407b807f021a01a404c80f70222061403f86e90de2190c43c866710622d5c5a98b5d01860d0c523411180fe1ba409e824501f2044c083811705e2097414f83f5021a1bc44388809096a2f645fe8a650406295c7798c0081ef08a407b806901320cac3b0811086af2f7c2878bd8865708a407b806901321bc432188790cca20c45f08c1d17fe0cac536834384064422195cbe1031a2572114c0f700d202641bf8c090de2190c43c86650cfe20c45f08c1d181600943018a6c81ef01a404c86e9030a03dc08686f110e220e41148bdf183a0ea41d08e1f14d629dc5e642298de221c441c832b0e1e08a41a1829f06ae0ea4536883f14c50d5e19889df209e1c2c90c883917c22f4443f834f0912041c3ed8e0717c50d0e0898ae108261a740758be1182a0e847198bce86572f645ff83a90742387c5328a77178d08a6378886f10e21afc195822906860ea45368a670d961cd21a1c6bf17c2412439a8bda8453029c57082290d3a03ac605432b97b22ffc5fc83a90d9603ac5324185830a06aa07bc37f0e1e009407b429f96e62cb20d5cb71166903de034809901ee2dcc1d4818b14ce29ac5368235053d03de82480f6830b148c40f41119f422ffa040caad0aae156c5614069876a01a203fc4b9022101a603f80691962020419541338a3e437a088c11b026502064d583310102324c1cd81111b5e32a2088c70b0abe0d0a040c11b0a3210342b181e90482006203fc3b500d232dc03f835f170a1b3404c8cb10102324c2ab850f0dd621c453a8c3d0a46296c0c2408180d232c403f835f170a1b3404c86bf06fe4084375887101024d3454940818d9a02640348cb1196e01fc1af837f023640843758871107226ac24c81a30a4602046e98b0106ca227c2a88ca880ff01a43668099022201fc5e4813d05e203e4083811704ba0fd40d586ed10e220241d68a8118ae31342ad8511096906ae5e480991526324c642855b0a2213840d5407f876a01fa123c099078101fe034832b00d2044465b807f152632c42ac89ab0d9a02644ef83310dda21c44048247192606141ab80f91c7a08d411e8daf19520fbc1b086a50cf232121b0c0f919260264376887110721c2c4d586bf06c212f43ed8cbb0b2a12a21b0cc9301321bb443886bf193e251c24585b310c90d5e6588c93196e376c1fd8c84848f0cc44ef89ab02360dfc0c58499193e08f401b839b03322b5203fca93196215644d586cd01321c3c56f89df06622c54376887110de21e441c88090f8e20c403f8c930a1e39141ff83f915f2324c198870b196226a44d58b0312ee12c424486a10d4a12442dc8235046e38f44fc810704ae1f6c65d407f8ac6046c03f84c882230ed4034824723b2324c36680991962143c37580a713b6123465481110657) (q (ReplayFast.packedGroup 6 0x472106c213041a083a1c8c5a7068a19ec109926b1365084e2b3821284e7119401b426d991615446464213a272041413641d381d616c40c7c1130706084c81291391b6e35e2082c18f020a074a138cebb23e5047e08f912e84db093c32e82af006d083e50c865c83271c1c2b3846711fe064c509820e8303207c4da417f8cda1d8208cc6690e4d03ae075804f023200940acc5a70f990466315861d009e16c41c883b515e503ae02780250b6213b40ac80eb2646072c22b861f009e04641da86c7260221bc447908310f220c42fd85130ec60ec452f4119a60221c440e8809009e04641de8c37186a1b9c8b4818082332f745308bdf178605fc4e740eb8d8e1bb4027802502b213b42d88dbd0c3e04641da86c70dda21bc447908301d625643aa85fb0e42080c8a9411990de20444388809009e046413683bd187509b602785b10c3e21dc40c887110120ef48ae8c3508c21b9c0c0c22b06fe16ca08cc04f17ba2f5c373811906fe2f620acc4ed009e00940c0867b0b4e4c8c1a2845508ae4ba41368273074e056413883a926020cc47ee8a5284e7013c980887110f220c41da80eb1f9a20fa136c04f04da183c138827326020cc47ee426d809e401c01285a70e0e4c041e0887110de21e4334881d111e20c441f8b7d16fe403c1de87431d8a2d9c24483310be10606276804f0d8e1bb4438887710f220e440488191062060413683b5035509b627685790d8e1bb44388839101221dc40c887910620ed40c0422d84da48c4116865c8af31b1c37688711072202443b881910f220c40c0804f10c620fa0c0c6c7009e212c0c088650cf106065be8b7716fe2e0c56986e70a2611845bc837f030113b6027802508ce4c8c276805321f2142c2bc83b50af216c430f86c70dda21e4418804f22ce013c2fd804f004a1d542ac87950e7a0ef424484970b7e30c22bcc5b10c3e1b1c37688791062013c604822b12b21654027802508ce15e4335865b0eaa17ec2ac879489db013c012846726461b1c3768871107213b43d787f110cb268c45d89348f5f13b41da84ed009e009423393230d8e1bb443c883110ee20645bb8a4b17062b4c5bf84610ab2144c5bd849d0f5d1fc623393230dda21c441c83b50cf319a433c88bb19062a444b28cae8cf32c3c3f88a3689db013c012846726461b1c3768871101220e42af81ab1096218c5b08a4716aa2d7455484ed04062d5c8a986790ad22432431c6c70dda21ec3f08871107219a443188bb265e29bc1018c1e90c72bbc3f88a3290972f8c5a988bb15cd1d8e3908f3c8a17119c2af905b093a496c70981f90d161d8c063411997c62f6c210850b023120fe5ae8a4716aa2d4c5ad85130ada3cf2276c563004a416c24b85d309d9207e157864e8feb029417547f18ab20f023a1d32b07ca27ca029c46700a503ae07585590e851e5635b87ae822b04542ac90088e871544534473da5ca384c335908484e32cbc1388c508dcf0fec3f846af8e861bc2342c23905ad194e2d389ca832b4d440ca40bd803a02f2060c33101810c862d583208b5b1c2435744b58b5a12d22f7c553176501be030806e83b335bc0ec41958e0e1a1205ec0bd0329159608d85648183023c06045bf8a1e1cf2023c1dd008d0f4e32987bc864b0c941e94549811e024c2a445198a224252217c709115e125c4e54427935a212a1f2c66b231506065bd8a51174a060479e43399b7e49fc9188e8b06d50c8619c842685f731840508c5284330aa410c419f8456289c21089588037006c93882fb009e0d24190801b0692067c0ae432186f200920cfc40906f21ec42d0834f24e210bc3ca876681ef28941cd401b803624a408990250706074471e834f004a1ad419a401b82c6074407b833125fa38f48d783310e161ba401285a102ba1ec42178107028e045c0b08321135a1d9c70b886d07ca0f842f786e709ea006c4f740f7809e00940ae83f50a321f6c3fa80f7033e14448fe8bd6833f4c0407b886f111e21c440480a1004a16fc25784891c52067a3fac519004a05741fa87db0b661fd42888a268feb16cc980886f111e21c440480a1004a16fc1de83b5095e30d42448e288fe3144405041d1a6a2074401247db8c361ec404c47cd8c3611523ddc2a704311e869a8893d02b918662d386188ecf041c08b80368ec3281c70f475387360acc3b3474d862e3bb239ac6b704aa1732393c2390a950e2631083888e2f09b441a90d68713165c887893280330e2400c46e184da10bc42c46cb9a6e2b241018cb88d6310841b942c983fa0b22357c55f1bd90cd61a785670d761abc35c8335041621ac0518467218d17fe360888283d70cc471e8e19038a07aa1cec5ff0739194e34d854a8563194c15845ff8d6e3c8a282c5ff0a0a33ea34ecc370aae30c22fdc8d51299138627085fb170d1a4e3608fde8bf713842fd42b3818a0acc1cc401b80360e6a329c03125dd0e8632983a08cff009467b465387460e9c61f449f893e3e3a1d0cb7507422e1a1f9c6ad0d560fca324c657056d08ae11583bd202630ca321d3432682364a309c5950b7517ee1d48a5c8b7f1d542ad85b39f5a0ec41da8bc685631984158865a8b23249c1498982898b147426287190e0115765278afc89c30eac1d38a9484170cc44c2820b09c1152e3608ec88a6706741cd44e18d7212d44c244c98cc6) (ReplayFast.packedGroup 6 0xe9c333863d05a60a3c1cf817708e6006228ec523159a2d345df8cbd265e080c69c41e788ae079a28ac0cf11150c362fc830d241d13f6267843b0bea1fcc3e8851489b314842be44c586ee0ce215ac04f004903b628d80ec84fb046c13e84c4850b478c37c4219870e27b20ebc5a1043205720bfc59f0c6a1b6c81788c7061a46a4741416d848a006a073cb1b02da33540738cd30c42075c1428c43235e36ec11a828f267a05fc66b4285809e0ec463d40e783ae013c63d80e70c3a0a12073cb8b009e31ec1d381d702da17744db83b507622fac62191af1bfa383c6dd824901ce48c44e3836b203607dc49491d71fb6096c54c8cc119b2156c08787bd0cce065466b41d786f20ad20b6c51d09fa334c0b6866b0cf6335c2ea8cd90d8e02640eb84d90dda08d44389219156a0a3c3008c7b076236fc621451d971613f46698b1b0472147466c85d58db618dc20e451d89fa334c0b6867b09b113f615a86e3009e2c6c63d84fd17160c5c79b8cd9021e006c11a9333049a18cc4738ff089fb091486186350036336226cccd70b2e1994211c0991b1105b60b682b4850b0ed45f5416d850a3cdc66c816d021e18cc211428599ae136479b8b1b19b20a145c586c715b618cc66944d999ae3cdc66c8099260221c441c842319a6387c26bc23502c5108e371804f18f62c6c2cf90c3003618445c58235049a3a8215acbeb009e0ed463d4285809e31ec1428beb004a37341d68c42850b1ba430d930110e220e40b18235048a334c0b68e1f19ad05b658d8cd919a618ac9808871107221dc3d28285171605b431d90ff18f60cbc1d88dc7188505b6383862b260221c441c88770f4a0a145c589b71b1605b427d42858c564cc411c88bb19ae335402786e30c3231ec12691c084fb1aec8ee4279884209e2000c00100f109e613e82791e5e09ec7774279850a09e4878427da2423c2413e90d2841f019c045847d250507f629182b483af074c012413f827e148c716413f8846159c1118091018619bc07781fd0c1a017402c8e15027e11ec4f581d70d16196486381f1041d108e39291e3153638b2174c6650d821de46d8879b07ea08d441482e8852f255414b8195184e17dc60284970ba50a5e2ea8c2309b229cc2118467264630ac14b8c050bee309c2768c7509fa147401884d70af117de26c8a730baa2d941d5842308ce4c8c61585950cd20f442ff83fb17ed0a5e26c8a730baa2d941d5842308ce4c8c615829707ea103461385950cd20f442ff45d580a616b467b44d9832613645ea44d7892e12746028c110ade14044f486728847156461142dfa69a40aa167c48b0d9e155c2b785010ce60b7c30b8893112a22644048815106225dc26b858b00920b3c21188168a3b19ac33684ed185913661d8804f17cd0f4611c8af6868b18842ca85ea82b321c4437881d111e1d0a076c6dd0e05038e2fb8436800b001459380ed068a18cc59181590b42006c071908b0d0e13621a2c0ed000a18ec076861b000a2c9c590930110e220e41a28b251c3e0f4411a83b1235e2bea1a2c345009e4cf44008b0689b3429c70b89c30bc6427a0accb2502b203b4591866d0d0e429a0acc63301db001459390a5013203b40028b270d022c8a076c10f02b1001607690a5163e001451c87050ab213fc28e851b16322c6c245856f0da2162c416882f1056202440a888f12ee460426c867301f217540928b231bfa013c3e78a26800b03b40028b190a3a42f43568702800b2c7c07690a5000a428438186dd066900162ab84ff0a362c6c2b786d10916162c416882f1056202440a888f0962136426b867301f204942ea8d831646001449c40ed963e03b458d86dd0a361c9438046818c36043c04c837d0fb620d46af908b232e176c84f43d1809e2c1a137c04f0dcd03b626683d1214e1a046f28637164610dc2c1909f018a07ec2f180ed04de422a1e8c4cd1bca1a0434486370b0603140fd83d101da1b9e4928b068d0315bc85146799c2e11b46af465581820d22329d24d246e135424189070ff914ce15985328c93436c24190e0813f027c4d845918b2228ba30fcb1707622c1230ec2451ac5183e1ba91ea8b4b169411f85cc8b7f14247eb45af8cda199c84b45798abe119c97744fd871e195432491c489db168497240e38442038a232c56d19b91156204841112f1101e2038b4f16622c9c332859707f617fa1c8c391080e36c45a74407962e0ea45224391968a1564522433986721b8c5cb43758dbe1c9438081490f810cd6280850d163508b61168b9b0ab62952076c6df01da0daa17bc66d1bba1d8216fc3750ce509b628590f880af015c054426189260872116c55705ed084e740826c841b1a0432e41d98e0e194a0eac70904c104ae383816d2645028e2b184b5080e119416f847a80db03ac05180a70ace074c0128707231a3544345888d13c6075412782a3047a01b40ec40a383a6009437485b10146041630d82c906f9028e07581d3004a1ba4051904f09da3ef4345824f03260e441068105045a10cc35b86b908da084c9698fa719f2147c8b0915522be43dc2f1812a8593169c22a40a38b6203ac0e980250ace1c1c8c687cb02261a2c19a81fd0592028c02e89eb218d13b607581d321820092109c6b70d721aac2d78fa7122e3a4427e814f227104162b3865b0cbe49ac4d981052272))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc480931b1f19001e00389008027037c06e80df02be3bac009803b21b201bc225896121c618dc28d843680df037c0a490350026146c073803b21b2133403783db075d01be08d80df099a045c0af8eeb0076436402080cf00f21d043db873f0fc6055c27f801501f2100424584b1100e204403790db0eb2437406d90650182049c278847f0835049e86d84cd09fe382c87091811c8e14fc36286070be20d9a06dc7e3249a1dec13186d9230101be06f815f1dd600ec86c8041019e01e439f87e30026194c87084b30a42157c318905b21ba049c23190650ece021c06d821700dd055e00980df1c16057c77580cf02ae073c72b41578076436406f815f1dd601040d280131f1a02743a792ad273a181487189610c6e270c766412f92f6438a009c0df09fe00ec86c811b0a3e056c266815f0292422c7759035019e0104097807900261cfc926867d038e0d4c07c8113009e03ac6438ce70af62a8a097c0df0236056c8458149206a057c77580cf0a3e133401d90d91c16112c4b090e309be1a1c34a824d21c24394867848705ea41c4832812f022e0302097c56712f5004e02080cf099a01e439f8741249a1edc4248013080504466be8e0e81bf046c06f90df19f2013c0a8885281bf037c074812e81bf438406f80e98e4a490206fc6e921be00ec86c80df2116161c27e875b086e436a06fc15702863bac81a844909a2039a01dc05b01d2436c01d80df21be0a6c87084cf02210a6e06f803b025f160c4f081fb0869037e08d84750076147c7058e5680770c840af8321099a03a486d811b0a36052481a803b01bb056c845403b9dd611dc7c6846d21ba0a8c22290e308fa0f7c06485b71c1200ec21685d103521d1c0ef873f261e49343f18849025e117c06e80df0dae16643388792835318ec34a829a80773bac064803b00b61fbc94a86a9013a0aec0d281a906a219548324321899a03a486d90df06423bac23b846d1f1a0b0486e432180b64652099c4771f1904460738443064103a602d811b1c1621f408880e9232e167c7368ecf0db633e409941118222016c21c887c8223016c1f0887d0122008c9a88433219246a48718635009e04448278151004a164221cc3e1130a24f41a443afa1b60f743ac90dc8643465477542c188860a8e1d78604853717147fc424d89ca137442f422d8e424392109c7fb21c9068e0ef817b82a640d2098c449089a110c86c90e30262436a022c17b008a0aec16090b509824322040c4e32069009e42c8730802b020402780150576009c0d18193076a084a10dc7072256030a0d1c081077a0204027822c81030c840138015057626540c9808107620c84027824c81032f1c2ab8bcc80d7119c972865f0d6e0a8c14d92cc802b00540138903004e23ac0c9806b06420ef40d14015843602041908015004e384467b421b8872086c190806c8437009c10d84c306420ed45554439804e23ac0c9806b076245da190c929004d064e0c9852284cf1b7c71b424d97b2155c5ef422d876a1a72040c0270a9e395c35a89d680d72dac2ab8b6e804f10e40138771076a1cb2013caa50e12153c1908aa50e12153c72b8027021e4c0443887b300d608b43868711066e0e6414780810bfa37b424d91230e5902061268337154a1c242a78e57004e043c980886f111e15a41cd853f032a396c0408fb91469093655287090a9e395c01386c7049a0204133866d146a140c2a3806b045a2a94384854f1cae009c320849b15b617f431984948a074d8421c83b10e5910e655287090a9e37b2133c24d154a1c242a78267064337b439b4267954a1c242a78e57004e0204087930110e24864035870d066e0e64703828f087228d43258ab50dc6164c2fe86331fe214ec473424d954a1c242a78ffb10e901ae552806b00a616b439b406b8a0617f40408597154a1c242a78e57004e1c342118235049a01ac0528d5105d5093628185fd154a1c242a78e57004e043c980886f111e21dc40c88712432165c3868267146a0cec3368579049a22e432542678062165c384854f0e1a099c190828f054a36b432584570cd64bbc24e878080d72a9432087090a9e395c013810f260221bc447887124320fbc2bc8a3500d616a438d872913921cda2bcc54f0e1a1a9c959406b954a190403586e30949140e55287090a9e395c013810f0c824c04437888f0af202042818a350c663fc42cf90771ac210441f789ca8af30a0c2d0803f054e38a420883ee8a072a94384854f1cae009c087930110e2486438d87290e1a1664336864b20661cda239c50325790d5612285c88537159c1aa854480330a6c2398c7705e2006214dcd3d0af22b3414d8d0d0ab6013c65e83a90bee35041be829119e117de2fb80188537013c65e847318ee0ed45c78c2a80332efc14d8d3d009e2d342bc8acd08e631dc65e80191a8234e40ca82031a664cbc678856d0fbe20c479e850d00fe343214dc04f197a15e456686c10cd20a6a2fbc4731b7a31da165c48d059515e60278cbd076a24a4615451d892e15e2239c04f076232f2173c2a105cd0f960cc8494856316842af8467093a065415842df8ada39ec1f2909680332efc333863d197a006469e86c10536148c566429b969a0c5c1d38d3904060b7a00ccb4d177e32f418b83310cce18f42918acd0a3a1f643c287b31686343469c829b159a) (q (ReplayFast.packedGroup 6 0x437404580131fd20024775803d019e0a040f287410e8a0be494a8791053a07740fc8f8d20ca069c13281a280130104872808121c207fc00982170012073c17c820d0539002604090df21c207fc0098fe900c60024033903521b6030486c84ad038d085e870808103fe004c06580d31f1a433c04689dd041b07ec0b741cfa1c2010487281e10002437404580131fd24d5497b8833252a1f143c581dd1f1a023402681cf034a069c0549065057607e40638307219e0f1c18f41f1a38643620e7c1e10002437404588330f16073c34790ce83bb07840098fe9036227540e782070576433c1e18d5c8083078400090dd0116004c7f48301008243640ee8f8d0086032c0f880dd03cb01840f241f180263fa40ee8f8d0362032c02090d90602078404090df21c2000486e808b03e23bac03084432506436c2da8d77206907c60ee8f8d00263fa4065804121b20c040f0808121c207fc00090dd011605bc6bb90db00ce4d5494a9265058a27520f2d2070501077602081a388ee4362020c30103c2020486f800121ba022c0098fe9095a010477581a3001223e40c141c7800243741ee80131fd2012420087e50fd21f8c072845d01fe14840d281a71d1641920d1c00121ba022c04090df03c20c040208eeb00263fa42928f8d019604be9a493548083018422480cf240e0102060cd7702dd020604090e10002437406090db08fa019c04580131fd204bc86c8961087a068c87186950d0e433c87280d305ea4d5494a88db030714947c6412fa1c2020400090dd0182436c0098fe908ea11dc7c680cb036204bc0a98183206904be7058eeb088a04ba040d0e100263fa404081c71dd600f406780790e824a5423b82a2838f47dc040c0810253032c06781af1f19020600090dd0182436c23e83df010243640e3878d0ede1d040098fe90092019c04580791dd6068c9aa82ed02a640d406b812903ba023406381f920ca0ecc95541dd8102004c7f490d90092000486e80c121b611f41ef81c70e8201e47758153206a3e340d881838306061a0e3d3770002437426c845c8103030486d800121ba004c7f484cd09c647b404090348183004c023c4df2352391c2be855f09f2147c022c637256d00060228001038e4aa4870400188e23e34000908b00263fa40d8846d21b20124022804701823baa0e3c001211601143ac83af0ede4a5418e41ad80c6037e0309035016f054c77540b58cae0e3a040d1b5215d000605a804502ca037c2668095010a11b486c804500263fa477580c9038e06b4832800107d2137c273852921c240d417683af01ae07b48d990290e8a121c9ce90e508d6438a000ceeb099a11b486c804500263fa486d896100021cfc91b924d1a9e02dc32489210101071e77580c900263fa423690d90092071c060c9610181071e06f80131fd211b486c80490806011206fc46d008a059406f875912c1037e009804508da3fa406f9065035a059477590d90092030206fc085008a004c7f4814f206a035c8d290e103da14a4176875921b6192426a80df205103d63fe84d50eee1fdc6a74045808a02d62388f8c808b0114845822d21c2071c022908b045a43840098fe90362437c10b81fb016a1d9419040b58f1e0772022c457016a01148708eeb21be03d40e3c9cd20c903d606480131fd206b4132829a816b437c0098fe9016a0fa48fb90d9095a46a48c881e50296133481a80f520ca24ec44881c681eb46ec2d3809303e214a407a820d055a2e7207ac3e9236e270c3ac80930062007407a80f309ee12ac51540b58536436c86f814b206a10ec86d83db00263fa4256804309a60f3c93c80b701690f3e25680430fa90b3692291b50be908b60098fe90086437c06581e30362161c6a541e580263fa486f846d21b212b41f491b713861d6424e81e5045a1e9a022ceeb01920112116d0e100263fa486f90d9095a40443ad8ff10c863cfc0368ccd1a0e11242c3841b1dd5079629080131fd213bc2a0903520ca079427440df8192037a022d0dd21be3bac0098fe9007a382c238846f08da3e3486c844900f203043a081a5036206b494a908b20ca35f41e790cf008a08b2162c095058a42d416690cf06060aec02783288837052c845418380263fa40218183013910660a590348807137c8708c29075f004c7f484cd09ce4d2c81a435180264d147f4430f810a004c7f480d703da40a449082ed0ede14a494a88db2115077e20c8e8a830f004c7f481b1008640d406b81df02f613340c3876501fe236c014874b0a021f8c82a8631262e436a0c3c0131fd21d3c46d417b80263fa406b81b100863194857404780263fa422b846d08e20c7486c8f8d0e9e1d4494a8085019649743c8804720ca0d440a98759206a1334857404780263fa427f80d9030e011c18781c702f50d460098fe906a207e42a0857f099a138c1b3d0af20690d4686d806700263fa4870864903c6049c9aa892105da40d40fb89e68643004c7f481a701b2437c444829a863b004c7f484710547236c7c641dd80263fa43be85d903ba433c4a8831c83bb07740e7429b88da436210bc1ff002613fc0b741cf81a636520abc52d24ad049e26784d502f6437a06fc1651dd50106020828081bb47dc77540dba1ca0bd486740c18c0a032462d407d8d2a1a1c86790e505ea4a1a037c2ed018d00ee775807d0c0a) (ReplayFast.packedGroup 6 0x3bac004800121ba004c7f490e31b4200a481a84771f1a0324021844d21be011c870847f03da0ebc187876f20ca48f40ab404380263fa400b8eeb0c0a1cfc926934480530024871802300263fa400b8eeb007a001c845800121ba022c0f98d77078a4384176847f03de084c4ee90cf11e603444e24017800e422c0b291f7000e422c20c90df21b200a493290b50306004c7f480d700c612b400090dd07ba0124045804d0086005a026c00121ba0f740098fe9095a0124026840501ae08dc08087690f8a01f2026c0131fd2035c25680490fd2010e0728100805300a40098fe921be4364256800121ba0f7402480072116438c011844708021f94926924521c207d44218729064900a60098fe921be4364256800121ba0f7402480072116382c0d2814b206a035c2b380ff0ed625ec3f590e3088e1002004c029000e422c004800121ba436c1ef80131fd2052c775814f007a437c16084431f1a02bc23b87b703e100a6003908b001207cc86d84cd0052437c267858321c100a6003908b029e002686d8007211640d4004802909a6059486f4029801240d486d802921c2001c84580131fd2059486f82cd034500a686d800121ba40d4037876f26ee18c42909295247a0024003908b03ea00a414e90c9008601e40269065033a1dd400e80330c9d01360098fe9072a3f147c6804d01c202a2021c007211607d414e90c900263fa406b81a50086355c8324043834a001c84580131fd2023c0e089b91f1a433c02180cd013900a686d800121ba0f7c23e9035005210b4037876f26ee117c33690e480f3001c421908a80df0d4481a402980263fa43f991b32689002681a90db000243740098fe91dd600f40378029001247b2014c0291dd6436c22290e300ef382c899406fa06a436c26684d500de4382014c0131fd23bac81a80d70002437486d847d000e422c86c896101ea00a487084cd13c101be00389e1211500a60248d4f00131fcc3fb91b30e9202ac4904007813601bc00481e3000243740098fe900f2001c7c680cb11b600a43a7874b0ad6497405c90af01bd001e04d806f000e00240f1800121ba004c7f4808121b604a4107807724ba0302040c081094e026c037800121ba002423f81e30116382c06c84e7075e40d48d9806301ba1c7203bc06f00263fa400390d9009200240f1800121ba04a41079281255a01da03cc081094e026c00090dd000e43641ee80131fd2002423f80db1f1a038c86d80bb016d01de03c91ed00ee3baa071c00121ba11fc70580d9075e02ec3b740db87ba236c8a7845c81b311e438d87250a3d02de037800121ba002423f81e30116019c09493548103004c7f4800721b20124004800121ba02dc83280d9034e14b404080fe818325840a9812706cd02de0098fe9016e07dc81a80d711f23e3406e80131fd2035c031806f0002437400390d907ba002423f81e3011640a49aa93770aea117205bc09b00de004c7f4800721b2012400090dd001211fc0f1808b016e030406d8f8d01ba038c775806125064ab492e8079273a258487183af086e03c631b851e81c7036c0c140dd819e06ba06dc09b00de000486e800908fe078c04580131fd2032c0d6812e8183004c4308250816f02dc0d2806f00263fa400390d90092000486e800908fe078c0458eeb00c2033c0819282816f05dc04d800121ba14947c68153030d026e00090dd000e436400481ff00263fa470590df095a026c83280b70a4204c4745885b0182111c87189f503bd030600490df0b0e331205bd0df00263fa400090dd0012001c86c809b20ca11fc1ee8131016e09a441380bba6ee117205bc1f70ad2000470584cd099e392486d91a9086e0fac7308ed310ba03c204dc0d9034e14b444480819bd6179a03bc127001101be17990cf0d1e02da020c6950d0e036a003c1ff0026001c8fb816a800f0204020800121ba002423f81e30116004c7f491f71dd6018401e80cf000e419404781f70136438c03790df00ee030486d852107be3a2c2ef80bb138a1454107856b250210b42e881a90dee3ef2037c06100024374004847f03c6022c2c3806f0a29030603b90db23ee001c83280c1000243748fb8eeb019e0184004847f03c6491a060c1f70177023c03740b78602439204dc44d088a437c86d807789ce3682003ceeb019e004c7f4803d00c2010400090dd001211fc0f1808b1c1614b403b85e70efe02ec3a8871d0f160bb410383c3062a433c34a8329000e0aec04d8f8c8103020486f80dd20ca023c06081f7016e000486e800900263fa4030803d019e01e439f806f0171030600480131fd240d40718eeb007a033c03c873f249a194c06040e381ba000486e81870265037604090df0012000486e80131fd20364296869f0bce3bac3be925d02a640d43fe80c1a15e436c2668da08103010400481e300263fa42c380dd007a0a049578a1e8083004c7f481b1026500260ff90e10102000486e800908fa436c24090e50082437c0098fe901824364256813103f613bc6a191a901c6468401984c721c6333408781408263004c4664041a1be004c06090d9088e438c07184ef02dd002602090e50102437c00481311dd605ec0d1d1f721b105ee02090e50102437c00481311dd6438421d844721b6438c29280e31f1a1334277817b2069002602090e503c2020486f90e10002))) (q (ReplayFast.packedGroup 6 0x320451e80f5043233b207ac0df189203945c8804f19020e9c4df810f260221bc43c888f1062004466e8ce10aa24cac1e0866b07c6093c2c681ff04062a7408f818081cb036c51e804f1902012406f8c49066e371c06f8c4919da1b1c08786ed10e221bc40e888f24fe05dc67080e501ea0ea447e40f5821e037c62483c10aa203c60088cdc81cb33ac386801119ba119429a863f2655037e02783b11901036e0278c80819b307c1da8cae819337a461140c18c660b22057c6371de641dc0bf407b8b4e1c9431b86991f920ca2038caff015e31c406d8a01188e01ec63686230d921bac437881110ee20643fc87a510e220240648015005225ac4b680c118ba147c346842108e646fc26d83f707fa035c0f680cd08a62f3409280f900e2132a066c42104ae109414482870bd60bd424380750b3a48ca060d27d018101ee06d80af18e2280400a802900f625bc7f883f51be243f44388c5d10120bec0278709029a17ea057c07b0c7202bc6369337019902be62380df0ba201ec31c8c470856317421b8421015d038e31a90c2819308d40b180c881bf189c57f40dd9e0a1bec78740db80fe01ee0648c6b01ba31c406f8c6d0dc624a453e837915fe013c61b8c470c5a4c04438896f01b61c7c2b28b6f06ca4d5c03d40db809e30dc57f8c470c5a4c0443888090d8e00a400a8a0107f62b14442807b05f631bc06d8c5c81bf24a41bc8aff188e18b49808871107225bc45d8b6f20c213ec2b280f90cc600a450086af18c1037602780490bf5036e1368b6e81b30e1c13e40cd9fe2116c1f080cd02fe4c4a066c6390dfa1b744b7859f113a116c052840909ba08ea064c04f11a630da060c04f0bf502ae0558b648173165c2ff40af870e44d2052ce730b91027619b80f680ab2564115915d04f2289a028c6ab04b100b62d185cc803f41e48529101222619147d94011815e00b404e90f90326157c82d80a5003e00442338463067e00dc028893d089d014634887290152044439280150e520094270801106361a2c34b919500aa08d41138051206e0df406480b880ab00940bc80be80a308d41a388f3080e2d2200fc0a5066202bc04e90f90326157c82d87290e4a007c02a80c10ba60acc06386910d2e466c08b8323002a0094270831b1c7a08d402880b90192101c3168209154503261c88db104122b3a05cccb9076a309a052c55f20b602e405240c1803a1a4424a40b9803e00841a64055866202bc016809d0326157c82d87350182008423d80b900aa38f2052c09d21f2157c82d8193005a0044233833f08c600dc05283790c5102be016811b116d00b6016840f013a103468c818a814b0aac6df402d8246157c82d802d08ce02bc50982ad018d00b6064802d067e03242af905b006e26b421383e70662157c87c8a13013a0cfc0c987290e4a15a4304858315b214ec01284e10f320292064c0c90abe416c208840912ea0f941cd40cb882a0682064c69121f103062a1839a817f2c5c05dc3b515ed02e67dd805708f502de7dc8897067502be2af8467073a0b8c32f8197037902ae1e88c26814b00543cf888f00321c4c7dc8acf1a1e32fc6c88732813b36ec04e855f20b6284c15080c6813b024c04e8919129102760558463013a150404980a5044a285a052c2eb05ca029415280368157118c018801d139102762af8549013a157c2a48545094602ac05289c08157157c50987091aa20b9c063409d88c602740cb89491382090c3fa409d8abe0cc42318547073e0a944ef803681370a5c60d40818a021b0c434407d891a056203cc3ef0e7901de36f90aa80df36f44b940638ade16fa026cdbb06f24cf2015c6c904ba17a2014c02b005201261bd860e808f452c78e4043a5320a1a020c717000100a6027802880770e1c1a4402b80763404683802b00d900ee683804102da2e6a015c041173600ec682804f1a0e05b4680872b0b2e108c11a802a8077013c646803b008244fc5cd4041802e013c6464017802e010c683810f2602010468283b118a6011c3348d01009221bc44785a11a0e1c1c4e8801b032a0b641354049808e010468286691a020ec462989d10cd646e412782af0699011e683810f074e00541e0404396560e9c00a93371e6e1ce46808d030c36165408c4041874e18f4333804116561c9436f801507023cdc4d286ff1a06340430d85990e4d010600a82471a0d00ee1d88c52805700ac6838163191a2ff401280eb075a07ac629402b861200a66468017876a2ff2009c0bf26a21a0a004c383006600ac01889bc800f1d9c1a54001802e3bac004800121ba022c0098fe90052436402184cd008e438423f80070896112487190df09ce40d406b81ed00821a5481480d1219d001e02390e10086004c7f480171dd600f400480072116382c02483af23661d1401d40498086004c0148fe921b2437c256801702e204d409c800121ba011c870847f07ba3bac01e8007211610043f287eb0fc61d2422e82630c0a148483280fd1f19011e02180170012004c27784df02e1010e003908b008e010c4f090e0808f00248d483eb086e00a486c80171dd6004c225844921c6437c12880f08087004c7f480171dd600f4003908b1c16010c01dd1cd0c0a03447c690cf08f235a44bd803a8087000486e847f005243641ee873f0fc6293422e402980120f8413b8077002e) (q (ReplayFast.packedGroup 6 0x3d9c26a822a8163064c0e2817080f702c40c980b50eda0214238807b0d66270c0bd40b18e4211c400680850326060c05880b525c202cc7c181c31cad02ce05a80850b0e3f2c042807b0d66270c08a8fd10df63ed2058c0b50eda11c47cc400d8326065405a8193032a1db4043800d056e00d411888550a7a1acc97180b1030615bc0c240b1a10241a42f1907c801b021c042800d08e23dda006c19503261db400683030651003631e819b08e2003405980b1010e02147b58f7b1ef23dbc6a285d704f628120cdc087010a066c2388f69033a3dd42c38182833b021c04286fb1ee1066e12f8193010e0214392807b039a1acc4e18f6b1ef6178c7b9419588e217820c9c08b032602140538d872255064e0538193010a02246bf912a8327064c8f18561014e021474f819b0dba1b7c36d86b325c61d5c0ce817b0bbe06520cdd1e30ac23a7c0cd819d223610c40bc870705f906760c980a7010e02147bb87211ef5066e8f185611d2a1c1c8954195830a02143908fc309aa3d9a0c9c19303f207d452441938ac216020c3c08501120e047cd418593220ec44b14183933a0ec403841818302265c1d889668303206c0bfc0870116273a0bdcf951f9e178c7df41799d2a09c20b8ce2d056e0ccc1a7416f92ae05961da892a82af252c12f414f810a02241d58684822b02142eb85db1f86195c3ce41118f8205248f54017802e045400c4017925203f493e81570222006c11a88710f66013c49a814f065e005c52c8a4315620c5c1cc828f05a61c3400880ad1571005e0ab811110f220c40a7801702de0c5c5d48165176d05be5998b4102cb14243014017803608d443d87e110e21ecc0278157126a053c087832f0792080c1cc828f176e345c168807f036a06c48a2801682af05b408780fd02ae21c441c832f02c6371c11a927d1a3a387c691411181fa059443d87e110e2053c494927d17522ccc55881111a3905960ab80fd029e013c1978929126a05bc008816482df21c43d980ad1b761c342aa828f14b2290c8918ac682cb21c43d98bb1167634ac18b83a7047219a46ee82d282af24a407e832f0022055c5638b951a55055e00880fd029e043c1978dc702ae19940b28ab9015a154456041658d8e0ea41238a210309055e6988b951595053e1978429029e099c00c414f809e053c0b18245196a08d408780fd10e220e470f8dbd1975053e0278caf17060cbc08a801901fa21c4214814f02a232720a7c0f1196a006c12482410d7e2d1c3358e0f02ee28b46538e1113922a44939895b19750456197837b0dbe10a41b640f180da286c0ab80f1022a0aec0a783a7074605bc0b2807110822cfa0b7ca8d0ebe2a1a0b2c33102ae03c40a783a711de37c400a82bb02ca32640568193194505960ab80f1029e0e9c4778df1002a0aec0b28c891b5e064c5d1416586621164553414f829e01b20abc1d3057616c49469297033608d43378dbf01f2043c0788015022a19a436380fd0782461443883a30d42202428284b1125229e2078c2bb0b6201b4078832f251a0ddc96e837082a7004458640f180da043c00a86690dd203c4557900481e301b4197810f002a19a4378887114ea053c1d38153047203c456b85930d4214ec0ab8c2f18fa31fc53f8c7882af21c400a8669206200a464981591915054e00290311611053e08780150cd20f0208ac1a501d619a408a83ab021e08d40a783c0822b0694075810f075619a415d85b107a6054c00a86150229054e075810f075619a41e9814f8e3e005208ac3ab0cd203ac08783d31eca03bc9808559002a19a4438887b10721f842dc8593022a0444803814f195d0446088932e822b005408a8b41029f3f8c217414d8bb644c20a5cbf7076a321a049c09304e504e658b8a4504062d1209ac4550b861f9a08cc5950c420462099c06525f504c62e291b0825f18ec33d8412825304a43748cf88253046c30a90610049049e8fa933d05b5048e1228348823f415c89e8147203d04461d386690f66200c82e4103821e1bb2080c245061101ee33d807a804f09fc01340ff8aa6359207bc4b90a6102f693881d0806300c405e40f58d761d4a078c62b17d100160278b07124a24a400240e581e20394184826e81e3039431c88e90482001412480f120ee233a002c0f5000a03fc07880f681ff18e407240f7809e2c1c06d8665164a29ec40040f1870e0392002c0e5070e03dc58c8a3901e2039407680e7000a013c58380e5163e12a419a83b513c244ec574814f0f7d03de0278b0701ca0e1c1d891d715f503c602780f1160d03d60278b071472039439280f101ea47a437340f594722c7c2ac804f160e0ea407284ff01ea039c76883b50d822ba499b80da81eb146c07240f184062c7a072c04f163e2c9c07280db00da03d4078837f0a12039a07ac06d163e2c6428780f181fa21e4418832f160e24a41bc8e1b06dd039659386c7163e2c1c0618a39040601fc58c8ffd076215b457d80111639037e4148e0681b7036c07a8cc701be31241da8bf1066e004407b8cdd01ca33b42f780fc81cb03945c883b517e22c8418b86df0e4a037c624801101ee0cdc1d380f101ea0cb466383811e6e0af42a68ce10b0a1774073857d0b5e0b3c8888ceb06da19ac0df40fd821e4c0207bc0df189200442328ce081e303d466380df1892154c07840f5809e) (ReplayFast.packedGroup 6 0x2374315807b047a090c49b811b046a01e441c805f001a020c051806d04a207641fa86130d6501ee0068dd500f60d3c197806c80f7017c0218087010a03e409088ad0a3a0ea405a81ba80d701ac03c87b300860214053890f12fe237203cc079008501ae3d98043001a0214044801b046a029c48784b711b9014e006807b00a601ac0b689d2814f0ec4021406b801a010c029806d00f6017c1d8832f1b8e257a029c07b103a021c0458dab0162014c03589f700be010c0068083047a0ec40368967055212d41a6406b80be020c11e824321f20fbc9668e1303f2142c2c140538116021c40e8dab00be010c006805313ee0ec4036913f12cd014e02f808300a6119c03580a7007e0a9c07986bb07de045c1a740f388ce157c96692ef0c8e03cc1a740a78d6e1ae4323834e80d7157c02f87070e36029c87d806a816301ec0b6800c80f7207402f8087011601ec2d080b1046a04046d5810b123e13b401f830b0022473a085c08b010e20746d582350f66010c0428089074e0b4418b810282031ecc02180850112246c1d382d1062e23b203dc7b30086021403d8101123625fc476410180f620743d98043010e022c0428dab020225fc081c04311e200441d888dc8203022c043881d1b56010c48f83b10022243a03dc81d0086021c04589d31b5627dc0088079876225c202fc05f001a010c1e1802500f201ea02fc05f00f7021c021800d0786009407e8871076225f440e808b002228444e789fc80bf003402183c3004a017c428887301f9017e00680430786009408086b30dd2020c043808b011201ec2c9869b0d42040c438881d0216030c1dd8ef30c66017c0ab8015014a41dc3358537139619343338255001a05b448f410b8086021c04583b112e200444fb8dab0a72274c80189e480f7003402183c3004a0404359808b01121944335805f00f621c407e407b8086021c045881d076225c4008807a80bf003402183c3004a1ba4041859f01863bcc3198ff102ae029402f872f026a3682080c08b01123742059c00d0d8e03f405940e386ba405a059c00d0dda1dcc30d809905921aca021c04f008501ee4fb89cf141101e607e8db51bfd010e006899d008622c40418079046a01ec059899f00da03c40878913065e07ac1a78dd302ea03e408580fd131600548a2811d10de038c0c040b3846a02c600d800c80f701e411a899d008622c400689a9016221c490c8dff0036267a03cc0431162003437480791352026403d80c3133d02c600680990de2143c09491d9131501ee70f8e551bfd01e60068079133e01b40218929116101e6021821b1161010e471800d0106021c0458043133e006c0b68241049208d4489899d0756156403d8667135216844c391710c5e21c440e89cf00f2265a03dc00d0d7e02140448f0c8087069400680eb00f6135c021407b801a069407580fd10e21e1404380850e1e1c345c681ba808700340d280eb01fa21c490c8dff13521f243d9883911c618ac04380891eca16e40a786b30d46244c0e58957074a0e5a006c043009e040449780b1010e022c1c3800d0f06206c1de895723ae262c6d58011132d00360278043133a013c02180b1020224bc006807b12260eac04380850ab206ec07c91df01650406006804f00f6010c48983ab01620e044ce855911c601144d286b30232267a071c53b1321010e03d80b100860e1c1da89090762243c1ba91de8087038c02183b511ad038e00683a9010e0214044831701c6040416a870d03721e1c3ef932e81c7038c11a8043001a02c41018945070e46bc1d68070820314bc3ee932e81c7003418b83a9010a022416887b90f0e36cc08a8043808608d418480b0808702c436f800d07520214044837b065e4cdc79b87390d66186c02186690b2a43b42dc4043810a022447d831705a21ed43d18042801b003405880e3009222a2071c00d009e0ed445840b5915a15544b3407b80f602d402780e3133a04040148a1b022b0ed44a2410193e21554027899d075202c4043808b010a36ac0c188250f1247840dd40e380f60034460407b816a00340278087011601ec45888bd139e0ed441088a910520504058800d02020dec4628a7b1bfe232a03dc0b5009e021c045807b074a0ea44ab8997139e208441480e31b7a26a2071c0b1009e022c0448dff1ba2267c07186b280f7156405a80b1009e021c045808500f6265c4e788250f1206ec07c90d123be045203dc559009e02d40588087011602246d98783103606044e7807b02020dec4fb8a7b1af627f20a0c00d009e22b41d888b0816b02c400681570abe395a058c04f135e00344688a151b661e0c40d80b102fe280a058c0b100222602058c04f076226ba006c00d016224a44a940b1809e00341da89ae801b013c006407b876a24fa006d1e301620dec058800d010e022c0428faf00f641d2058c0b1022900360068115001a02c61d8816e801b02c400689cd0dbe097c0418087010a4344085837b065e0c247b883f1127a1832058c00d139a021c04480b5016204564ab83bd125d02d600689cd07620594043808901630e04835407b838a4342006c00d00f6071405990d1016101ee03d80b3030e02c2059c3b526f902c649783b1125501ee0068193010a4b843b680b500f607f40bc80c50322150c11786dd0dbe1b6c0a092e30d6602c40bd87211f86)))) (q (q (ReplayFast.packedGroup 6 0x21bc1a3802b266643c477b8fef03de0efc3e386a30b3616740338483007a03441ad80d7006902a66418caf0c5e228c1de856d18760044653409180a2009c2d088a500d219ac011808d076a008c3638013018606ac0488bf314de2d8460f85130e9902460118d5f0c4a228c1d8809100e2025e23a91748123004c3b9887b0fc221e441880c30ada02445aa84f314c502460478755002229a2047c5130ab23cca046c0e5076a2bcc57786230a2614ac873801122b9014601385a1114a01a43358d5f232e008c45a80130032014400980c3004602ec009915700ab004c1da8a73184633dc1018e0f265e05dc3eb872300224072028cd5f0f62168405293510e0e004c0118c87162e2f9c83b86b1127a261465084a10d7a11d46e040278026030c01180250032009c3618051152a2e1c6598c87162e2f9c65f862712b621145e24051804e129c00a86c30026030c011802509c20064028801322ae0cc400980550f360ed44148e07185901560098667076a30b2028c013004619fa013c023004a004c07b8003076a3012009c0130c720842009c0490026014439286390a4e02bc45a84371aba01a418183871b76032c4ac40138c721c9434c854d0a4e02bc00980270656477a013c6390e4a1a642a68527015e009c20e86ab0b8e47dc6d0804f00a90146392808900a20d54044c2f1011101de03b8138811318e4027816d003e33da03bc0190192095c5f3820314e501ae0278c9d076a0ec4606801718bd000e5848029011e322c2b68089192a000c03b808d0b421c1c0358c910c4a1dcc451887102b219ac40e848901aa385c22b89cf24ea05dc70785b2811f004461883bd003e2f62046c00316f2022464a8029002a01ac64987150132199c5a388a3048e32242b4856d167e157447a8c8a8007022464a8003046a0232001c029000615bc644856d1916022464a826d011e01ac38a8c930112325435f8015192201b477088712432199455a87a9071a202c6184003811232540358c9116121894451866b0e2a27642d9927d00050236046816d191d000e0448c9500d6324401486cf002a000c847408f8036323a044c06b19222c240248088811b01ac648808d0c422c22046c01f011e16cc0468c9300da32546de833113ae1572047c01f17b20234649806b1922165400a854b0cd22de46de8fa4811b007c2d9806b19220cc417b408981162f6203bcc8f16f219a40358c9114462c22035c5d5003e01ac6478c950c660b24012406b992a007c036406986521a6202ec513005100ee0278bd700760cc48ff403b846a00ea006c00d026500d60069232806700342c7402f801a42e200fc379065e0d2400f805923d5007e02e8023061a007c307861b000a013c01a863b243648c406182450b8236ec32e91cb01524c0443d87e100d600bc0198362806b1b8c197805d24ca0f6400f8023044200d42f986bd126e1294371832f004649f4307861b003e013c1a580f900d204dc1cd892904b501a603b83b100d101de6438c7d11de1abc63c4069989e311462085050d5d00d6027803480bb05448f5801f009e0174307892900d246bc8e5801b01b603c4035c30516ed01a600f804f00ba145c02c80f901ce183c01181070236147c67c801507aa01a41208011099101a611a861b01b619bc6d8812f07ad01763078023065e18745b4863a806b413c14a898880470cbc1bc8349004649f401a807706f2286c42b8379065e0d2c083803500ee0fe2011c03500ee0de419786e30696016408380690046179402e8495057e03bc0a8902e80bb007c494810f1546286c666855b009e321c1d48379065e0d2c0838059004603e411e824509f6075406d812b19be33cc246866500ba0f2a034ca1b06f200d403b913d00bb49f467c4035806a0de40884035806a0de4197834b06f205241b540358dca1b8c36f892906f2013c9328369241e031428f811b042a05aa019ce250cda4cbc550820319c900be00f804f002e312c1d88c82803f0de400f802f00d60a7c830811b06ea49f428f401f82c6007c1bc8033024a00bc197805d028a0f6483080f9023605246a386df0dc618ec1be8068803f00cc1bc832f02fa00cc09d8379024a00bc197804f07b200d400f840b10da1b7c1b480010696058c07c8149097a01a4087801919f20532034d1351e36110c08f401f809e007c0194035865e1b8c436801f86f21874197834b02c6182c0a185c5011e02440468023220e007a019c37906d61f0437186df0dca24a4197804f0692286c907926523360de428f8172805f02241f68021065e00bc01a83e9012e1f9c01983eb00d210da044c3790e7646a4219806b07b20cbc715808906d902ce6118c110a0e2fda003c6b90b52001a058c46106ae373a053d1af024e36ea051c0d902362322045c25700830e1c020408989d60b1a043d03b02aa43da042c24d06c1020e1d3811880f70eac08c4079978a3ea4422406ba4ca0622032c5710cea228a030c559040215cc2c5405f80ca01841454053801a12bc248848f2465010e33382e0801b0034029887101fa017c46b83b50085017e02988710165014e029806b0316017c035881d0f661e14021808701160214044823500f201ec1d382d1062e040c4e788f680f7010c4918db3114d01e6198813f0731017e02f8dbd00d7014c3c2800d010601ac0b68079014e) (q (ReplayFast.packedGroup 6 0x24a4004401787f60012004c01700a60e1c051801f001201145948bfb011633f2004c04f003e0184027801f0012021c5454009800a019c1c3804f0ab600241da87250572325c0588045194d00262ad800500ce18b41c3804f003e018c0048bdd0522306453d939680cf013c00f806300cb2e7c60a4063802e004c029c01f009e407200bc01f002e03ac03180530095018e60a83bd18c5005e03285b101d6013403280eb01fa21c490c810f0662020c00b8089204e349c1cc80632462019c68a40898cca202a041c06501d6383c74587ce80cf1b9404e40658096007c027805300763052029c04f003e001401180c10c36014c030cb0d076a2bb2029c16d260221ec3f0805314d22f745ad84f31825014e1da8009003608d4033930110f220c443b87a510e220240b68a8b16fa264c8038ca3194e0c4c18c83c10a260194030825705860a24039807f0006020c25780530d421a9410f40838a264c0443b88190d8e10fc84780698e4217b2033d333076a3e8a004c0690012019c1d48ca50756282c5d7406980ce0ea41d5808300d22ed465580e100d2020c03383a9070632aa034c06901d60ce41bc80ea80cf020c0348009156e2af40758067098a2a2a033c3a714a6020c55e8009156e03ac034838b1b7a2aec033816281071754041804f15720ea46534083809e020c5458049010f0ed45344083809e020c03480090e1e0ea40438ca50c4201241988bdd00f236f46544083961a0ea451f4009801201a60968083074a01a2041c04f18690026044800901050226043800980120cc40b682450246075c55d8d3507520e146544009801202241d48013009e32aa044c00900262af2043c3ab0752013c5be408394a60e9c034c04f1515002631e83310e161c3c363801b02da026412482410a6603d437688712432381c0348e5b00120092034cbb107562ae2033c0fd10e220e431e8099046a387c0338c63156e0ea42628ca480cf0cbc38780fd10e2486431e816d04822db43858e0701ea396c00b403b86a603ac4b9835301d60ed401d8c9b00ce000c2458229151e156c36686ef10e2202425880f9110a0fd401283311c7a02b46528dbd00ae27aa033c353004a019c0c5805100d23f8c6de824a80d30d4c012806700a20cc41da80eb0076326c4d086cd194a2afc05686ef09fe0f32033c35301d625ca028c2af067900ee1da835301d60ef461c8011194a32b46d7837f000500ce027801f017d001600f80330baa00145f9804f076a320a002c04f00ce00cc00f8083108a004c06d80050c4201445e2803b14c60ea45eb4051800a007c03485d1010e00ca01dc0330026036c04180050c42211400f80511b622f1401d4083a432019c03480330026036c2ca80830e1e1fb4044866d1336192a044caa107523212041c0330026036c360801f00d201442e887a90cca0222033c01f006615840338bed010615b45f7408380660234336801301b61654041870f0d9e213c3ae912a80cf0234336803300ce001400980db0c42158412b8389076a02dc1938c7d0ada31fa046c0330ba201a4044c005010f022c5fa4083800a020c0348bf50b32019c02880330026036c31082e881071744019808b000901a60348067009e007c6de8f0680d30f0c033801f1b7a289a033c0330026019c02885d10066036c0028083003e022c5aa4067809e019c06d8b7700a200cc002807b02320a1454240678ba200cc00f80e501162f5a028c067009e007c0288a2680cf00141a985d1011600ca02ec38705710146019801f002a4054498404b809e007c0124033803e012c15a80510096007c01940518096007c027805117ae31fc1de8c2f002231f403f8daf0005014602580e502da007c06180230c364c0443d87e105fe4cbc1da8bef0406298a011c16d003e013c16480228097013c00f814a807b02242e7403380da036a015c51100b9009e04d8c2c8047009c38c80130186008c01286c7003616846af823507ea00ac019803d0dde21c443b887b0f6620243d287e100960c5c1d3932f076a0ee40288a6314d618bc102800d0519014610185fb10ce004401480a122850036999875514c629ac5378dbb00e60194147800d1ab60b42025c0230d8e0bfc377887910620ed45ae808f148d00f600d82490482008c05e84ff10a63e1c08489fe806700ac011808d0cd6008c33c80248057008c0128d5f07ea168400980c30056039451b8b0f16261564289862323de219c4388003101214640508b0b05622c32015c013004600946af85a107ea00ac5eb8c830ee60ef44388c2f101200444338c7d00064014050402b803608d401180251abe465c370862f260221dc3d28033195e2f7c1b98257083e0a2444d802a8067004c317930110e2207440480c3004600942d08513006600f4054866b25ca196c4338ca708ae39ec001403d8046004c061862f260221c44048513006601940154033804a357c1fa85a114c21564433800321fa02845ed82b117b900ae317801b004600943708d5f232e08d449682570d620d1c9998fef21ee021c188816702d2035c472802b0cee00ca013c09100a2009c2d088a500d219ac6af91f7004622d401580e5161e2c4c28986230a5645742b681528057004c061802300562f7c5eb8b470a262f6c02582b1249d00ae3638d5f0f6208d48cb80a90c4a1dcc49682571146) (ReplayFast.packedGroup 6 0x760c6870b00420074991801f20020b2200ec04f00f20084028801d0b42413c385837f00f60b640198331010e0154008808f0006401471a856d091a00ec415405580c60ed402a807500d20434335848d0ada080c0f38e1680f700741988e3d235e0574083814702c2465c27a90bb0f860e6a03cc02100a21684827870b009e01ac1da806505b2058a028c02114f601e40068019010e0144045811901110146010837f14f60cc42148609001a0064827805100f60e0c0358331076a4224032407b9c7a03e419892fd0cd2021c3d6807b0f0e02f474281b680a329ec028823501de02a4006866900321654043837d0a9502a61c1806b076a0d340324079870602ba010c02b0662413c043870b06fe013c05780211fd601e400686090152165c0588e3d235e038c00f87670b5608cc1478de10cd6330c30d87791b62005c05583b50005038e071831a816300ac385904f0662008403c800d06fe013c0578087046a36c406b80b080f33fac779859f1cda24f2010c04f06fe0064015801f0066008403c86670139037e1da806a80f3007c19880af01be00ac198866d00f2039a06fc02b010e182405480df0f3502e605c802a81b3021c2ff40c992520282018c03101310276035805b876a019201bc01f013900c61da80288043006406c8032803b00c4010801d03d2016c3d04031a6a200c40648e0f018a014401b40318062385c383801b13dd039e009806500aa01f205fc013017d03963cf881b05be39ec367845726460062002c4510009038621f800481b7110400240d98c4e001206bc62d00090356210800481a3141c00240cd8a1a0012004c4670011032e0cb8008819311a400440c583320022003c5ab000d02c604380b08103155c040409fa09e027a056c01f01410236046809d876a01d2031c0c500c5021e027801f015a0ed403485590081004602780bd000a018c04780ad002200ac043800d0c5a03242b7858700520dfc001829103660d0a008c04f015a023c00f807d0196003404e801100fe00248028003077a12340488331007620ac2c440cb819a013c047801f00fa19a406583bd1b7a0242066c04f013a002c00686c1009e02b4047801f00fa00140088009077a024419880cd00520dfc001848d21d600ec40340cd8662124c6de803b015e1e7a064c04f011e007c03e801100120ef40488331015a02f40028087001a18b43328597059602341bf818b004a08d424985b9007620da043c01f009e002c043866701950046027801f002102760478569013a15bc17780288017013c00f80cd010e02bc064807f0006002c04e801180220282005c0a11c1e00440bb800b0011033603483b5011d032e044820300d5032610180c5876a0102043c04f05e20282041d09f0df642b2015c04f010e0ed400f8082801b003401540bf801a02fa019c00d0065009e006802680ef003403b4055801a0152059c00d016502f600681388157003405540bb801a032204fc00d013d02de0068ae48033003400c40b5801a187a058c00d080d02be00684e0815b00347f940a9801a1e62052c00d074102860068cf6813b0034785409b801a406204cc00d182102460068c3e811f0034659408d801a3252045c00d148902260068a5c810f003465f4083801a30b203ec00d17cd01d60068c0480e700345a2406f801a2e82036c00d177501ae0068b8680d300346114067801a2dd2032c00d16c9018e0068a9480c30034541405f801a2eaa02ec00d166d014e0068ae28097003458b4049801a2aca020c00d14e500fe0068b308077206c5ac402d881200b201ac497001100ae015804f197100ae0158b3d159100ae1e18d37076a309c0d286cb20c2286c07c8d0b1dba49f46904029804a00a4012802b0baa01aa015cb0b04ae17441a98041004900a60248bda804b3284006c01f0019008e1ff84368037157c004400d804a006c03f800c8037012c012861b0045003601d800d004a012c05e86e9000a1b1c376887110de21e4404888f1062030c00d802b005200d4004856d1e7a0ed4532403b801a013c00286c70006144437588711012006e01280bd02da012c00d82490416001428886e90186030401184bd05062204004400da60221bc447887710321e944388809004a006c05e804b06821b1c11a85a1009e001401a8009001a000c28880a100fa2c3c0608caf17be0ef412b8071051217bc21f8068801b009402580bd260221bc4478035001216843748005001a030c015883d10f220c403e856d1e7a28ea01ac01b04aa38a2006d30110f61f8443b87a510e220243d9802502da006c02583410dd2013c11a85a1000a030c0608023097a00ac141800900760e9c1da932f062e0ec41dc83b726660a3402f807500e60034101802900e2033405084bb0bde094c1fb80fb0aee00d201dd301076a2d5c03e8b5c804b01b402786e9004a041401d8113007600944b9806f1b7604fc71e403b807629b45f0803f0406307201fc03b260221ec3f08be115e20094997806f16bd00c600485a1014a1ec49a8907708ce13b401f830b044600dc01880c68013014c009804f00123294004804f00a61c94030800300ba013c0048c97000a12646514009801224a41da805300120ec48f18bca80c3028c029c06300a6002403080c300c9014e030806d00a5018e03180c30011018e0c7800880c3))) (q (q (ReplayFast.packedGroup 5 0xea008c011007a0034005803b003219a400d4019801602bc00686c1010e1e5c41d84170006158c006801f1b7645d40c582350cde28347f080190d220d7a00dc04100d5004601e80db001a000c06b800b015e021c360837f00a60174039866910d1002e30a8003809e000c004c0110159000e001805500360024037806d00a20074040805e8013015400d8009007e01cc05a801d01020172004c0550006002401580150036002c361803680171ea43cf87d90ffe0ec4997800b004a0cc45078e07046a08e400c8ef30019009601c8070801706340644009800600dc00a800300aa006c361879f1036002c99185a708ae002407280ff01360ec400e80708017005400d80550032002c0128049001900962d880248017006400a801b00aa1b0c3d487d90006002c012c00d002e007c08286928017030c019800b265d000e02a801b00d6000c3618029001a005404787ad0f3e208c3ff80251fe2006436780270056168416f802c804f010c14782931b760242012c6c300aa1eb4407808f07ea007c066807d2576009c00e80248053012c001806b00aa006c11c80570056165c014801701b100a602a80570056013404a806b00520244149804b0472006c2b38015005635ec05c84572231015e00186c3009601ac02a801b002a023c08c80192646169c0728008805300a402ac0af031a0292026c06b009608e4001801b0052024414982d70f6a20ec00b898e8053000c00d801d00520204047402786a6028200dc01b141601341c580ac80370134013800d0cca00ac334806f0f5601b400b8057264600642ca805b00360e2c02a405b8d9e1c34246856d0b960e4c727405788ae0724004404d804e0034334803d00ce013c026403d803e00f202ac299016d013600686690cca00ac03583b5009a019201eca0b00220282013c027009e007c04f803d003a0282028c3b100cd009e013802b0cce013c024c09f003e00f404e402d8012385c2d086610616006c2e6847b239e063402b40278a3e33e4016803b018618f400f804f0636030405f8019086e01248778257017601dc0328099004e01f416e8e308093013c00f80d5006100ee00f804f014100b69a8803b0059010600f805a805b091409e802d0ecd00ee2d085a5047e1eea01cc20300c100460088e0f019636ec150904f018d008608d904f1b760a940088e0f018a0cc401c8a9e8023007c7078177031a00ec02083b5011e0084001848d200a004410e4021811e0dfc010884d00220982020c041075201f201dcdbb051e383c0bb82f1001a36f401586650d82063404381db00761c84369403b89261234018837f0119008601483a90091) (ReplayFast.packedGroup 4 0x1c2c737400180060cc438580090dea146c73783310736000c004870b06621bec1a48dfd0dea00340af800702b6478c00f81490636000427f861b0a7e006400586951e32003c75280dd1e261354069801080334104788909d2252449426a80cf0023120c01740078006002437d8dfd02b6057c28d801f009e0cc40a4870b06921bd4006831b0002413c35e80070b821214053868700224104788909d117e442a008c0030df6000427f861b0016003c75280dd008e0d6446c400f80020384821910d25d6211a004c003003e00241c380188013000c198904f0e16013c1c391dd23c6045c083834900120914120893d0b8a170424f80111772008c00d871b0de60fc4007401b80061c64380809307e500260018331070e0d248ee80a3209e1c2c6dd82230c1a1d9c004870102620fc438c847a8013000c19891dd209e0e1c1a48dbb04461d9c379917508ea002200cc0e91c92383a008d19b129d002600186db0dba0022005c00b1d95003625f81308017000c07080850105002621b846f07e5000e001807f00160024001837f003e0064005800d015e006c3348011109a0ed4059401180060dfc2de801d0136002c00c80870022003436087a90062204c459401d8016000c2b18035007600840c58fe11a31006e032800b01bd00460088019831a)) (q (ReplayFast.packedGroup 2 0x44b9915d014608ac36a85fb01a217440cf859501ae00542d98017091612bc40688050ff220642dd800504ea0d12000c003070e001c000870b0012002c37f87d307e6000c1988387069237f402c904f1a1226f2005c725000500260018725012d001e00183870006000407680030662001c36d8436800f) (ReplayFast.packedGroup 0 0xc1c3804f003e000c0098003000200140228958800b000c39282b90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43362 : (runProg 6 (evenMask 217) (s43362,get4 s43362 0) p43362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h63 h64 h76 h84 h90 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43362 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R Z7129 u28 28),(R u1 Z4 1)⟩,⟨Z762,Z4642,Z762,Z762⟩,⟨(R Z1734 u38 38),Z5468,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2651,Z6396,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3873,Z7396,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z983,Z4975,Z983,Z983⟩,⟨(R u7 Z1993 7),(R Z5592 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6730,Z2864,Z2864⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4172 u84 84),(R Z7650 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5109 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2243,(R Z5768 u112 112),Z2243,Z2243⟩,⟨(R Z3120 u122 122),Z6823,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z615,Z4415,Z615,Z615⟩,⟨(R u76 Z1430 76),Z5241,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6060,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3447,Z6939,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,Z7170,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5490 u112 112),Z1773,Z1773⟩,⟨Z2670,Z6464,Z2670,Z2670⟩⟩,⟨⟨(R Z272 u38 38),Z3967,(R Z7449 u28 28),(R Z272 u38 38)⟩,⟨Z1051,(R Z4998 u100 100),Z1051,Z1051⟩,⟨(R u121 Z2125 121),Z5623,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4226 u112 112),Z7716,(R u90 Z485 90)⟩,⟨(R Z1207 u56 56),(R (R Z5132 u84 84) u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2295,Z5805,Z2295,Z2295⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6857,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z650,Z4448,Z650,Z650⟩,⟨(R u62 Z1504 62),Z5275,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2538 121),Z6160,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,(R Z6982 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),(R (R Z4914 u84 84) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1826,(R Z5522 u100 100),Z1826,Z1826⟩,⟨Z2729,(R Z6568 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),(R Z4095 u112 112),Z7518,(R u71 Z327 71)⟩,⟨Z1079,(R Z5037 u112 112),Z1079,Z1079⟩,⟨Z2180,(R Z5663 u100 100),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6776,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z545,Z4340,(R Z7768 u28 28),Z545⟩,⟨(R u90 Z1316 90),(R (R Z5173 u84 84) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2336,Z5864,Z2336,Z2336⟩,⟨Z3352,Z6883,Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4494 u100 100),Z680,Z680⟩,⟨(R u31 Z1574 31),Z5308,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2590,Z6240,Z2590,Z2590⟩,⟨Z3547,Z7020,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,Z7316,(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4953,Z942,Z942⟩,⟨Z1897,(R Z5559 u112 112),Z1897,Z1897⟩,⟨(R Z2770 u118 118),Z6704,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4138 u84 84),(R Z7594 u28 28),(R u1 Z404 1)⟩,⟨Z1114,(R Z5069 u84 84),Z1114,Z1114⟩,⟨Z2221,(R (R Z5687 u100 100) u112 112),Z2221,Z2221⟩,⟨(R u121 Z3058 121),Z6802,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4384,Z7851,(R u76 Z588 76)⟩,⟨Z1375,Z5217,Z1375,Z1375⟩,⟨(R u126 Z2384 126),(R Z5992 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z6909,Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4594 u112 112),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u65 Z1689 65),Z5437,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2631,Z6304,Z2631,Z2631⟩,⟨Z3619,Z7075,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,Z7145,(R u1 Z9 1)⟩,⟨(R Z780 u12 12),(R Z4651 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1744 102),(R Z5474 u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2657,(R Z6409 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,Z7412,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z994 u28 28),Z4982,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2083,Z5608,Z2083,Z2083⟩,⟨(R u120 Z2911 120),Z6735,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u76 Z470 76),Z4195,Z7684,(R u76 Z470 76)⟩,⟨(R u71 Z1167 71),(R Z5117 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,Z5775,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6832,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z625,(R Z4424 u100 100),Z625,Z625⟩,⟨(R u76 Z1439 76),(R Z5248 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6092,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3458,Z6959,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7185,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5499,Z1789,Z1789⟩,⟨Z2680,Z6488,Z2680,Z2680⟩⟩,⟨⟨(R Z294 u72 72),Z4063,Z7461,(R Z294 u72 72)⟩,⟨Z1058,Z5015,Z1058,Z1058⟩,⟨Z2145,Z5628,Z2145,Z2145⟩,⟨(R u121 Z2954 121),Z6757,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4313,(R Z7745 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5149 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2306,(R Z5821 u112 112),Z2306,Z2306⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6863,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z654,Z4455,Z654,Z654⟩,⟨(R u62 Z1516 62),Z5280,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2547 121),Z6180,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z6989,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7255 u28 28),(R u1 Z44 1)⟩,⟨(R u90 Z910 90),Z4923,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1833,(R Z5526 u100 100),Z1833,Z1833⟩,⟨(R Z2740 u61 61),Z6620,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4103,(R Z7568 u28 28),(R u7 Z335 7)⟩,⟨Z1084,Z5045,Z1084,Z1084⟩,⟨(R Z2187 u122 122),(R Z5667 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),Z6782,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4348,Z7802,(R u76 Z576 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5181 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2345,Z5930,Z2345,Z2345⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨Z687,(R Z4506 u100 100),Z687,Z687⟩,⟨(R (R Z1632 u28 28) u64 64),Z5422,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6253 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3591,Z7032,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,Z7329,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),Z4958,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,Z5564,Z1914,Z1914⟩,⟨(R u62 Z2790 62),Z6714,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4144 u84 84) u100 100),Z7608,(R u65 Z421 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5090 u84 84) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2226,(R Z5693 u100 100),Z2226,Z2226⟩,⟨Z3071,Z6807,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),Z4392,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1387,(R Z5223 u100 100),Z1387,Z1387⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z720 7),Z4603,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5444 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6324,Z2635,Z2635⟩,⟨Z3637,(R Z7097 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7151,(R u1 Z15 1)⟩,⟨(R u76 Z790 76),(R Z4659 u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1757 102),Z5479,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2661,Z6428,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7421,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z4986,Z1027,Z1027⟩,⟨(R u57 Z2093 57),Z5612,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R u104 Z2921 104) 120),Z6741,(R u120 (R u104 Z2921 104) 120),(R u120 (R u104 Z2921 104) 120)⟩⟩,⟨⟨(R u76 Z477 76),Z4200,(R Z7694 u28 28),(R u76 Z477 76)⟩,⟨Z1182,(R Z5121 u84 84),Z1182,Z1182⟩,⟨Z2256,Z5790,Z2256,Z2256⟩,⟨(R u62 Z3193 62),(R Z6840 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,Z4435,Z632,Z632⟩,⟨(R u31 Z1458 31),(R Z5252 u100 100),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6108,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3472,Z6964,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7205 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4904 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5511,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2689 u56 56),Z6520,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4071,Z7489,(R u7 Z309 7)⟩,⟨Z1070,Z5024,Z1070,Z1070⟩,⟨Z2159,(R Z5634 u112 112),Z2159,Z2159⟩,⟨(R u121 Z2958 121),Z6762,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,Z4320,(R Z7750 u28 28),Z519⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5155 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2316 u61 61),Z5828,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3321,Z6868,Z3321,Z3321⟩⟩,⟨⟨Z663,Z4464,Z663,Z663⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5287,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2560,(R Z6196 u28 28),Z2560,Z2560⟩,⟨Z3525,(R Z6997 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,Z7270,(R u65 Z64 65)⟩,⟨Z919,Z4928,Z919,Z919⟩,⟨Z1842,Z5542,Z1842,Z1842⟩,⟨(R Z2745 u61 61),Z6644,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4115,Z7580,(R u7 Z340 7)⟩,⟨Z1097,(R Z5059 u84 84),Z1097,Z1097⟩,⟨Z2196,(R (R Z5673 u100 100) u112 112),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6787,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z580 76),Z4362,Z7821,(R u76 Z580 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5208,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z5960,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z6891 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),(R Z4564 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5426,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,⟨Z3610,Z7036,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z7349,Z141⟩,⟨Z969,Z4962,Z969,Z969⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5570 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2838,Z6720,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),(R Z4159 u84 84),Z7616,(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),(R Z5096 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2235,(R Z5700 u100 100),Z2235,Z2235⟩,⟨(R (R Z3097 u28 28) u64 64),Z6812,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4399,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1391,Z5229,Z1391,Z1391⟩,⟨(R u63 Z2409 63),Z6029,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,(R Z6922 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R Z4623 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5448 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6348,Z2642,Z2642⟩,⟨Z3645,Z7106,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,Z7156,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z5484,Z1767,Z1767⟩,⟨Z2665,Z6448,Z2665,Z2665⟩⟩,⟨⟨Z261,Z3885,Z7437,Z261⟩,⟨Z1044,(R Z4993 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R Z5618 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6746,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4208 u100 100),Z7706,(R u76 Z481 76)⟩,⟨Z1194,(R (R Z5128 u84 84) u100 100),Z1194,Z1194⟩,⟨(R u76 Z2272 76),(R Z5798 u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3202 126),(R Z6845 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,Z4440,Z644,Z644⟩,⟨(R (R Z1495 u94 94) u95 95),Z5269,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u57 Z2518 57),Z6124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z6970,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z7220,Z35⟩,⟨Z877,(R (R Z4909 u84 84) u100 100),Z877,Z877⟩,⟨(R Z1817 u103 103),Z5515,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2703 120),Z6532,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4086,Z7497,(R u7 Z316 7)⟩,⟨Z1075,Z5031,Z1075,Z1075⟩,⟨Z2169,Z5641,Z2169,Z2169⟩,⟨(R u121 Z2962 121),Z6768,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4332,(R Z7757 u28 28),(R u76 Z526 76)⟩,⟨(R u121 Z1276 121),(R (R Z5165 u84 84) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z5845 u112 112),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨Z676,(R Z4482 u100 100),Z676,Z676⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5294 u112 112),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2582,Z6224,Z2582,Z2582⟩,⟨Z3533,Z7014,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,Z7292,(R u65 Z69 65)⟩,⟨Z928,Z4932,Z928,Z928⟩,⟨Z1885,Z5549,Z1885,Z1885⟩,⟨Z2764,Z6668,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R Z4132 u84 84),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨Z1102,(R Z5064 u84 84),Z1102,Z1102⟩,⟨Z2212,(R Z5678 u100 100),Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z6795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4372,Z7832,(R u76 Z584 76)⟩,⟨(R u31 Z1358 31),Z5213,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2364 62),Z5976,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R Z704 u94 94),Z4582,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨Z2622,Z6288,Z2622,Z2622⟩,⟨Z3615,Z7051,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3863,(R Z7360 u28 28),(R Z163 u12 12)⟩,⟨Z976,Z4969,Z976,Z976⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5588 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2848 u56 56),Z6725,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,(R Z4166 u84 84),Z7630,Z440⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5102 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2239,Z5759,Z2239,Z2239⟩,⟨Z3116,Z6817,Z3116,Z3116⟩⟩,⟨⟨Z602,Z4405,Z602,Z602⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5237,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2418 63),Z6044,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3441,Z6930,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z4630,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5464,Z1720,Z1720⟩,⟨Z2646,(R Z6364 u28 28),Z2646,Z2646⟩,⟨Z3656,(R Z7118 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7130 u28 28),(R u1 Z5 1)⟩,⟨Z774,Z4643,Z774,Z774⟩,⟨(R Z1735 u38 38),Z5469,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2652,Z6400,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3874,Z7398,Z194⟩,⟨Z986,Z4977,Z986,Z986⟩,⟨(R u7 Z1995 7),(R Z5593 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6731,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4176 u84 84),(R Z7651 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨(R u71 Z1158 71),(R Z5111 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,(R Z5769 u112 112),Z2244,Z2244⟩,⟨(R Z3121 u122 122),Z6826,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z620,Z4416,Z620,Z620⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5242,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6064 u28 28),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3451,Z6945,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,Z7172,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4695,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R Z5492 u112 112),Z1779,Z1779⟩,⟨Z2674,Z6468,Z2674,Z2674⟩⟩,⟨⟨(R u102 Z291 102),(R Z4050 u84 84),(R Z7450 u28 28),(R u102 Z291 102)⟩,⟨Z1053,(R Z5000 u100 100),Z1053,Z1053⟩,⟨(R u121 Z2126 121),(R Z5625 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z6752,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4227 u112 112),Z7728,(R u90 Z486 90)⟩,⟨(R u120 Z1212 120),(R (R Z5133 u84 84) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2297,Z5807,Z2297,Z2297⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6859,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z651,Z4450,Z651,Z651⟩,⟨(R u62 Z1509 62),Z5277,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2541 121),Z6168,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3510,Z6984,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨(R u90 Z907 90),(R Z4916 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1827,(R Z5523 u100 100),Z1827,Z1827⟩,⟨Z2731,Z6604,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z328 71),(R Z4096 u112 112),Z7520,(R u71 Z328 71)⟩,⟨Z1080,(R Z5038 u112 112),Z1080,Z1080⟩,⟨(R Z2183 u122 122),(R Z5664 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6779,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4342 u112 112),Z7797,(R u76 Z573 76)⟩,⟨(R u90 Z1317 90),(R (R Z5174 u84 84) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2339,Z5874,Z2339,Z2339⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4495 u100 100),Z682,Z682⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨Z2596,Z6244,Z2596,Z2596⟩,⟨Z3548,Z7021,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7320,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4954 u100 100),Z943,Z943⟩,⟨(R u102 Z1902 102),Z5560,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2771,Z6708,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z405 1),(R Z4139 u84 84),(R Z7595 u28 28),(R u1 Z405 1)⟩,⟨(R Z1123 u94 94),(R Z5071 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2222,(R (R Z5688 u100 100) u112 112),Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z6803,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4387,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1376,Z5218,Z1376,Z1376⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6000,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3413,Z6910,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),(R Z4596 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6308,Z2632,Z2632⟩,⟨Z3620,Z7080,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7146,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R Z4654 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1746,Z5475,Z1746,Z1746⟩,⟨Z2658,(R Z6412 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R Z7413 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z995 u28 28),Z4983,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u57 Z2086 57),Z5609,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6737,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u90 Z472 90),Z4196,(R Z7689 u28 28),(R u90 Z472 90)⟩,⟨(R u71 Z1171 71),(R Z5118 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6833,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z626,Z4431,Z626,Z626⟩,⟨Z1447,(R Z5249 u100 100),Z1447,Z1447⟩,⟨(R Z2477 u64 64),Z6096,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,Z6960,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7194,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5501,Z1790,Z1790⟩,⟨Z2681,Z6492,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z304 7),Z4064,Z7466,(R u7 Z304 7)⟩,⟨Z1060,Z5016,Z1060,Z1060⟩,⟨Z2147,Z5630,Z2147,Z2147⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4315,(R Z7746 u28 28),(R Z515 u12 12)⟩,⟨Z1235,(R (R Z5150 u84 84) u112 112),Z1235,Z1235⟩,⟨Z2308,Z5823,Z2308,Z2308⟩,⟨Z3317,Z6865,Z3317,Z3317⟩⟩,⟨⟨Z655,Z4456,Z655,Z655⟩,⟨(R u62 Z1520 62),Z5283,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z6990,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7265,(R u1 Z45 1)⟩,⟨(R Z913 u84 84),Z4924,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,(R Z5527 u100 100),Z1834,Z1834⟩,⟨(R Z2741 u61 61),Z6624,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4107,Z7571,(R u7 Z336 7)⟩,⟨Z1086,Z5047,Z1086,Z1086⟩,⟨(R Z2188 u122 122),(R Z5668 u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3021 57),(R Z6783 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4350,Z7813,(R u76 Z577 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5183 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2346,Z5942,Z2346,Z2346⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4508 u100 100),Z689,Z689⟩,⟨Z1649,Z5423,Z1649,Z1649⟩,⟨(R Z2610 u122 122),(R Z6256 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3596,Z7033,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R Z7333 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z4959 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u103 103),(R Z5566 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u84 84),Z7610,(R u65 Z422 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5092 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2230,(R Z5694 u100 100),Z2230,Z2230⟩,⟨(R Z3092 u64 64),(R Z6808 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4393 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1388 u95 95),Z5225,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨Z3420,Z6919,Z3420,Z3420⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4614,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1700 65),(R Z5445 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z6328,Z2637,Z2637⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z7152,(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R Z4666 u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1758,(R Z5481 u112 112),Z1758,Z1758⟩,⟨Z2662,Z6436,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7423,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4987,Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z5613,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2922 120),Z6742,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4203,(R Z7695 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1183,(R Z5122 u84 84),Z1183,Z1183⟩,⟨Z2259,Z5791,Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6841 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z635,Z4437,Z635,Z635⟩,⟨(R u31 Z1459 31),(R Z5253 u100 100),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2507,Z6112,Z2507,Z2507⟩,⟨Z3479,Z6965,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7208,(R u65 Z32 65)⟩,⟨Z859,(R Z4906 u84 84),Z859,Z859⟩,⟨(R (R Z1814 u100 100) u103 103),Z5512,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2693 120),Z6524,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4076 u100 100),Z7490,(R u7 Z310 7)⟩,⟨Z1072,Z5027,Z1072,Z1072⟩,⟨Z2161,(R Z5636 u112 112),Z2161,Z2161⟩,⟨(R u121 Z2959 121),Z6764,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4322 u100 100),(R Z7751 u28 28),(R u76 Z522 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5160 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u61 61),Z5830,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨Z664,(R Z4474 u100 100),Z664,Z664⟩,⟨(R u31 Z1558 31),Z5288,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2566,Z6204,Z2566,Z2566⟩,⟨Z3528,(R Z6999 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,Z7274,(R u65 Z65 65)⟩,⟨Z921,Z4929,Z921,Z921⟩,⟨(R Z1843 u40 40),(R Z5544 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z4116,Z7581,(R u7 Z342 7)⟩,⟨Z1098,(R Z5060 u84 84),Z1098,Z1098⟩,⟨Z2198,(R Z5674 u100 100),Z2198,Z2198⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6789,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4363,Z7827,(R u76 Z581 76)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u62 Z2354 62),Z5964,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u94 94),Z4567,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5427,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2617,Z6280,Z2617,Z2617⟩,⟨Z3611,(R Z7043 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z157,Z3860,(R Z7355 u28 28),Z157⟩,⟨Z971,Z4964,Z971,Z971⟩,⟨(R u102 Z1957 102),Z5573,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2839 63),(R Z6721 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4160 u84 84),Z7621,(R u65 Z430 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5097 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2236,(R Z5703 u100 100),Z2236,Z2236⟩,⟨Z3102,Z6814,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z597 76),Z4400,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1392 u95 95),Z5231,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 Z2411 63),Z6032,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,Z6925,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R Z4624 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R Z5449 u100 100),Z1706,Z1706⟩,⟨Z2643,Z6352,Z2643,Z2643⟩,⟨Z3647,Z7110,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7157,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4675,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z5486,Z1768,Z1768⟩,⟨Z2666,Z6452,Z2666,Z2666⟩⟩,⟨⟨Z268,Z3899,Z7442,Z268⟩,⟨Z1046,(R (R Z4995 u100 100) u112 112),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z5619,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6747,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4215,Z7708,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1203,(R (R Z5129 u84 84) u100 100),Z1203,Z1203⟩,⟨(R u76 Z2278 76),(R Z5800 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z6846 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨Z646,(R Z4442 u112 112),Z646,Z646⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5270 u112 112),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u57 Z2521 57),Z6128,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,Z7225,(R u1 Z36 1)⟩,⟨(R Z885 u26 26),(R Z4911 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6548 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z317 7),Z4090,Z7499,(R u7 Z317 7)⟩,⟨Z1076,Z5032,Z1076,Z1076⟩,⟨Z2171,Z5643,Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4334,(R Z7763 u28 28),(R u76 Z529 76)⟩,⟨(R u121 Z1277 121),(R Z5167 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2325,(R Z5848 u112 112),Z2325,Z2325⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨Z677,(R Z4484 u100 100),Z677,Z677⟩,⟨(R u31 Z1564 31),(R Z5296 u112 112),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2584,Z6228,Z2584,Z2584⟩,⟨Z3534,Z7016,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7297 u28 28),(R u65 Z70 65)⟩,⟨Z938,Z4933,Z938,Z938⟩,⟨Z1888,Z5551,Z1888,Z1888⟩,⟨(R Z2766 u118 118),Z6672,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4134 u84 84),(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨Z1103,(R Z5065 u84 84),Z1103,Z1103⟩,⟨Z2213,(R (R Z5680 u100 100) u112 112),Z2213,Z2213⟩,⟨(R u121 Z3046 121),(R Z6796 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4374 u100 100),Z7837,(R u76 Z585 76)⟩,⟨(R Z1365 u28 28),Z5214,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),Z5980,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5434,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6292,Z2623,Z2623⟩,⟨Z3616,(R Z7058 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3864,Z7379,Z164⟩,⟨Z977,Z4971,Z977,Z977⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5589 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u120 Z2852 120),Z6727,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z447,(R Z4167 u84 84),Z7639,Z447⟩,⟨(R u7 Z1145 7),(R (R Z5103 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,(R Z5761 u112 112),Z2240,Z2240⟩,⟨Z3117,Z6818,Z3117,Z3117⟩⟩,⟨⟨Z605,Z4406,Z605,Z605⟩,⟨(R u90 Z1424 90),Z5238,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2423,Z6048,Z2423,Z2423⟩,⟨Z3443,Z6931,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4631,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z5465,Z1726,Z1726⟩,⟨Z2647,Z6376,Z2647,Z2647⟩,⟨Z3658,Z7120,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7133 u28 28),(R u1 Z6 1)⟩,⟨Z778,Z4644,Z778,Z778⟩,⟨(R Z1737 u38 38),Z5471,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2655,Z6404,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,Z7400,(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,(R Z4979 u100 100),Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z5594 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2909 120),Z6732,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4182 u84 84),Z7672,(R u76 Z467 76)⟩,⟨(R u71 Z1161 71),(R Z5113 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R Z5770 u112 112),Z2245,Z2245⟩,⟨(R Z3123 u122 122),(R Z6829 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z621,(R Z4422 u100 100),Z621,Z621⟩,⟨(R u90 Z1433 90),Z5243,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6076,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3452,Z6948,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,Z7180,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4696,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5495,Z1787,Z1787⟩,⟨Z2675,Z6472,Z2675,Z2675⟩⟩,⟨⟨(R u102 Z292 102),(R Z4052 u84 84),(R Z7451 u28 28),(R u102 Z292 102)⟩,⟨Z1054,Z5013,Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z5626,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R Z6754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4235,(R Z7741 u28 28),Z493⟩,⟨(R u120 Z1217 120),(R (R Z5134 u84 84) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2299,(R Z5818 u112 112),Z2299,Z2299⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6860,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z652,Z4451,Z652,Z652⟩,⟨(R u62 Z1510 62),(R Z5278 u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z6985,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R Z7253 u28 28),(R u1 Z41 1)⟩,⟨(R u90 Z908 90),(R Z4919 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1828,(R Z5524 u100 100),Z1828,Z1828⟩,⟨Z2735,Z6608,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R Z7529 u28 28),(R u71 Z330 71)⟩,⟨Z1082,(R Z5040 u112 112),Z1082,Z1082⟩,⟨(R Z2185 u122 122),(R (R Z5665 u100 100) u112 112),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z574 76),(R Z4343 u112 112),Z7799,(R u76 Z574 76)⟩,⟨(R u90 Z1322 90),(R (R Z5176 u84 84) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2342,Z5894,Z2342,Z2342⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4496 u100 100),Z683,Z683⟩,⟨(R u31 Z1608 31),(R Z5419 u100 100),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2602,Z6248,Z2602,Z2602⟩,⟨Z3550,Z7023,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z4956,Z956,Z956⟩,⟨(R u102 Z1903 102),Z5561,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 Z2777 62),Z6712,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4140 u84 84),(R Z7596 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5088 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2223,(R (R Z5689 u100 100) u112 112),Z2223,Z2223⟩,⟨(R u121 Z3060 121),Z6804,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4388,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1377,Z5220,Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z6915,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4599,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5439,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,(R Z6312 u28 28),Z2633,Z2633⟩,⟨Z3632,Z7095,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,Z7148,(R u1 Z13 1)⟩,⟨(R u76 Z785 76),(R Z4655 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1755 102),Z5476,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2659,Z6420,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7415,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z996 u28 28),(R Z4984 u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2089 57),(R Z5610 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2913 120),(R Z6738 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z473,Z4197,(R Z7690 u28 28),Z473⟩,⟨(R u71 Z1174 71),(R Z5119 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨(R u62 Z3191 62),Z6835,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z628,Z4432,Z628,Z628⟩,⟨(R u31 Z1449 31),(R Z5250 u100 100),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6100,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7195,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4714,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5504,Z1791,Z1791⟩,⟨Z2682,Z6508,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z305 7),Z4067,Z7470,(R u7 Z305 7)⟩,⟨Z1064,Z5017,Z1064,Z1064⟩,⟨Z2151,(R Z5632 u112 112),Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z6760,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4316,(R Z7747 u28 28),(R Z517 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z5824,Z2310,Z2310⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩,⟨⟨Z657,Z4462,Z657,Z657⟩,⟨(R u31 Z1554 31),(R Z5285 u112 112),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2550 121),Z6188,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,(R Z6994 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,Z7266,(R u65 Z62 65)⟩,⟨Z917,(R Z4925 u100 100),Z917,Z917⟩,⟨Z1838,(R Z5528 u100 100),Z1838,Z1838⟩,⟨(R Z2743 u61 61),Z6628,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4108,Z7577,(R u7 Z337 7)⟩,⟨Z1088,Z5049,Z1088,Z1088⟩,⟨Z2189,(R Z5670 u100 100),Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z6785,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4352,Z7817,(R u76 Z578 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5185 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2347,Z5950,Z2347,Z2347⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4554,Z693,Z693⟩,⟨Z1651,(R Z5424 u112 112),Z1651,Z1651⟩,⟨(R (R Z2611 u118 118) u122 122),Z6264,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3606,Z7034,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z7339,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z4960,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5567 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2836 63),Z6716,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4151 u84 84),Z7611,(R u65 Z424 65)⟩,⟨Z1129,(R Z5094 u84 84),Z1129,Z1129⟩,⟨Z2232,(R Z5696 u100 100),Z2232,Z2232⟩,⟨(R (R Z3093 u28 28) u64 64),Z6810,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4395 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1389 u95 95),Z5227,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 Z2404 63),Z6024,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4616,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5446 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2638,Z6340,Z2638,Z2638⟩,⟨Z3642,Z7100,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,Z7154,(R u1 Z17 1)⟩,⟨(R (R Z808 u72 72) u112 112),(R Z4667 u112 112),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R Z1762 u100 100),Z5482,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2663,Z6440,Z2663,Z2663⟩⟩,⟨⟨Z247,Z3883,Z7427,Z247⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R u121 Z2112 121),Z5615,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6744,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R u76 Z479 76),Z4204,(R Z7696 u28 28),(R u76 Z479 76)⟩,⟨Z1187,(R Z5123 u84 84),Z1187,Z1187⟩,⟨(R Z2267 u12 12),Z5792,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3195 126),(R Z6842 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z638,Z4438,Z638,Z638⟩,⟨(R u31 Z1461 31),(R Z5254 u100 100),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u57 Z2509 57),Z6116,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z6968,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,(R Z7217 u28 28),(R u65 Z33 65)⟩,⟨Z864,(R Z4907 u84 84),Z864,Z864⟩,⟨(R Z1815 u100 100),Z5513,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2694,Z6528,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z314 7),Z4082,(R Z7491 u28 28),(R u7 Z314 7)⟩,⟨Z1073,(R Z5029 u112 112),Z1073,Z1073⟩,⟨Z2162,Z5638,Z2162,Z2162⟩,⟨(R u121 Z2960 121),Z6766,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4324 u100 100),(R Z7752 u28 28),(R u76 Z523 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5161 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u61 61),Z5833,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨Z667,(R Z4478 u100 100),Z667,Z667⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5290,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2576,Z6208,Z2576,Z2576⟩,⟨Z3530,(R Z7000 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,Z7276,(R u65 Z66 65)⟩,⟨Z922,(R Z4930 u112 112),Z922,Z922⟩,⟨(R Z1844 u40 40),Z5545,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2758,Z6652,Z2758,Z2758⟩⟩,⟨⟨Z387,(R Z4124 u84 84),Z7584,Z387⟩,⟨Z1100,(R (R Z5061 u84 84) u100 100),Z1100,Z1100⟩,⟨Z2207,(R Z5675 u100 100),Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z6791,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4364,Z7828,(R u76 Z582 76)⟩,⟨(R u31 Z1352 31),(R Z5210 u100 100),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u62 Z2358 62),Z5968,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u94 94),Z4570,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5429,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2619,Z6281,Z2619,Z2619⟩,⟨Z3613,Z7045,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z7356 u28 28),Z160⟩,⟨Z973,Z4966,Z973,Z973⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5577,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2842 63),Z6723,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4162 u84 84) u112 112),Z7627,(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),(R Z5098 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z5753,Z2237,Z2237⟩,⟨Z3105,Z6815,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z598 76),Z4403,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1393 u95 95),Z5233,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 Z2413 63),Z6036,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,Z6928,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z4626,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z5450 u100 100),Z1712,Z1712⟩,⟨Z2644,Z6356,Z2644,Z2644⟩,⟨Z3649,Z7114,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7161,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4676,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R Z5488 u112 112),Z1770,Z1770⟩,⟨Z2668,(R Z6453 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z269 u38 38),(R Z3903 u84 84),(R Z7445 u28 28),(R Z269 u38 38)⟩,⟨Z1047,(R Z4996 u100 100),Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z5620,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z6748,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4222,Z7710,(R u90 Z483 90)⟩,⟨(R Z1205 u56 56),(R (R Z5130 u84 84) u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2284 76),Z5802,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6847 u28 28),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z647,(R Z4443 u112 112),Z647,Z647⟩,⟨(R (R Z1497 u94 94) u95 95),Z5272,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u57 Z2522 57),Z6144,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,Z6975,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7240,(R u1 Z37 1)⟩,⟨(R u90 Z895 90),(R Z4912 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1821,Z5517,Z1821,Z1821⟩,⟨Z2719,(R Z6560 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),Z4091,Z7508,(R u71 Z324 71)⟩,⟨Z1077,Z5034,Z1077,Z1077⟩,⟨Z2175,Z5645,Z2175,Z2175⟩,⟨(R (R u121 Z2964 121) u122 122),Z6772,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z535,Z4336,(R Z7764 u28 28),Z535⟩,⟨(R u121 Z1279 121),(R Z5170 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z5855,Z2332,Z2332⟩,⟨Z3337,Z6879,Z3337,Z3337⟩⟩,⟨⟨Z678,(R (R Z4486 u100 100) u112 112),Z678,Z678⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5301,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2585,Z6232,Z2585,Z2585⟩,⟨Z3545,Z7018,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,Z7300,(R u65 Z71 65)⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨(R Z1893 u38 38),(R Z5552 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2767 u118 118),Z6692,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4135 u84 84),(R Z7591 u28 28),(R u1 Z401 1)⟩,⟨Z1105,(R Z5067 u84 84),Z1105,Z1105⟩,⟨Z2217,(R Z5681 u100 100),Z2217,Z2217⟩,⟨(R u121 Z3047 121),Z6799,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4376 u100 100),Z7838,(R u76 Z586 76)⟩,⟨Z1369,(R Z5215 u112 112),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z5984,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4590,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6296,Z2626,Z2626⟩,⟨Z3617,Z7060,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3866,Z7380,(R Z165 u12 12)⟩,⟨Z980,(R Z4972 u112 112),Z980,Z980⟩,⟨(R u7 Z1990 7),(R Z5590 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2855 120),Z6728,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4168 u84 84),(R Z7644 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5107 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2241,Z5763,Z2241,Z2241⟩,⟨(R Z3118 u122 122),(R Z6819 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z606,Z4407,Z606,Z606⟩,⟨(R u76 Z1426 76),Z5239,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6052,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3445,Z6933,Z3445,Z3445⟩⟩,⟨⟨(R Z754 u95 95),Z4635,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1727,(R Z5466 u112 112),Z1727,Z1727⟩,⟨Z2648,Z6380,Z2648,Z2648⟩,⟨Z3661,Z7121,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7135 u28 28),(R u1 Z7 1)⟩,⟨(R Z779 u12 12),(R Z4650 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1743 102),Z5473,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2656,Z6408,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,Z7404,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),Z4981,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),(R Z5596 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6733,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4184 u84 84),Z7682,(R u90 (R u76 Z469 76) 90)⟩,⟨(R u71 Z1165 71),(R (R Z5115 u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2247,(R Z5772 u112 112),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6831,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z623,(R Z4423 u100 100),Z623,Z623⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5245,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2461,Z6080,Z2461,Z2461⟩,⟨Z3456,Z6955,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,Z7181,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨Z2676,Z6484,Z2676,Z2676⟩⟩,⟨⟨(R u102 Z293 102),Z4055,(R Z7452 u28 28),(R u102 Z293 102)⟩,⟨Z1056,(R Z5014 u112 112),Z1056,Z1056⟩,⟨Z2136,Z5627,Z2136,Z2136⟩,⟨(R (R u57 Z2948 57) u61 61),Z6756,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z509,Z4248,(R Z7744 u28 28),Z509⟩,⟨(R u120 Z1223 120),(R (R Z5136 u84 84) u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,(R Z5819 u112 112),Z2304,Z2304⟩,⟨(R u126 Z3303 126),Z6862,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z653,Z4452,Z653,Z653⟩,⟨(R u62 Z1515 62),Z5279,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2544 121),Z6176,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z6988,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨Z909,Z4922,Z909,Z909⟩,⟨Z1832,(R (R Z5525 u100 100) u112 112),Z1832,Z1832⟩,⟨Z2738,Z6616,Z2738,Z2738⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4102,Z7548,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1083,Z5042,Z1083,Z1083⟩,⟨(R Z2186 u122 122),(R Z5666 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6781,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4344 u112 112),Z7801,(R u76 Z575 76)⟩,⟨(R u90 Z1328 90),(R Z5178 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2344,Z5906,Z2344,Z2344⟩,⟨Z3357,Z6886,Z3357,Z3357⟩⟩,⟨⟨Z685,(R Z4500 u100 100),Z685,Z685⟩,⟨(R u31 Z1614 31),Z5421,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6252,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3572,Z7031,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,Z7325,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4957,Z958,Z958⟩,⟨(R u102 Z1905 102),Z5562,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 Z2781 62),Z6713,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4142 u84 84) u100 100),Z7605,(R u65 Z418 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5089 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2224,(R (R Z5691 u100 100) u112 112),Z2224,Z2224⟩,⟨(R Z3069 u127 127),Z6806,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z591 76),Z4391,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1381,Z5222,Z1381,Z1381⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6008,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3417,Z6916,Z3417,Z3417⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4602,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u65 Z1695 65),Z5441,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6320,Z2634,Z2634⟩,⟨Z3633,Z7096,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,Z7150,(R u1 Z14 1)⟩,⟨Z787,(R Z4658 u112 112),Z787,Z787⟩,⟨(R u102 Z1756 102),Z5477,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2660,Z6424,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,Z7416,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z5611,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6740,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u90 Z476 90),Z4199,(R Z7693 u28 28),(R u90 Z476 90)⟩,⟨(R Z1177 u95 95),(R (R Z5120 u84 84) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2254,Z5784,Z2254,Z2254⟩,⟨(R u62 Z3192 62),Z6837,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z631,Z4434,Z631,Z631⟩,⟨(R u31 Z1450 31),(R (R Z5251 u100 100) u112 112),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6104,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3471,Z6963,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7200,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5509 u100 100),Z1805,Z1805⟩,⟨Z2686,Z6512,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),Z4068,Z7472,(R u7 Z306 7)⟩,⟨Z1067,Z5019,Z1067,Z1067⟩,⟨Z2157,(R Z5633 u112 112),Z2157,Z2157⟩,⟨(R u121 Z2957 121),Z6761,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4319,(R Z7748 u28 28),(R Z518 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5152 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2313,Z5826,Z2313,Z2313⟩,⟨Z3319,Z6867,Z3319,Z3319⟩⟩,⟨⟨Z661,Z4463,Z661,Z661⟩,⟨(R u31 Z1555 31),Z5286,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u121 Z2551 121),Z6192,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,(R Z6995 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,Z7268,(R u65 Z63 65)⟩,⟨Z918,Z4927,Z918,Z918⟩,⟨(R Z1839 u40 40),(R Z5530 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2744 u61 61),Z6632,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4114,(R Z7578 u28 28),(R u7 Z339 7)⟩,⟨Z1089,Z5052,Z1089,Z1089⟩,⟨Z2194,(R Z5672 u100 100),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6786,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z579 76),Z4356,Z7819,(R u76 Z579 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5188 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2348,Z5956,Z2348,Z2348⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z4562 u112 112),Z696,Z696⟩,⟨Z1652,Z5425,Z1652,Z1652⟩,⟨(R (R Z2612 u118 118) u122 122),Z6268,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3609,Z7035,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,Z7340,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),Z4961,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5568 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2837,Z6718,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z427 65),(R Z4154 u84 84),Z7614,(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),(R (R Z5095 u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,(R Z5698 u100 100),Z2233,Z2233⟩,⟨(R (R Z3094 u28 28) u64 64),Z6811,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4396 u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1390 u95 95),(R Z5228 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 Z2407 63),Z6028,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3424,Z6921,Z3424,Z3424⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4622 u112 112),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1703 65),(R (R Z5447 u100 100) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,Z6344,Z2640,Z2640⟩,⟨Z3644,Z7105,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7155,(R u1 Z18 1)⟩,⟨Z811,(R Z4668 u112 112),Z811,Z811⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨Z2664,Z6444,Z2664,Z2664⟩⟩,⟨⟨Z259,Z3884,Z7436,Z259⟩,⟨Z1041,(R Z4992 u100 100),Z1041,Z1041⟩,⟨(R u121 Z2115 121),Z5617,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6745,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4206 u100 100),Z7705,(R u90 (R u76 Z480 76) 90)⟩,⟨Z1193,(R Z5125 u84 84),Z1193,Z1193⟩,⟨Z2271,(R Z5797 u112 112),Z2271,Z2271⟩,⟨(R u126 Z3198 126),(R Z6844 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z641,Z4439,Z641,Z641⟩,⟨(R Z1472 u61 61),(R Z5256 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2512 57),Z6120,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z6969,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7219,(R u65 Z34 65)⟩,⟨Z868,(R Z4908 u84 84),Z868,Z868⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5514 u112 112),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 Z2697 120),Z6529,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4084,Z7494,(R u7 Z315 7)⟩,⟨Z1074,Z5030,Z1074,Z1074⟩,⟨Z2164,Z5639,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z6767,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4330,(R Z7753 u28 28),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),(R Z5163 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2320 u61 61),(R Z5841 u112 112),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3324,Z6872,Z3324,Z3324⟩⟩,⟨⟨Z675,(R Z4480 u100 100),Z675,Z675⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5293 u112 112),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2581,Z6212,Z2581,Z2581⟩,⟨Z3531,Z7009,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7288,(R u65 Z67 65)⟩,⟨Z926,Z4931,Z926,Z926⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨Z2761,Z6664,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R Z4131 u84 84),Z7586,(R u1 Z389 1)⟩,⟨Z1101,(R Z5063 u84 84),Z1101,Z1101⟩,⟨Z2210,(R Z5676 u100 100),Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z6793,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4371,Z7830,(R u76 Z583 76)⟩,⟨Z1355,Z5212,Z1355,Z1355⟩,⟨(R u62 Z2360 62),Z5972,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),Z4571,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5431 u100 100),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2620,Z6284,Z2620,Z2620⟩,⟨Z3614,Z7046,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,(R Z7358 u28 28),(R Z162 u12 12)⟩,⟨Z974,(R Z4967 u100 100),Z974,Z974⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5579,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2843 63),Z6724,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z436,(R (R Z4163 u84 84) u112 112),Z7628,Z436⟩,⟨(R u7 Z1141 7),(R Z5100 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R Z5754 u112 112),Z2238,Z2238⟩,⟨Z3114,Z6816,Z3114,Z3114⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨(R u90 Z1421 90),(R Z5235 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2415 63),Z6040,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,Z6929,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R Z5452 u100 100),Z1714,Z1714⟩,⟨Z2645,Z6360,Z2645,Z2645⟩,⟨Z3651,Z7116,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7168,(R u65 Z22 65)⟩,⟨Z833,Z4686,Z833,Z833⟩,⟨Z1771,(R Z5489 u112 112),Z1771,Z1771⟩,⟨Z2669,(R Z6456 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R Z270 u38 38),(R Z3947 u112 112),(R Z7446 u28 28),(R Z270 u38 38)⟩,⟨Z1049,(R Z4997 u100 100),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z5621,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z6749,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,Z4223,Z7714,Z484⟩,⟨(R Z1206 u56 56),(R (R (R Z5131 u84 84) u100 100) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2289 u100 100) u112 112),Z5803,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6856,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z649,Z4447,Z649,Z649⟩,⟨(R Z1498 u94 94),Z5273,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2535 121),Z6148,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6978,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,Z7241,(R u1 Z38 1)⟩,⟨Z897,(R Z4913 u84 84),Z897,Z897⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨Z2722,(R Z6564 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z325 71),(R Z4094 u112 112),(R Z7512 u28 28),(R u71 Z325 71)⟩,⟨Z1078,(R Z5036 u112 112),Z1078,Z1078⟩,⟨Z2177,Z5648,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6773,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z538,Z4339,(R Z7767 u28 28),Z538⟩,⟨(R u121 Z1280 121),(R (R Z5172 u84 84) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z5858,Z2334,Z2334⟩,⟨Z3351,Z6880,Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4492 u100 100),Z679,Z679⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5305,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2586,Z6236,Z2586,Z2586⟩,⟨Z3546,Z7019,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z7303,Z88⟩,⟨Z941,Z4952,Z941,Z941⟩,⟨(R Z1894 u38 38),Z5554,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2769 u118 118),Z6700,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4136 u84 84),(R Z7593 u28 28),(R u1 Z402 1)⟩,⟨Z1108,(R Z5068 u84 84),Z1108,Z1108⟩,⟨Z2220,(R Z5685 u100 100),Z2220,Z2220⟩,⟨(R u121 Z3048 121),Z6800,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4383,Z7849,(R u76 Z587 76)⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5988,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4592,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5436 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z6300,Z2629,Z2629⟩,⟨Z3618,Z7064,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3868,Z7385,(R Z166 u12 12)⟩,⟨Z982,Z4973,Z982,Z982⟩,⟨(R u7 Z1992 7),(R (R Z5591 u100 100) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2858 120),Z6729,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4170 u84 84),(R Z7648 u28 28),(R Z462 u12 12)⟩,⟨(R u7 Z1148 7),(R (R Z5108 u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z5766,Z2242,Z2242⟩,⟨(R Z3119 u122 122),Z6822,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z609,Z4408,Z609,Z609⟩,⟨Z1427,(R Z5240 u112 112),Z1427,Z1427⟩,⟨(R (R Z2449 u103 103) u112 112),Z6056,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3446,Z6935,Z3446,Z3446⟩⟩,⟨⟨Z758,Z4636,Z758,Z758⟩,⟨Z1732,Z5467,Z1732,Z1732⟩,⟨Z2649,Z6392,Z2649,Z2649⟩,⟨Z3663,Z7126,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43362 ok43362)
