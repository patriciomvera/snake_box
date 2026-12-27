import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s27402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154631229484) (lf 7453277332776530870314) (lf 90117)) (node (lf 125355399856260) (lf 963862685005971496) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 1117018059967332410) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 8781559980984648679432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 92368641532038) (lf 1008918476045942860) (lf 92368641532038) (lf 92368641532038)) (node (lf 3154468903) (lf 981902372551442476) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 8855401037858544992332) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243271870) (lf 5682272796012252938260) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812127763) (lf 112155286732828) (lf 1812127763) (lf 1812127763)) (node (lf 991287) (lf 981901273039798324) (lf 991287) (lf 991287)) (node (lf 794653) (lf 9150621006130030886998) (lf 794653) (lf 794653)) (node (lf 3244351) (lf 6051225692985136201750) (lf 3244351) (lf 3244351))) (node (node (lf 981871590588432522) (lf 1026940568519524380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 882790195668746266) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 128649974415367) (lf 909823888060923952) (lf 1335431)) (node (lf 8486322021408760414342) (lf 9371900844932887904296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 1008922871206674504) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194289) (lf 666609716973174796) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017446539126980612) (lf 1026938372113596502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1117024657037197356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068054) (lf 9150611993433217990732) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195149) (lf 7231817312605183361044) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 1008906378532012060) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251522628260181950494) (lf 1008926169741606964) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658223678075989245982) (lf 9371972930014716657754) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162443) (lf 8781370837496880168982) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 1053968763756265500) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 8412679167994082541622) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 675614717204676616) (lf 16712081637) (lf 16712081637)) (node (lf 119856096296967) (lf 7453277327278972731424) (lf 119856096296967) (lf 119856096296967)))) (node (node (node (lf 4630618117) (lf 1053942377691824182) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 117653515960364) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353681) (lf 1035947767908483144) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 7010456379322219577356) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 112155286782004) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 8855419056655101018196) (lf 6510288981) (lf 6510288981)) (node (lf 3211553) (lf 720657310548230164) (lf 3211553) (lf 3211553))) (node (node (lf 963870385950048390) (lf 125351037042716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8855473108646722584676) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 855766398881218582) (lf 3408225) (lf 3408225))) (node (node (lf 15100813457) (lf 1116985074618040360) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918090) (lf 9150611981338590085174) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164155175485482) (lf 6493992579054663139336) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 126450682527755) (lf 7453232293481722200100) (lf 126450682527755) (lf 126450682527755)))) (node (node (node (lf 581639) (lf 131950724382778) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 1080963973643681836) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 1080992560946430024) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 7231871351402665394188) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 1035920280117379100) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 126450682888244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9150639019429028773972) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 7305703368091958116372) (lf 3522861) (lf 3522861))) (node (node (lf 270345) (lf 981901273039798300) (lf 270345) (lf 270345)) (node (lf 55531042086981) (lf 1053942375476838454) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848296484) (lf 5682227753418909384712) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457387) (lf 7010483408616565243930) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 819747495050919976) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 136347495497786) (lf 5436448843) (lf 5436448843)) (node (lf 69826438324303) (lf 765686709752250376) (lf 69826438324303) (lf 69826438324303)) (node (lf 1008898684836642856) (lf 6494019617145101828134) (lf 1008898684836642856) (lf 1008898684836642856))))) (node (node (node (node (lf 155659) (lf 128652189450284) (lf 8781532978078582079530) (lf 155659)) (node (lf 88858040197222780681601030) (lf 8043699242826365239336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 1144050653250650170) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017710) (lf 5682263784414951669772) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 352267) (lf 963886877818667092) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1035947767908483116) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 8486484170782192386124) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 6493929535256949604372) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 123151745187868) (lf 14161191059) (lf 14161191059)) (node (lf 991273) (lf 1053958868151468084) (lf 991273) (lf 991273)) (node (lf 53332690034775) (lf 9150666042126304673878) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1117012562409111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 7969660047360073564168) (lf 131407143526567) (lf 131407143526567)) (node (lf 3449251) (lf 972862188216320026) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 136348502523956) (lf 7969930297422576746566) (lf 1597579)) (node (lf 26940786663461) (lf 8486511172588747358248) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192777) (lf 1080980466318344264) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 6051207673089068548108) (lf 974947) (lf 974947))) (node (node (lf 112159850864778) (lf 1035947767908483083) (lf 112159850864778) (lf 112159850864778)) (node (lf 11215841098488869093392) (lf 918834384642424884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 9150639015030982262860) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 693635712783958036) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 1080963973643681820) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325167) (lf 1080983764853276724) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 9150639022727563657306) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342667) (lf 738672808569372694) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 1117024657037197340) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 9371909859828724056118) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549855972) (lf 6051252706886319079432) (lf 136355549855972) (lf 136355549855972)) (node (lf 9328558108) (lf 7674728328156437577760) (lf 9328558108) (lf 9328558108)))) (node (node (node (lf 11074084997) (lf 1116992772475125814) (lf 11074084997) (lf 11074084997)) (node (lf 11879653541) (lf 128649974415404) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898670224) (lf 1035951066443415624) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147447) (lf 7969687071156861091852) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 1144040757645852683) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 125351036928052) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 8486511196778003169364) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 6493992585651732906004) (lf 3211559) (lf 3211559))) (node (node (lf 1543675913) (lf 139646433034268) (lf 1543675913) (lf 1543675913)) (node (lf 13624713411) (lf 1117019159478976564) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 9150639028225121796196) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 7674728322658879438870) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 92363808997416) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 9150620988537844842550) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139978) (lf 7674584199774221926408) (lf 130857656139978) (lf 130857656139978)) (node (lf 136348770959388) (lf 7453250307880231714852) (lf 136348770959388) (lf 136348770959388)))) (node (node (node (lf 1630343) (lf 116557292929096) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 116553870278700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1144046255204073544) (lf 1744981) (lf 1744981)) (node (lf 9372063017957162926262) (lf 7674611223571009454092) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10805715085) (lf 100059182366748) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 139646433034292) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 8486484176279750525014) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 1053958868151468060) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 918834384642572342) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 6493884492663606050824) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309935) (lf 7969714100451206758426) (lf 3309935) (lf 3309935))) (node (node (lf 55528357437477) (lf 7896026211044618059816) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 1080976068271767610) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361574202983892762670) (lf 7453340364479616499720) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1080956278874701864) (lf 7453277330577507614758) (lf 1080956278874701864) (lf 1080956278874701864))))) (node (node (node (node (lf 548899) (lf 100064886702132) (lf 7969903260431649685546) (lf 548899)) (node (lf 100616656707747) (lf 7896161319033439420456) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027448523) (lf 1008918473160097864) (lf 14027448523) (lf 14027448523)) (node (lf 9372022478413690945710) (lf 6272559594774731063308) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1400971) (lf 1008922874092453972) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1117015860944044076) (lf 12819243183) (lf 12819243183)) (node (lf 119311441748167) (lf 8412724216084984234060) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 7674521155976508391444) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 131948911951900) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 981902372551442484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 8486511200076538052698) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 8781343815899115896854) (lf 3211591) (lf 3211591))) (node (node (lf 10477894764999764770828) (lf 1053965465221333020) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023044291) (lf 8412670160794827784246) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 5903633718300100444168) (lf 135805189808295) (lf 135805189808295)) (node (lf 3416479) (lf 7453223284083444187168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 100060390408203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 8855464068462118993960) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298487312) (lf 1026938369496236104) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1666396739890462770) (lf 7305586270103599759372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385035) (lf 1144034160575987719) (lf 385035) (lf 385035)) (node (lf 11879702697) (lf 1008906378532012084) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348809) (lf 8412679184486756958292) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 6272613642368306118676) (lf 3227927) (lf 3227927))) (node (node (lf 3691241495) (lf 119852807700508) (lf 3691241495) (lf 3691241495)) (node (lf 1144019320927797406) (lf 1035951066443415604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101264032) (lf 8855464099248444571744) (lf 15101264032) (lf 15101264032)) (node (lf 3244369) (lf 6494019608349008805910) (lf 3244369) (lf 3244369))) (node (node (lf 12819095707) (lf 819747494782402600) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 9150566945342316298294) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549839528) (lf 7231844327605877866504) (lf 136355549839528) (lf 136355549839528)) (node (lf 9328721948) (lf 8781541979780278698016) (lf 9328721948) (lf 9328721948)))) (node (node (node (lf 13221601413) (lf 116557561364538) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 100060390408236) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1035953265466703944) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7010483400919983849484) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 819747494782369820) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 136347495383092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 9371954912317672259668) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326247) (lf 7453223277486374420500) (lf 3326247) (lf 3326247))) (node (node (lf 188425) (lf 1008918473160097820) (lf 188425) (lf 188425)) (node (lf 14161600707) (lf 1144042956669141044) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 9150639029324633423974) (lf 15772442819) (lf 15772442819)) (node (lf 3539301) (lf 7969885235038023893014) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 981877083783725096) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 9371999931821271629878) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 7231871349203642138632) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 92368305291304) (lf 7674638258362913259556) (lf 92368305291304) (lf 92368305291304)))) (node (node (node (lf 4899086345) (lf 123151745351691) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458404) (lf 954875276826345516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712122584) (lf 7453340366678639755276) (lf 16712122584) (lf 16712122584))) (node (node (lf 11879456905) (lf 119852807585820) (lf 11879456905) (lf 11879456905)) (node (lf 1107986125593821334) (lf 1008918473160097844) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410617757850) (lf 8412724221582542372950) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 882786897133862932) (lf 3473717) (lf 3473717))) (node (node (lf 50031738740763) (lf 1008923970718318620) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 1008906378532159542) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 630578720930889736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441009) (lf 6272640667264605274138) (lf 3441009) (lf 3441009))) (node (node (lf 88253503491431971867082756) (lf 8855256902879259574312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362968260804) (lf 1008922871206674490) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090799) (lf 7674728314962298044424) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490021383) (lf 7305766428382346068006) (lf 3490021383) (lf 3490021383))))) (node (node (node (node (lf 1204357) (lf 116557561364532) (lf 7453367408067613327408) (lf 1204357)) (node (lf 127005338427555) (lf 8486457129393218813992) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714443) (lf 1080976068271767624) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713584) (lf 7305577262904345001996) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 24740957888517) (lf 1117009264881107028) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040452267) (lf 1080990361923141676) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 9150593979034708475980) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 6051225691885624573972) (lf 3227913) (lf 3227913))) (node (node (lf 1946329093) (lf 918834384642424860) (lf 1946329093) (lf 1946329093)) (node (lf 69823216705591) (lf 1053959967663112244) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 9371954915616207143002) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408201) (lf 7305631311597431685142) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 1035953265466703900) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 9150539923744552026166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504023721) (lf 7305586267904576503816) (lf 15504023721) (lf 15504023721)) (node (lf 3441023) (lf 747685505382268960) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483101701) (lf 1008906381418037302) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 100059182432300) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 1117010363385823304) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 8781325796003048243212) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1035953265466703883) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 1080963973643681844) (lf 16174686377) (lf 16174686377)) (node (lf 5973401673) (lf 9371909876321398472788) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 7305631310497920057364) (lf 3277083) (lf 3277083))) (node (node (lf 118209782145171) (lf 116553870278684) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450145) (lf 1144037459110920244) (lf 1450145) (lf 1450145)) (node (lf 6913040483) (lf 9150639026026098540640) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 7453277321781414592534) (lf 3408215) (lf 3408215))) (node (node (lf 53328528777233) (lf 1008898681950535720) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 7969714090555602108424) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 117657073008668) (lf 8781559994178788212768) (lf 117657073008668) (lf 117657073008668)))) (node (node (node (lf 7231862348606289805445) (lf 125353654517818) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 1008906378532012076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 1053968763756265544) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 7969714092754625363980) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 963862685005709340) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 117653516124212) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687700) (lf 8634112170965712289876) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260715) (lf 8781388850795878055956) (lf 3260715) (lf 3260715))) (node (node (lf 270357) (lf 1080976068271767580) (lf 270357) (lf 270357)) (node (lf 1613893) (lf 100060390441014) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 9150666053121420951658) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457383) (lf 1071939182069006358) (lf 3457383) (lf 3457383))) (node (node (lf 15235080355) (lf 1053934678895394856) (lf 15235080355) (lf 15235080355)) (node (lf 8634058123378647646346) (lf 112155286896698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574823) (lf 7969741112153366380552) (lf 69826572574823) (lf 69826572574823)) (node (lf 92368305455144) (lf 7674737337554715590692) (lf 92368305455144) (lf 92368305455144)))) (node (node (node (lf 756683911430455428) (lf 136348770959432) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719403) (lf 981901273039798316) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 9150539935839179931724) (lf 118761551708308) (lf 118761551708308)) (node (lf 1720444884563640382) (lf 7674755338759085572108) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14027202705) (lf 136347495268380) (lf 14027202705) (lf 14027202705)) (node (lf 450613) (lf 1080976068271767604) (lf 450613) (lf 450613)) (node (lf 745549) (lf 8486529212276024311894) (lf 745549) (lf 745549)) (node (lf 3473723) (lf 7674755343157132083220) (lf 3473723) (lf 3473723))) (node (node (lf 85232590957989897410068490) (lf 1080981565829988380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276495052932) (lf 1116992771199664182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007367) (lf 6051198663690790535176) (lf 15504007367) (lf 15504007367)) (node (lf 3391859) (lf 7453250302382673575962) (lf 3391859) (lf 3391859))) (node (node (lf 92370051022980) (lf 1053934678895444008) (lf 92370051022980) (lf 92370051022980)) (node (lf 114362968211596) (lf 1117010363385823290) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485287) (lf 7969885227341442498568) (lf 140203773485287) (lf 140203773485287)) (node (lf 9328607276) (lf 7674728331454972461094) (lf 9328607276) (lf 9328607276)))))) (node (node (node (node (node (lf 155653) (lf 125353654517804) (lf 7969786166841337839658) (lf 155653)) (node (lf 125355601207428) (lf 1026913080728682536) (lf 125355601207428) (lf 125355601207428)) (node (lf 7449747535) (lf 1144039658134208570) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 7969930263337716285448) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1138699) (lf 1026932874555457612) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1080981565829988396) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 9150548943038434689100) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114775742) (lf 5903633724897170210836) (lf 17114775742) (lf 17114775742))) (node (node (lf 10134659219) (lf 116553870114844) (lf 10134659219) (lf 10134659219)) (node (lf 434217) (lf 1008922871206674484) (lf 434217) (lf 434217)) (node (lf 696397) (lf 9371981935014948159574) (lf 696397) (lf 696397)) (node (lf 3277119) (lf 6272586621870053474326) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236565) (lf 1035947767908483100) (lf 18143888236565) (lf 18143888236565)) (node (lf 47834057990211) (lf 8265060179407863906358) (lf 47834057990211) (lf 47834057990211)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959)) (node (lf 3375481) (lf 891797394923503642) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597575) (lf 128651921014836) (lf 7674737355146901635140) (lf 1597575)) (node (lf 8486322024707362447494) (lf 8265123222106065813544) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 62127843434569) (lf 1026937269984591944) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 8781316788803793485836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112709673787525) (lf 1053959969877868630) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 1144050653250650156) (lf 1450033) (lf 1450033)) (node (lf 1108004270018969750) (lf 8855473095452583051340) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 10000416900) (lf 1026920777309929500) (lf 10000416900) (lf 10000416900)) (node (lf 12819292335) (lf 1026940568519524404) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8634112174264247173210) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 1117019159478976540) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 8486466144289054965814) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112361) (lf 5903651732698609958920) (lf 16175112361) (lf 16175112361)) (node (lf 92368305192988) (lf 7453340377673756033056) (lf 92368305192988) (lf 92368305192988)))) (node (node (node (lf 2483200005) (lf 1080963975187660854) (lf 2483200005) (lf 2483200005)) (node (lf 11879653543) (lf 119852807651372) (lf 11879653543) (lf 11879653543)) (node (lf 1080987069898670284) (lf 1117012562409111624) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8523817079) (lf 7231817308207136849932) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 1144039659006836836) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 116553870164020) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 9150566961834990714964) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 8781370836397368541204) (lf 3195173) (lf 3195173))) (node (node (lf 963870386419851398) (lf 126450682888220) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033746499) (lf 1144039658134208564) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 9150621013826612281444) (lf 6913024035) (lf 6913024035)) (node (lf 3490145) (lf 8781505945485701529622) (lf 3490145) (lf 3490145))) (node (node (lf 123156108132496) (lf 1144006672784916520) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291233317385788735498) (lf 9371972910223507357750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7231862342004387381256) (lf 131407411962059) (lf 131407411962059)) (node (lf 128652189450268) (lf 7674593222366639472676) (lf 128652189450268) (lf 128652189450268)))) (node (node (node (lf 1122439) (lf 136348770959418) (lf 1122439) (lf 1122439)) (node (lf 1053937981793255562) (lf 1116992771199516716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 1117021358502264904) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7453232280287582666764) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 1116985074618007580) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 128649974579252) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087635) (lf 9371999948313946046548) (lf 6376087635) (lf 6376087635)) (node (lf 3178801) (lf 7453277320681902964756) (lf 3178801) (lf 3178801))) (node (node (lf 5972959241) (lf 1008922871206674460) (lf 5972959241) (lf 5972959241)) (node (lf 97926681079912863791333380) (lf 1080963973643714614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 5903588682303826657288) (lf 15369789637) (lf 15369789637)) (node (lf 3539307) (lf 7231844337501482516506) (lf 3539307) (lf 3539307))) (node (node (lf 55528357404707) (lf 819747495990444072) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921869) (lf 963882476215304250) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 7453277314084833198088) (lf 69826438291535) (lf 69826438291535)) (node (lf 1026913083346157608) (lf 7010528451209908797478) (lf 1026913083346157608) (lf 1026913083346157608))))) (node (node (node (node (lf 286731) (lf 136348770959404) (lf 7453376411968333201450) (lf 286731)) (node (lf 88859811084653856798556166) (lf 8265060171711282511912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 954875276826345544) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 5903624713299868942348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 614411) (lf 981901276328181844) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1117012562409111596) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 8634058123372137234508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 7010438369321756573716) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 125351036878876) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 1080980466318344244) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 9372026971011221946454) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 7453178242589612261398) (lf 3195205) (lf 3195205))) (node (node (lf 1946378253) (lf 1144034160575987740) (lf 1946378253) (lf 1946378253)) (node (lf 98531217821732469624815622) (lf 9150503894947532996662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 666607517949919240) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473785) (lf 6125057710773940551712) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335443) (lf 136348770959412) (lf 8781587036667273412678) (lf 1335443)) (node (lf 2751782949) (lf 8855446054063609479208) (lf 2751782949) (lf 2751782949)) (node (lf 62127843385361) (lf 1117009263874179144) (lf 62127843385361) (lf 62127843385361)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899))) (node (node (lf 112159649513604) (lf 1053962168901124186) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124826914795126824) (lf 954863182198259764) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106603593) (lf 9150666036628746534988) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 8781343814799604269076) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 1116992771199516700) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325151) (lf 1117012562409111604) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738332016672) (lf 9150666044325327929434) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391821) (lf 7305658333195195957270) (lf 3391821) (lf 3391821))) (node (node (lf 10805829783) (lf 1144046255204073500) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 8265123229802647207990) (lf 48933703852101) (lf 48933703852101)) (node (lf 131956832239784) (lf 6125039683181291503624) (lf 131956832239784) (lf 131956832239784)) (node (lf 100064886702108) (lf 7453376406470775062560) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 13221568645) (lf 1144014370239397942) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 131948911951916) (lf 11342749833) (lf 11342749833)) (node (lf 1080987069898653840) (lf 1080987063388209224) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800679) (lf 6051252709085342334988) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 1144042957541720170) (lf 1695903) (lf 1695903)) (node (lf 100067571941522) (lf 126450682773556) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288969) (lf 8634085149367948017748) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 7010501419716539875348) (lf 3227943) (lf 3227943))) (node (node (lf 188437) (lf 954875276826345500) (lf 188437) (lf 188437)) (node (lf 14161584323) (lf 1144040757645852724) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 9150666049822886068324) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 7969876227838769135638) (lf 3424613) (lf 3424613))) (node (node (lf 2886000675) (lf 918826688061014056) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 9371981917422762115126) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139946) (lf 7969732104954111623176) (lf 130857656139946) (lf 130857656139946)) (node (lf 139647305891868) (lf 7969759141945038684196) (lf 139647305891868) (lf 139647305891868)))) (node (node (node (lf 1122313) (lf 116557561364552) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 117653516124204) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704818709) (lf 1144050653250650184) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 7969759128750899150860) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 4832198684) (lf 11879456909) (lf 11879456909)) (node (lf 855784546461073558) (lf 954875276826345524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698561738) (lf 8855419057754612645974) (lf 14698561738) (lf 14698561738)) (node (lf 3375413) (lf 7453367392674450538516) (lf 3375413) (lf 3375413))) (node (node (lf 32437673631771) (lf 1080980466318344220) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377247941) (lf 954863182198407222) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 720660609083113498) (lf 3342703) (lf 3342703))) (node (node (lf 55528894308389) (lf 8264961092519480180776) (lf 55528894308389) (lf 55528894308389)) (node (lf 12248998395249496195084) (lf 1117004865827602490) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192090855) (lf 855758702299824136) (lf 132507192090855) (lf 132507192090855)) (node (lf 1116985075625295912) (lf 7674638259462424887334) (lf 1116985075625295912) (lf 1116985075625295912))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607284) (lf 909820589526040618) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 8043735271623384268840) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448519) (lf 1026932871938015304) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 1026937272601968724) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1035953265466703916) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748119) (lf 8486511192379956658252) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 7969669061156398088212) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 136347495333916) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 1008923970718318644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690001951) (lf 8634085152666482901082) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 6051252714582900473878) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 1080987063388209180) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 8486457137089800208438) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 6051207670890045292552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 738678306127511584) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 954863185889493046) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 9150611973642008690728) (lf 2751782921) (lf 2751782921)) (node (lf 101553901350691461298454544) (lf 1035945568885194824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 7453160222693544607756) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1144034161448697946) (lf 647199) (lf 647199)) (node (lf 132503030849705) (lf 1026920777309929524) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 8634040113371674230868) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 6493974571253223391252) (lf 3277079) (lf 3277079))) (node (node (lf 5838725143) (lf 123151745237020) (lf 5838725143) (lf 5838725143)) (node (lf 1564849) (lf 1053965465221333044) (lf 1564849) (lf 1564849)) (node (lf 15101198496) (lf 9150612004428334268512) (lf 15101198496) (lf 15101198496)) (node (lf 3342673) (lf 7010528442413815775254) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 92363808931880) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 8412724203990356328502) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1925227) (lf 7305631303900850290696) (lf 1925227) (lf 1925227)) (node (lf 112159514787868) (lf 7674755349754201849888) (lf 112159514787868) (lf 112159514787868)))) (node (node (node (lf 11074183301) (lf 117657073008698) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 954863182198259756) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 1053967664244621384) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7231844329804901122060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 92363808899100) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 139646432919604) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 8486529211176512684116) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162411) (lf 7674584206371291693076) (lf 3162411) (lf 3162411))) (node (node (lf 5972877321) (lf 1026932871938015260) (lf 5972877321) (lf 5972877321)) (node (lf 15235342531) (lf 1117024657037197364) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 9371999958209550696550) (lf 15772442787) (lf 15772442787)) (node (lf 3359079) (lf 891795195900248086) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 1008898681950601256) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 9150666024534118629430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999)) (node (lf 819747500218302504) (lf 7969786163542802956324) (lf 819747500218302504) (lf 819747500218302504)))) (node (node (node (lf 4899282953) (lf 125353654517832) (lf 4899282953) (lf 4899282953)) (node (lf 1351106279510458380) (lf 1008918473160097836) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 7674728317161321299980) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 123151745122332) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220062870) (lf 1026932871938015284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410617757850) (lf 8486511197877514797142) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 7674737328758622568468) (lf 3522869) (lf 3522869))) (node (node (lf 85231410240267290920763402) (lf 1026938369496236060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839618) (lf 1026920777310076982) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400238163494748198) (lf 5534689829625983565832) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457393) (lf 7453232287984164061210) (lf 3457393) (lf 3457393))) (node (node (lf 88255274414891845003001860) (lf 9150404808059149271080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936861435992506508) (lf 1035944469373550650) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735783) (lf 7969876220142187741192) (lf 140203907735783) (lf 140203907735783)) (node (lf 3490021387) (lf 7453340380972290916390) (lf 3490021387) (lf 3490021387))))) (node (node (node (node (lf 1335429) (lf 119856096297012) (lf 7453376415266868084784) (lf 1335429)) (node (lf 127005875298467) (lf 8634031081983163662376) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1117004865827602504) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 7453151215494289850380) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 42334217805837) (lf 1117009265149542484) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1117019159478976556) (lf 12819226791) (lf 12819226791)) (node (lf 135804116066455) (lf 9371954907919625748556) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 6125012668180596998164) (lf 3293449) (lf 3293449))) (node (node (lf 3557007381) (lf 954863182198259740) (lf 3557007381) (lf 3557007381)) (node (lf 11732412989545260630046) (lf 1080981565829988404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 8486529214475047567450) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424585) (lf 7453205264187376533526) (lf 3424585) (lf 3424585))) (node (node (lf 6375612447) (lf 1080989262411497500) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575865442438) (lf 9371900852629469298742) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712081639) (lf 7453160220494521352200) (lf 16712081639) (lf 16712081639)) (node (lf 3473791) (lf 7453250305681208459296) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630585349) (lf 1035927976698888199) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 4832264236) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353741) (lf 1144031961552699464) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 6051225687487578062860) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 1035953267949748324) (lf 1302673) (lf 1302673)) (node (lf 132503030800529) (lf 1116992771199516724) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901719) (lf 8265123246295321624660) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 7453205263087864905748) (lf 3293467) (lf 3293467))) (node (node (lf 118209782210711) (lf 117653516124188) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752126112) (lf 1035953265466703924) (lf 12752126112) (lf 12752126112)) (node (lf 7181475939) (lf 9150666047623862812768) (lf 7181475939) (lf 7181475939)) (node (lf 3490135) (lf 7969786155846221561878) (lf 3490135) (lf 3490135))) (node (node (lf 6509830161) (lf 1026913080728453160) (lf 6509830161) (lf 6509830161)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 720650713478463496) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 119856096296988) (lf 972865486751203360) (lf 119856096296988) (lf 119856096296988)))) (node (node (node (lf 73735) (lf 126450682773515) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1026920777309929516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1080990361923141704) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 981877083783626780) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 119852807815220) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006221012) (lf 8855473099850629562452) (lf 136354006221012) (lf 136354006221012)) (node (lf 3309867) (lf 7453232284685629177876) (lf 3309867) (lf 3309867))) (node (node (lf 172041) (lf 1117004865827602460) (lf 172041) (lf 172041)) (node (lf 46734412161093) (lf 954863182198292534) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542244) (lf 9372063010803357253738) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 6051252716781923729434) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 1080956277062271016) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 116553870278714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 747672311242735624) (lf 69826572574799) (lf 69826572574799)) (node (lf 954855489308098600) (lf 7969885242734605287460) (lf 954855489308098600) (lf 954855489308098600)))) (node (node (node (lf 79174032212100) (lf 954875280517398604) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 1008922871206674476) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 9371900864724097204300) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720444884563509310) (lf 7969903243938975268876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7674638256168252833928) (lf 100059182432284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120623157) (lf 1117004865827602484) (lf 8120623157) (lf 8120623157)) (node (lf 745501) (lf 8855464093750886432854) (lf 745501) (lf 745501)) (node (lf 3522875) (lf 7969903248337021779988) (lf 3522875) (lf 3522875))) (node (node (lf 86871821664394) (lf 1117010363385823260) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276964839556) (lf 1144014369366540342) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007335) (lf 6124985639985762959368) (lf 15504007335) (lf 15504007335)) (node (lf 3424627) (lf 7453277323980437848090) (lf 3424627) (lf 3424627))) (node (node (lf 125355601207458) (lf 1116985074618155048) (lf 125355601207458) (lf 125355601207458)) (node (lf 1695823) (lf 1008926169741606970) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 7674755336560062316552) (lf 131407411994831) (lf 131407411994831)) (node (lf 116557561364524) (lf 7674737338654227218470) (lf 116557561364524) (lf 116557561364524)))))) (node (node (node (node (node (lf 286725) (lf 126450682658827) (lf 7453340383171314171946) (lf 286725)) (node (lf 1368103) (lf 1053934678895558696) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1117019159478976570) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 1071931485487611912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106507) (lf 1035940071326973963) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1117010363385823276) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 8265123241897275113548) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114710206) (lf 6124994653782087483412) (lf 17114710206) (lf 17114710206))) (node (node (lf 10403094675) (lf 117653515960348) (lf 10403094675) (lf 10403094675)) (node (lf 8120606761) (lf 1026937269984591924) (lf 8120606761) (lf 8120606761)) (node (lf 696349) (lf 8855491115348650704982) (lf 696349) (lf 696349)) (node (lf 3309887) (lf 7010456384819777716246) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236557) (lf 1053962166686400540) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 8486421108292781178934) (lf 56630687883331) (lf 56630687883331)) (node (lf 15503777959) (lf 7453151213295266594824) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 8781541976481743814682) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204363) (lf 128649974415371) (lf 7969885260326791331908) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8634058103580927934504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750395977) (lf 1035944469373550664) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174948529) (lf 5682272791614206427148) (lf 16174948529) (lf 16174948529))) (node (node (lf 79174300680324) (lf 1008926172627337306) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695688749) (lf 100059450884148) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108003719927611542) (lf 9150621000632472748108) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 1035927976698888220) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 1035947767908483124) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 9150621008329054142554) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 1144040757645852700) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 8634040096878999814198) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711983273) (lf 7453178234893030866952) (lf 16711983273) (lf 16711983273)) (node (lf 9328492572) (lf 855771896439357472) (lf 9328492572) (lf 9328492572)))) (node (node (node (lf 9463472261) (lf 1080963975456096310) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 123151745187884) (lf 11342766217) (lf 11342766217)) (node (lf 1008921229322190992) (lf 1144034160575987784) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1053968763756265483) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 117653516009524) (lf 3959873587) (lf 3959873587)) (node (lf 5973385289) (lf 9371927890719907987540) (lf 5973385289) (lf 5973385289)) (node (lf 3227941) (lf 6125057704176870785044) (lf 3227941) (lf 3227941))) (node (node (lf 7896026205551422750854) (lf 128649974579228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6644359235) (lf 1053968763756265524) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 819747494782468136) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 8634112154473037873206) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027)) (node (lf 131950724382748) (lf 7969741127546529169444) (lf 131950724382748) (lf 131950724382748)))) (node (node (node (lf 1237127) (lf 139647305891898) (lf 1237127) (lf 1237127)) (node (lf 128654538793098) (lf 1144014369366392876) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569923) (lf 1144042956669141064) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7674593209172499939340) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 1144006672784883740) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 131948912115764) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087627) (lf 9372026969911710318676) (lf 6376087627) (lf 6376087627)) (node (lf 3211569) (lf 7969786154746709934100) (lf 3211569) (lf 3211569))) (node (node (lf 729121) (lf 1026937269984591900) (lf 729121) (lf 729121)) (node (lf 117111747289283) (lf 1116992771199549494) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 6051162634893771505672) (lf 15369789605) (lf 15369789605)) (node (lf 3260783) (lf 7305631313796454940698) (lf 3260783) (lf 3260783))) (node (node (lf 55528894275619) (lf 7527091329569755938856) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 981896874993221690) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 7969786148149640167432) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1035920282600914984) (lf 7453250308979743342630) (lf 1035920282600914984) (lf 1035920282600914984))))) (node (node (node (node (lf 548875) (lf 139647305891884) (lf 8781541985277836836906) (lf 548875)) (node (lf 88859811120685952419553286) (lf 8412634124301227360296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 963882476215304264) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 6051198665889813790732) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1155211) (lf 1008922871206674439) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1026943867054456876) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 8855419052257054507084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 126450682724380) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1117009263874179124) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 9372062999808240975958) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227973) (lf 7674539171474529533974) (lf 3227973) (lf 3227973))) (node (node (lf 18143888187405) (lf 1026943867054456860) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848774) (lf 7896161326730020814902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 8781316786604770230280) (lf 135805726941383) (lf 135805726941383)) (node (lf 3187075) (lf 6272631663363885400096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 100064886734902) (lf 972886377472131142) (lf 1597587)) (node (lf 22542605918217) (lf 9150593959243499175976) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 981902372551442504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 1080983766665396314) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 963870381587218484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 9372026965513663807564) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 6051252713483388846100) (lf 3293455) (lf 3293455))) (node (node (lf 14228299908) (lf 1144014369366392860) (lf 14228299908) (lf 14228299908)) (node (lf 140200551833775) (lf 1144034160575987764) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 9372026973210245202010) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178833) (lf 7453232285785140805654) (lf 3178833) (lf 3178833))) (node (node (lf 12819112095) (lf 1144050653250650140) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 8412697182392592056374) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750888) (lf 6493974564656153624584) (lf 136354878750888) (lf 136354878750888)) (node (lf 9328607260) (lf 7674737335355692335136) (lf 9328607260) (lf 9328607260)))) (node (node (node (lf 10000375941) (lf 9328721978) (lf 10000375941) (lf 10000375941)) (node (lf 11879653513) (lf 136347495333932) (lf 11879653513) (lf 11879653513)) (node (lf 1728595) (lf 1117015860944044104) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 6125039685380314759180) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695919) (lf 92361929850908) (lf 1695919) (lf 1695919)) (node (lf 3557187621) (lf 128649974464564) (lf 3557187621) (lf 3557187621)) (node (lf 8120967257) (lf 8855446078252865290324) (lf 8120967257) (lf 8120967257)) (node (lf 3260711) (lf 7231862348601457147924) (lf 3260711) (lf 3260711))) (node (node (lf 2214780937) (lf 963882476215304220) (lf 2214780937) (lf 2214780937)) (node (lf 15235326147) (lf 1080992560946430004) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 9372026978707803340900) (lf 15772475619) (lf 15772475619)) (node (lf 3457381) (lf 882787996645490710) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 954855485616848936) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 8855491097756464660534) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 738665111987978248) (lf 130857655943338) (lf 130857655943338)) (node (lf 92368305225768) (lf 7231916400593078714404) (lf 92368305225768) (lf 92368305225768)))) (node (node (node (lf 4899020805) (lf 117657073008712) (lf 4899020805) (lf 4899020805)) (node (lf 24741897609229) (lf 131948912115756) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544182333624451366932) (lf 8043735291414593568844) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307161176) (lf 7453277316283856453644) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940557) (lf 112155286667292) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 963882476215304244) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698561690) (lf 9150566962934502342742) (lf 14698561690) (lf 14698561690)) (node (lf 3391797) (lf 7674728321559367811092) (lf 3391797) (lf 3391797))) (node (node (lf 32437539397651) (lf 1117009263874179100) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289221) (lf 963870381587365942) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 7453115184498247565320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375473) (lf 8781370839695903424538) (lf 3375473) (lf 3375473))) (node (node (lf 55528894341157) (lf 8412535045109425029160) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 963886874261880890) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 7305793433487435923464) (lf 140203907735787) (lf 140203907735787)) (node (lf 1116985075893731368) (lf 7969786164642314584102) (lf 1116985075893731368) (lf 1116985075893731368))))) (node (node (node (node (lf 1106053) (lf 9060286516) (lf 8781587021274110623786) (lf 1106053)) (node (lf 127005338443943) (lf 8265096200508301541416) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040730831) (lf 1035940071326974024) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7010429357724455305228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 1035944469373550603) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1117018059967332396) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 8634085144969901506636) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 675621314274443284) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 139646432870428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 1026938369496236084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 8855446081551400173658) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293511) (lf 6272613643467817746454) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 1117015860944044060) (lf 2214846491) (lf 2214846491)) (node (lf 963883583311200390) (lf 8634031089679745056822) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175128805) (lf 6272568599774962565128) (lf 16175128805) (lf 16175128805)) (node (lf 3383707) (lf 6494001599448057430048) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 963870385144250422) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 9150620980841263448104) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573325) (lf 1053959967663112264) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7674521151578461880332) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 1035927976698888244) (lf 16174686383) (lf 16174686383)) (node (lf 6510288983) (lf 8855401042256591503444) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463))) (node (node (lf 5838921751) (lf 136347495383068) (lf 5838921751) (lf 5838921751)) (node (lf 1564833) (lf 1080987063388209204) (lf 1564833) (lf 1564833)) (node (lf 123709555343520) (lf 9371972933313251541088) (lf 123709555343520) (lf 123709555343520)) (node (lf 3490133) (lf 7305676347593705472022) (lf 3490133) (lf 3490133))) (node (node (lf 1318945) (lf 918826688060948520) (lf 1318945) (lf 1318945)) (node (lf 12101460469257547055112) (lf 8486511180285328752694) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076604459) (lf 7453205256490795139080) (lf 61030076604459) (lf 61030076604459)) (node (lf 116557292929052) (lf 7969903254934091546656) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 13221666949) (lf 119856096297018) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 963870381587218476) (lf 32438613270563) (lf 32438613270563)) (node (lf 5839151123) (lf 1080989262411497544) (lf 5839151123) (lf 5839151123)) (node (lf 17114800375) (lf 7305631306099873546252) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 918826688060915740) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 112155286896692) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 9150611997831264501844) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179))) (node (node (lf 729111) (lf 1035940071326973980) (lf 729111) (lf 729111)) (node (lf 14161633475) (lf 1144046255204073524) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 9150666050922397696102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408231) (lf 7674755344256643710998) (lf 3408231) (lf 3408231))) (node (node (lf 11476983971) (lf 1026913080728518696) (lf 11476983971) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 9372026953419035902006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929895) (lf 7453232278088559411208) (lf 62129856929895) (lf 62129856929895)) (node (lf 92368305340456) (lf 792723700679311396) (lf 92368305340456) (lf 92368305340456)))) (node (node (node (lf 79791760605864921497911300) (lf 126450682888203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351104630041640972) (lf 1035940071326973996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307415701) (lf 8634031101774372962380) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7453376395475658784780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879587985) (lf 125351036813340) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 1035940071326974004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 8855446079352376918102) (lf 794715) (lf 794715)) (node (lf 3359035) (lf 7969885233938512265236) (lf 3359035) (lf 3359035))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284410613892) (lf 1035927976699035702) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012120989734) (lf 5682263782215928414216) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3482023) (lf 747682206847385626) (lf 3482023) (lf 3482023))) (node (node (lf 125905424130211) (lf 9371765736944066543656) (lf 125905424130211) (lf 125905424130211)) (node (lf 114362968260748) (lf 1117009263874179130) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735759) (lf 7453376393276635529224) (lf 140203907735759) (lf 140203907735759)) (node (lf 100059182366727) (lf 8781505954281794551846) (lf 100059182366727) (lf 100059182366727))))) (node (node (node (node (lf 1597573) (lf 125353654517812) (lf 7674755358550294872112) (lf 1597573)) (node (lf 6715398561535624495238) (lf 8855392010868080934952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 963886874261880904) (lf 1712209) (lf 1712209)) (node (lf 202317723467824) (lf 7674512144379207122956) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 80999653353768227677749252) (lf 981902375839809622) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1144040757645852716) (lf 16040452263) (lf 16040452263)) (node (lf 1108004270019068102) (lf 8486529206778466173004) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326217) (lf 6272586620770541846548) (lf 3326217) (lf 3326217))) (node (node (lf 5704491029) (lf 963870381587218460) (lf 5704491029) (lf 5704491029)) (node (lf 11732696719070832476190) (lf 1117010363385823284) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424664121374) (lf 8855464095949909688410) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457353) (lf 7969714098252183502870) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 1117018059967332380) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 8043744286519220420662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128745) (lf 7674521149379438624776) (lf 16175128745) (lf 16175128745)) (node (lf 3506559) (lf 765699903891783712) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 1035927976698888203) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 112155286732844) (lf 97318121824421) (lf 97318121824421)) (node (lf 123709085556881) (lf 1008926169741606984) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 1053967666459263076) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 1144014369366392884) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 8412697198885266473044) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 7674566191972782178324) (lf 3391773) (lf 3391773))) (node (node (lf 819742003734659206) (lf 119852807815196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 1053967664244621364) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 9372026976508780085344) (lf 6778806339) (lf 6778806339)) (node (lf 3277151) (lf 7305766419586253045782) (lf 3277151) (lf 3277151))) (node (node (lf 10625756950164884652048) (lf 1035920280117411880) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 8486529194683838267446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 6125057697579801018376) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 123154631229468) (lf 6494001601647080685604) (lf 123154631229468) (lf 123154631229468)))) (node (node (node (lf 188423) (lf 126453166161978) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1035927976698888236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 1117019159478976584) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7453223273088327909388) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473609) (lf 1008898681950502940) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 123151745351732) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007638) (lf 9371981933915436531796) (lf 136354476007638) (lf 136354476007638)) (node (lf 3391789) (lf 6494019607249497178132) (lf 3391789) (lf 3391789))) (node (node (lf 5972860937) (lf 1144026463994478620) (lf 5972860937) (lf 5972860937)) (node (lf 55530505183301) (lf 963870381587251254) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 9372063014101892137072) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 6125039693076896153626) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 1116985074618105896) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 117653516124218) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 6494019600652427411464) (lf 69826572574767) (lf 69826572574767)) (node (lf 963862688562855976) (lf 7674755351953225105444) (lf 963862688562855976) (lf 963862688562855976)))) (node (node (node (lf 756683911430455428) (lf 963882479772155980) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228259887) (lf 1035944469373550636) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 8043744298613848326220) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310388927) (lf 909804096851623948) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 3892740124) (lf 1204243) (lf 1204243)) (node (lf 450601) (lf 1144026463994478644) (lf 450601) (lf 450601)) (node (lf 794709) (lf 9150611998930776129622) (lf 794709) (lf 794709)) (node (lf 3162431) (lf 8781623037976501747732) (lf 3162431) (lf 3162431))) (node (node (lf 119857371897994) (lf 1144031961552699420) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630279) (lf 7822338321638029361206) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 6493920521460625080328) (lf 16577847527) (lf 16577847527)) (node (lf 3473779) (lf 7453340374375221149722) (lf 3473779) (lf 3473779))) (node (node (lf 1026913085091496068) (lf 918826688061177896) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465227) (lf 1117012562409111610) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994799) (lf 7969903241739952013320) (lf 131407411994799) (lf 131407411994799)) (node (lf 117657073008684) (lf 7674755353052736733222) (lf 117657073008684) (lf 117657073008684)))))) (node (node (node (node (node (lf 548869) (lf 126453166161964) (lf 7453367404769078444074) (lf 548869)) (node (lf 56628540153895) (lf 7822338313941447966760) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 1117024657037197370) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017742) (lf 5534689831825006821388) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 221195) (lf 1053954472319729740) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1008926169741606956) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 8412697194487219961932) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204243271870) (lf 6272568606372032331796) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013707411) (lf 119852807651356) (lf 12013707411) (lf 12013707411)) (node (lf 991285) (lf 1035944469373550644) (lf 991285) (lf 991285)) (node (lf 630813) (lf 9150639020528540401750) (lf 630813) (lf 630813)) (node (lf 3350935) (lf 7231817313704694988822) (lf 3350935) (lf 3350935))) (node (node (lf 2214830107) (lf 1080983764853276700) (lf 2214830107) (lf 2214830107)) (node (lf 98530627489893313900199942) (lf 8633995060882726027318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 7674512142180183867400) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424633) (lf 7969903251635556663322) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335435) (lf 128652189450292) (lf 7969930296323065118788) (lf 1335435)) (node (lf 1384489) (lf 8412724196293774934056) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1053958868151468104) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 5903633720499123699724) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 918813498284261508) (lf 1026940571136852058) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695672361) (lf 100060390408244) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 8855491109851092566092) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7969687075554907602964) (lf 3211535) (lf 3211535))) (node (node (lf 14228299922) (lf 1053942375476805660) (lf 14228299922) (lf 14228299922)) (node (lf 17114325175) (lf 1053962166686400564) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018385) (lf 9371981937213971415130) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260747) (lf 7969732112650693017622) (lf 3260747) (lf 3260747))) (node (node (lf 6375858207) (lf 1117021358502264860) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 8855401025763917086774) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081577) (lf 693629115714191368) (lf 16712081577) (lf 16712081577)) (node (lf 9060122652) (lf 7305793446681575456800) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 10000343173) (lf 1116992772206690358) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 126450682724396) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080978823360118928) (lf 1026943867054456904) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 1117019159478976523) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 123151745237044) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 8412724220483030745172) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407))) (node (node (lf 2214780949) (lf 136347495497756) (lf 2214780949) (lf 2214780949)) (node (lf 13356277955) (lf 1080990361923141684) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 8855491123045232099428) (lf 15772459235) (lf 15772459235)) (node (lf 3375461) (lf 7453367393773962166294) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 92362869473320) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 8855473083357955145782) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 7453223270889304653832) (lf 131407411765419) (lf 131407411765419)) (node (lf 136348502523932) (lf 7231889378995314442276) (lf 136348502523932) (lf 136348502523932)))) (node (node (node (lf 1368199) (lf 112159514787912) (lf 1368199) (lf 1368199)) (node (lf 128654337392778) (lf 112155286896684) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569875) (lf 1117024657037197384) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 3490021404) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 136347495497780) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087579) (lf 8412697199984778100822) (lf 6376087579) (lf 6376087579)) (node (lf 3244337) (lf 7453340371076686266388) (lf 3244337) (lf 3244337))) (node (node (lf 729097) (lf 1035944469373550620) (lf 729097) (lf 729097)) (node (lf 125907840311491) (lf 1144014369366425654) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 7453205266386399789082) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 7822239234749645635624) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996941) (lf 1008918473160097850) (lf 5167996941) (lf 5167996941)) (node (lf 110621361578709332299202606) (lf 792708307516522504) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1053934681110429736) (lf 7674611237864660615206) (lf 1053934681110429736) (lf 1053934681110429736))))) (node (node (node (node (lf 286739) (lf 100064618266676) (lf 7674755355251759988778) (lf 286739)) (node (lf 88859811120685952352403462) (lf 9150503887250951602216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 981896874993221704) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 6124985642184786214924) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269899) (lf 1008922871206674443) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1035951066443415596) (lf 11879702695) (lf 11879702695)) (node (lf 103367511405016791359471638) (lf 9150566957436944203852) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 7305586274501646270484) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 128649974415388) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 1144030862041055284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690001999) (lf 8412724223781565628506) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162439) (lf 693636812295585814) (lf 3162439) (lf 3162439))) (node (node (lf 2214830093) (lf 1035951066443415580) (lf 2214830093) (lf 2214830093)) (node (lf 98531217821735768159698950) (lf 8265096208204882935862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 5682272789415183171592) (lf 135805726941351) (lf 135805726941351)) (node (lf 3219847) (lf 6493992592248802672672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 100060390408199) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 8486529186987256873000) (lf 3288670247) (lf 3288670247)) (node (lf 101553901283135817486237712) (lf 1008923970718318664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 1117012563684425818) (lf 647185) (lf 647185)) (node (lf 11216124826914795094032) (lf 981884780365135924) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401685) (lf 8265105231896812109908) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 6125039689778361270292) (lf 3326223) (lf 3326223))) (node (node (lf 5838659603) (lf 116553870163996) (lf 5838659603) (lf 5838659603)) (node (lf 140200551833759) (lf 1026943867054456884) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101264080) (lf 8486529217773582450784) (lf 15101264080) (lf 15101264080)) (node (lf 3211601) (lf 8781397859094644441110) (lf 3211601) (lf 3211601))) (node (node (lf 10671579287) (lf 92362466754600) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 8855419040162426601526) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549855912) (lf 7010483398720960593928) (lf 136355549855912) (lf 136355549855912)) (node (lf 9060286492) (lf 7969885240535582031904) (lf 9060286492) (lf 9060286492)))) (node (node (node (lf 11074117765) (lf 112159514787898) (lf 11074117765) (lf 11074117765)) (node (lf 792726454291169416) (lf 139646432870444) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 1144037459110920264) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 6272613637970259607564) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 92362466721820) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557072917) (lf 131948912001076) (lf 3557072917) (lf 3557072917)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 7305649324896429572116) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 981896874993221660) (lf 270359) (lf 270359)) (node (lf 13624729795) (lf 1117021358502264884) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 9372063007504822370404) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 7674737329858134196246) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 963862685005807656) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 9150639002936354357302) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 6494001586253917896712) (lf 129207784521898) (lf 129207784521898)) (node (lf 92368036855848) (lf 7453277329477995986980) (lf 92368036855848) (lf 92368036855848)))) (node (node (node (lf 2751602697) (lf 119856096297032) (lf 2751602697) (lf 2751602697)) (node (lf 26941055082509) (lf 136347495497772) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 8265096220299510841420) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 7969786150348663422988) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805715081) (lf 116553870049308) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220161174) (lf 981896874993221684) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698496154) (lf 9371927891819419615318) (lf 14698496154) (lf 14698496154)) (node (lf 3424565) (lf 7969876226739257507860) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 1144030862041055260) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 981884780365283382) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219142) (lf 7674476113383164837896) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408241) (lf 7453223280784909303834) (lf 3408241) (lf 3408241))) (node (node (lf 55528894275589) (lf 8486322021404397453352) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713566560397) (lf 981901273039798330) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 7453367386077380771848) (lf 132507192090831) (lf 132507192090831)) (node (lf 1144006673658003496) (lf 8781442903887011250214) (lf 1144006673658003496) (lf 1144006673658003496))))) (node (node (node (node (lf 1138821) (lf 116557292929076) (lf 7453340386469849055280) (lf 1138821)) (node (lf 127005875314855) (lf 8412670153098246389800) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893198023) (lf 1053954470104891464) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 7231790286609372577804) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 24740957921293) (lf 1053958870366240852) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226795) (lf 1053968763756265516) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415255) (lf 8855446073854818779212) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 8781325800401094754324) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 100060390408220) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1035945568885194804) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 9150593986731289870426) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 7231844335302459260950) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 1144037459110920220) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 8855392018564662329398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999717) (lf 7231799291609604079624) (lf 16711999717) (lf 16711999717)) (node (lf 3408255) (lf 7453232291282698944544) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409359877) (lf 981884783653765174) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 9150638995239772962856) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595533) (lf 1080981565829988424) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1117015862219309152) (lf 1187979) (lf 1187979)) (node (lf 11879653521) (lf 1053942375476805684) (lf 11879653521) (lf 11879653521)) (node (lf 66526426882121) (lf 9150548947436481200212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7231844334202947633172) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 112155286896668) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243169) (lf 1117015860944044084) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 9371981940512506298464) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 7453250300183650320406) (lf 3359063) (lf 3359063))) (node (node (lf 6509830173) (lf 954855485616783400) (lf 6509830173) (lf 6509830173)) (node (lf 12101460473106039078920) (lf 8634085132875273601078) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 58830516477995) (lf 7674566185375712411656) (lf 58830516477995) (lf 58830516477995)) (node (lf 116557561364508) (lf 909815091967901728) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 13221798021) (lf 123154631229498) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 981884780365135916) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 1117018059967332424) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 7453205258689818394636) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 954855485616750620) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 116553870278708) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930389) (lf 9371972926716181774420) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 738671709057744916) (lf 3244331) (lf 3244331))) (node (node (lf 2214764553) (lf 1053954470104891420) (lf 2214764553) (lf 2214764553)) (node (lf 15235375299) (lf 1144050653250650164) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 9372063008604333998182) (lf 1876069) (lf 1876069)) (node (lf 3424615) (lf 7969930271034297679894) (lf 3424615) (lf 3424615))) (node (node (lf 12013854883) (lf 1035920280117477416) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478226456714) (lf 9372062982216054931510) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574827) (lf 7674593206973476683784) (lf 69826572574827) (lf 69826572574827)) (node (lf 92363808899083) (lf 7453340379872779288612) (lf 92363808899083) (lf 92363808899083)))) (node (node (node (lf 92918464454789) (lf 131950724382792) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 1117004865827602476) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 8855392030659290234956) (lf 118761551708356) (lf 118761551708356)) (node (lf 1720444884563640414) (lf 8781541968785162420236) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14027071633) (lf 126450682658844) (lf 14027071633) (lf 14027071633)) (node (lf 3691421737) (lf 1053954470104891444) (lf 3691421737) (lf 3691421737)) (node (lf 745557) (lf 9150593984532266614870) (lf 745557) (lf 745557)) (node (lf 3391803) (lf 8781541973183208931348) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897477251082) (lf 1053959967663112220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026932878448541828) (lf 1080963973643829302) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911075) (lf 5903624711100845686792) (lf 16040911075) (lf 16040911075)) (node (lf 3359091) (lf 7010528444612839030810) (lf 3359091) (lf 3359091))) (node (node (lf 125905424130181) (lf 954855485616898088) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713499443340) (lf 1080981565829988410) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735727) (lf 7674737322161552801800) (lf 140203907735727) (lf 140203907735727)) (node (lf 100059182366731) (lf 7305793449980110340134) (lf 100059182366731) (lf 100059182366731))))) (node (node (node (node (lf 1204359) (lf 126450682724363) (lf 7969903263730184568880) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9150539916047970631720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523156041) (lf 981901273039798344) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194321) (lf 7969660049559096819724) (lf 16175194321) (lf 16175194321))) (node (node (lf 81000833945388945089052676) (lf 1008923973604081750) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 1117021358502264876) (lf 16040583343) (lf 16040583343)) (node (lf 972895731106496662) (lf 8855464088253328293964) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178765) (lf 7010456383720266088468) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 981884780365135900) (lf 5704687637) (lf 5704687637)) (node (lf 11732696719070564040734) (lf 1144031961552699444) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658228184424395685918) (lf 9150612001129799385178) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490121) (lf 720658410059857942) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 1144039658134208540) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999657) (lf 7969669054559328321544) (lf 16711999657) (lf 16711999657)) (node (lf 9060286475) (lf 8781415878990712094752) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 2483134469) (lf 1053942377423388726) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 116553870114860) (lf 11342766245) (lf 11342766245)) (node (lf 132505178579089) (lf 1026940568519524424) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 6272586616372495335436) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695889) (lf 1080989264223535204) (lf 1695889) (lf 1695889)) (node (lf 1080961229026295952) (lf 4832313396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 8486484175180238897236) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785))) (node (node (lf 963857191810515078) (lf 123151745351708) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4765294659) (lf 1080989262411497524) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 8634112179761805312100) (lf 6778806307) (lf 6778806307)) (node (lf 3318163) (lf 7453340372176197894166) (lf 3318163) (lf 3318163))) (node (node (lf 15100813471) (lf 1053934678895329320) (lf 15100813471) (lf 15100813471)) (node (lf 99740291179273090748661770) (lf 8855464076158700388406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 6272631650169745866760) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 125353654517788) (lf 7231871364596804927524) (lf 125353654517788) (lf 125353654517788)))) (node (node (node (lf 319495) (lf 128652189450298) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1053942375476805676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1144040757645852744) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 7969732107153134878732) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957257) (lf 1026913080728420380) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 125351037042740) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 8855491114249139077204) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440941) (lf 7453250299084138692628) (lf 3440941) (lf 3440941))) (node (node (lf 729109) (lf 963886874261880860) (lf 729109) (lf 729109)) (node (lf 55531042054213) (lf 1008906378532044854) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 5460866824533992112136) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 6272613645666841002010) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 1144006672784982056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 123151745351738) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 7453250292487068925960) (lf 69826438324327) (lf 69826438324327)) (node (lf 981877087072370728) (lf 7969930278730879074340) (lf 981877087072370728) (lf 981877087072370728)))) (node (node (node (lf 92368171745412) (lf 981896878281670732) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449485359) (lf 1117009263874179116) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 17114775790) (lf 972854491634925580) (lf 17114775790) (lf 17114775790))) (node (node (lf 1812111379) (lf 4832264220) (lf 1812111379) (lf 1812111379)) (node (lf 8120623145) (lf 963886874261880884) (lf 8120623145) (lf 8120623145)) (node (lf 794701) (lf 8855473100950141190230) (lf 794701) (lf 794701)) (node (lf 3211583) (lf 5903651740395191353366) (lf 3211583) (lf 3211583))) (node (node (lf 119857170497674) (lf 1008926169741606940) (lf 119857170497674) (lf 119857170497674)) (node (lf 43435608825923) (lf 7896125297933001785398) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040911047) (lf 7010429355525432049672) (lf 16040911047) (lf 16040911047)) (node (lf 3506547) (lf 855768597904474138) (lf 3506547) (lf 3506547))) (node (node (lf 1026913085091496068) (lf 954855485617012776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465223) (lf 1117015860944044090) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485263) (lf 909801897828368392) (lf 140203773485263) (lf 140203773485263)) (node (lf 119856096297004) (lf 7969903258232626429990) (lf 119856096297004) (lf 119856096297004)))))))
set_option maxRecDepth 524288 in
private def p27402 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e8a1c1c1cb010e09ec02f83831ce209ac12d86d70f021b2c16c914a8707052c8718ee6816b02d47bd8fe920023ce4043819f061a0a1c0e582db221102d613e90dd0d7645347bc8f371cce021c0cf810105b602d47e48383029e3e6a1c1c04920b902d606b805f00c6071c114826f007e082436786c70e7e1e34356868f0d461ad437180b50026028409b82ad067a0e0c210847f20164104807514d84fa02240e5914f229a3c2a8a7c1cb0112017c13e82db22a20b6c0e5808900be09f4186914f04bd4546723826b04b6453e8a786d68d7709f47f28f731e5a398c044819f061a0404135825d0db61cfc35d8173030a06247cb90c51db5453e3c086cb22954536186825f0dae1e04365805f04fa44e48a5c22f21454526017802d040241d40955147803e00b41cb50cf8112023412f81c9219e3f028a2c14d02923e5c8a1d0e31db5442612f86d50f1e1bfc884439d80d20e7289fc6b904bd43de22f84f08d7343dc35c5137a26e44fc89c91431baa054479647058e7e1c128a1d13b22823cdc0a88ddea2830a1c02f819f221244f4851513b845e44ea89fcde902a23cfa89ec6cb0f021c0289dc2331bc544e616a82d71e5944de6d281511e152a062888a808e531c1c394407d809201f289ac1ab019d44ce0e681fca1b7436c12f503f812240fa898c04b208944be13780d72141448e02f91228d571aac05a512d8c2a10ba895c70f0d2941a602d9068a1df019c87751298686443285ed0bd0169449e14090a2a24b349c1c08c448e471e3c39143d781260f5a891c2d5041d1a9602d80b50d4a1e3434a8075000a4292890c0f50385447e2688374a23b03ac88e43db81260f6a88ec067051e033a88cc19f010e446288dc2d52145446608082db0d61445e2ea8c64a22b148c28f506984620abc83490a2a2230ff402d83432221444e02d9111874e0e22354c6a90169443e396842ea15742ac05a46a98d521a6403a46af8d5e02d2886c5b50785414e29490528d1b016c346510b8d4a02d2852d0a504151de63c887790c614426186831aa20f1a6437351058a5210ca85ed0bd0419440e33a831e8e071d9c38151018c4a0afa858c013016a42c434550ff8e7e1b6a386c7810e191c5e3838716a1fb073c0fc46a78d4e02d2829c0b50866414c35250fb80a607340fc4259861a096287cc08904b11bde3c886f6a1ef1d9c36c50f584b643ce04e90f18db61cfc35150ef8b0a0e6a876c08d01d6433a875c11b023e25a23c3c7890f0d419e35680b48f3b1cec3a2879c8da71b4c83382a88cf71934288867aa1d30c1c55b50e781ce416a872c2c506320c42871c0e92171438620a80cea1bf011c03f50dd81ce269284ec0bb0182427286dc0b521621b5286cc78d0da5435e024906ea1ab072c2b6820ea1a71e0436546998f021a62358c05d016a1ac409b46f58f2a1bd2350c78f0d41434681b8746a15b18c48568746a19f013c05250c98f1e1b5285ed0bd0d9542ee02f90c8934b023402280a491ef23dc48681ed13311a462eb89a48d131b1c36786890d221a5438a90ba8e271aa405a468d816a1a9435486890d1a1a5438990bba17601d2866c7810e25432e367873f0e2943260e5820aa18f0d0c244838ea18b011c82e505580924152861c09d05521a84860c78f0dc942fe0498411019d1ac635890bd8f021aa2374c6910dd142ee0038388a173023484e50b78ece1ae285ac78d0d8d01e603180788d6f1e3c35b470f8f1a1c3a859c0b50d6e42c63c786a6a15742ac356417d811e05f2857c10302791ace35987670d9942b63ca87768407024410150ab841242a634886cea14f1e5c3aec7910eb9429636780b50d221ab2101c29704c907ee0fd801b040506060478180a147072c104418182160602850c2a9213f02d4371878d0d49427602680a4a13702ec05e833080ff018c03f477380ce0a6c0e6821e8d271a4c3b950998c8619e481cd0390cd9425e00e802f03f1425620e83f0a127023c0c041d989a619c20ebc1d703b218fa848c37d0a6e164a847c6450cd94236321867a8ddb1e44376508b8ca20e0424550898cb619c2843c1d1006140ae2ec838120551dee3bd8630a10b10fc313508380e612e46cf5081826a3d4239bc7950e6d41fe83d863e8ddf1e24377507d857a0ad4067507b805600b42aa5079852e098283bc29504c541d61b583f08f270f341f8444b8cee185c3c987950ed9110e22180bf089541ce00c802d06e941c60e78260a0df018c125807ea0db041c091504d869e4132835c093082e0d3c1ed50698d8e419e3c686e28dfb1e3437e5065817e032c0e1407b81de01ea2c1c7670d6515e6034841703a70e5c2bc85830c7d07460e881d30c7d127e331849f00d2105c1cb506380d2105c1ca506180c603dc03d443187fa10c282fc0ef0356070a82ec0ef20b7018c03d50598206049282bc6550ce1091e32b867080fb018c078824700f94156031824b00f9414e3c6872ca0a3195432e85a8a09f0a4c307504d8126105c1e944a3894618d424f504b8942127c3319048a087024c1a49042a093104c823c069068e0e5a822c06301e601ea821c3ed08220f4a820c413072940fe14c8264a07b0754130503b8f0a1d263c88748a0731e0c81bc7950f2540d622d845d006140ce0ea8295044940c68188b6d09922e7a818c4b3096e2dc2817c3810765) (q (ReplayFast.packedGroup 6 0x5dc1bf8fc082ef01ec8a1409f8cbe19fa03dc27904d2010c01bc1c9059e096c0f886c50dad000e03d9069006e027c80b8f7b200239b4141830d033e072c12f86d921fe42dc351818b1f42061406a81770d5a000c852418ba02e072c0ab8ee305060c34169825f0dae434c104822722760576077804700f1055e0c482f2813f0cec834822f00f641a40ab8f79006e399c17580d7200a067c043827b00be0b4c79f8ddf006a42f436490a9216a062c350869b20ce1b8c7e4807507f60abc86381670846027c808900f07ba0574867c0f7088942f61758ddf035609ec1698209038e3f240ad90bca18f06ac0c490bd9dbe040c863418b806a035c36486a104de062c04e50a589f2027a79fc0ef0dff1bfc82a8fc88dff035c13d81c704de082485a86e30551055e834827b006e01ec16981cb02ae391c13586ff04b5055e0e5827b02ae1bfe36b90d3045e0822365d0d320e1055e12f825b061a09ac7384037a0d2437401b90170d963dea01bd0dd20d201ec0ab8f791bbe00dc36740ff81da029201bc2eb200a067c04382d321c63b7c07f8037038e3f241bfc04f21e5057629690130802403a01bd0e31dbe00dc06e823104f6017c10486c921521a6c83383fb02ba01d40099011067a0dfc85e900a82af41a413d90dd00f60b4c0e590a50dfe37a47d18231029a055c8388f3f1dce1b24864825b04d2433c7eb46ff839609ec16990d504623694186907704be432437f50d5839609ec16990710d92432412f825b061a09a46d28f671ede055c0a68ea51e16433e081909d218f40f4861c13f0cce0bb2852d0a51bd2438c860c15b1dcd42f624a8394a14b0b4c89d81cb04f641c436490c904be0c346d290a3a1c6056c7525079a0f2097a179c0ff0d590bae175863705e541a603d82d31ee63fcc7f28fe9061a0a0c8348e6304d6097436c870320ed41a67b98ff3033e3f94141830d00f60b4c04690dd1baa4514796806521463e5c18d81570dfe3b6c864804d0206097c0e281c900623f0486780ab01da41a2851cf73033e0c340748283219e41e636c870306351aee13c86baa0d300748a44795810a430a3c8c085225d1e3e02f90a48f1b017c85e41d380d2074a3c4c04720b51e0613d90688d130184344449f893e12822bcc34f0af11ab614186ac84b3022412c477f880244123bec08b22191dee04591288eeb0a1c88c476b80c243523b4c407218d1d9e1ff911280eb016c03a420980be0822050c0850141096e044825a82eb021c0ba4179810e05e21c5c06107150e260308388813b021404e43bf81160efa1c3c061070d0e3e030838e871b01841c64177810e05da107c05f041d082e02f820a841b017c106413780ba04da1dec08b07790f0604583c0813f021404f425f8112097a1e1c08b07850976044825c8eaf1e243bd474b8f121d5a38dc7890e351d163c4874a8e571e4439546dd8f221b7235ec7910d791b163c086c48e431e3488547098f1a1c8237dc7090df51bce38486f28dc31c2437047438e8a1d0a39dc7450e751cd63a287348e3f1d1438f47618eea1d823acc7750eb11c763ba871c8e9b1dd43a6468b8f2a1a2a3adc7950eb51d4e3ca87528e0f1c1c3b547338e0e1cca39fc73f0ed11cf63b3873c80271e3c009470b8f1e1c2a361c78f0d8518c63bf86308eef1df4318468b8eee18c2009c68b002541de186819f05060c6a838c05f224d039e073804500f141b620990ee83b319640ec5063812241da820c09120f140f6029906ca06702448384f7d80d241021e9c09307a502ae04680aa843b019c10e43d581260f521ecc09307b1089603382248443019c110421f80ce087a111c06704450986048826084c70244131426581220992369c0912079099e0488266872f01a41cb413d80ca04f20a1c0650285051603281448103018c04040a7811a029a054c08d015105060328140827f019409f417b811e05ea0bfc08f02fd0e660348398873701a41cd439580d20e52363c34f20c51ae607990548707012c82e417380ce40ca05ac29f21c101ee05a807b1fe60cec80281cb1efa021c80b827b215e3b9c8608e7101ae09ac01e818921e901ee05a807b221244dc13e817307063dcc6d28e471ef23d9c118808504d6072c12d84210d8d0e0e1c186b91bbe1b3e0b08f9a8d73021c13e830d0396097c35c82310d9d1ae613e8db50da635b21c1c08704fa3f946ea8f971cc60c3406e8185006a09ac1c1417382e6377c857815b1dbd05ce13e808902e63dcc6d28e4703960374118826b0d7505ce04490af04fa067c18681730396097c36b8781214505ce0448e631db609ac07f818904ba1ae40b950af8356019485751379ef63fa4365d001010e0c3414381cb0d95446e2a88030a213442419d46cb84be1b5c3c086caa14709f4365c6cb00be0b5489d90a2a21302d4860c1ab00ca04f407490c0a1e703a405250c18032029604680a48db701940d5813c80f702d403d833a8da7035c13581850da51b5636a81850306386a36ace5703123aea369c089061a097c36d873f0d461ab4001809c8d8f09f436346cf8dae1e04365805f04fa446a363c0e105511aee369825a8d6b0b548a046ad8112067c186913f02e51a3e07789a48843430436a407b80ca06ac09e801900f50e0e879825c80f7019403d40b5a26e02d47f990171efa401479f8383029e) (ReplayFast.packedGroup 6 0xc01a8dd501b20a04736807d1bc639741158ee69bc700d486e8e6c8d3f00d40018337218a39b201fc03f1bc61a7c0b08f668d3f378c01f80350d3e00d401f8de302c2107c7d145538aa6446a34fc2810466058434f458d8b0e163431f4de982b6058475d441f8466107a03dc3370502405c860403f806a0a0402f8089000601ec01f8da51b6a065436a8de901f239b40b2814f052237f46cd8103036604f409f8dff05a612546fa840b20ce42a4838876b044e380431182be9bd3065414081cb00be02246fd8e711bd2053c6cd8103036604fc6ff847f080214a435387210d56432435f873d04be146c0b781bc9ce306540e5805f02ba10046ff46d59b6a05646c2403f800603c401a8789007d107e140841e807f00fc7b381591d4900fe03e80f10502269436a868f007e3b440ac8f908d1f386c0ac8e5680f700d414081cb000639c4347807b1b4a0cdc736407b80f63a940a5815f1e163e1c296905e9ce3000c01a8281039639c4347d0c50d1e3692736c281039639b2347c3370d1e37a2738c003006a072c02f8dd51ce236946ff8337034210040ae8de89ce3000c01a828100fa39c475280379ede08ac01b8f789ce3000c01a807b80fa39e419b82811dce3ffc7b98e7100f63f5a7b9c1cb04563e8273cc0f51349375607a82811bf63be403e8fdd045600dc73c8383008a406a01ac0351baa378c0b08f969db70d4c1a8863e9cc71c5c1c34035800603c43c4803482bb0224141830d21b5055e0788788806b3b6c01a81591f2d00d6001807d1f823b6c7b981c9006a398c0ab815ca0370fc40535019866e39c280bc233083d404e2098396a023115c23b500f9cae00dc7c8500ba01603540718e78a017395c06c8fb2a00f089c8805005849a01e2736ce6d1bd1400675d80d51c353b9e20f8ee71ce200dc7eb441f8396107a7ffc22b1da1107e18682d5083e097a7fec5f50cfd3fce20d83969dbf1e2476f4fe5804a04f27e7c0eb21713f2603281b3019d3ede32f86829f6b1a7439984329f4339740ab8ed09ef717fc33f4f79a1ba391a79cc6130bc93cde2f685cc8d1f0c3412f86d90e061a3a771c2d520e139ee03291349cdb0c340cf82d520f1378e19c80028d1f41dc16990af2271057619b8ff2807b0cfc1c34037807a00da04ec5ef019d00d607889a48007000c01a8fe91ef6400402f8281010e02746f1913b02c2059c0a8815b1f42407c79c8ee3035a438c85781031cda0b4c09f80d320e2408424a90a90342057480d409d9fd23cdc7f4809d01a21a3c7d081590f123b8a347c0d120020a0486e868e813b3fa4800828121ba39b404e8e7b1f4102767f48281013a417279fc7070da102d60d9806501693cde113822b1f9e3cb6024807e9cfb15ac1cb4e7b830a027401f906f1f9d1e5609f802d07291a3e73680d9203a44c480c8041218a416c77180491f9e00de1368036813b011c0248ee31f9e01ee0c4803e806b000c04e805f04f601ec7bc8087045e1a3c6ef80dd02c2059c0a8815b1f36404479b8edf035a438c85781031cce0b4c17382df027e00d42498495202618fc80581a10816419c39090a90d2a082403a81c707463f2480380530aca11d437fc18b06f11a3e1178f79010e09ec02f868f1f3603840ca815902ca053c76f90111e6e040c0d9813f027a125416990132016102c83390a90412071c86b8fc88d1f1a3c73380ef045e1e5479b86ff01de0b4c73ac6db1b8f006482d47958296431476f46bb868e0e52351c2e705be18fa318c5470b9d035e865838c80f702740e5807b04d6035c044822f0d7501ee04e86311c8e08bc351807b02c243746d246a381d2438c752815b134a3692318c089013a09ec02f80030d4603840ca8795045e05940a781591cf638cc70d81b3020604f409f82d3092a39f483886311ce91e56351809d000643740b0819501c2022413d805f045e05940a781591bfa366c6c281b3020604f409f82d3092a37fc83886311be900fe136803e8e77184c2d5409d9ee602747f246e5805e0dda36bc7210d5e1a5438b86d680f701ec7b346d780ea001c1c346c58e42443a356c29f0c1d1a8e04e822f00f7027413c800300f6037434f833500051a7e044815b1d76017c0b381511f6a3c6c0d98103027a04fc16984951f6e41c47d581a10c6342a40ae434b83a208020f8c41b208d01ee04e81cb011207c403d8e5704d6035c35d407b8696034406b8d6d20aa397403d90c51c350d2e0e58089069635b413586ba883f1b2c36b434b81de41540e5808902d61aec1358e5c83e307c402690e321ce36d20f8c1f121ba36d20f8d0dd1b0a01ec1bf8dc682bb102c833409d813a05740f842f38ace0de20bbc73b0c61057611a90d71f8102760ae8f97013a05846ea409d82ba3e5c07090dd1cc60614135827901121e5400286ba807f00fc0e4809d21e2096a0b5c08904d20bca0aec279000605dc731826b01ae05ac0f8822701de057476d8189007a027434f90d904b607247e0825d809201e20b5ce6301ae09ac13c816b1db6062401e879482d7398c8628dd506963f0402981ad006a016c06b826b04f2022415487950dce1b9437186990d42432403a80a104ba059c0a8816b1ffe3cb4390810320b204fc20f84d11ffa03dc0e1434b81ae09ac04482f383921aea0f8c23b1ba9062e1a6834b0c7d05de86e8dd50476))) (q (q (ReplayFast.packedGroup 6 0x244222837509ce1edc448887b10d6026c2128e691ce6095c1ae90da89cf13f427347ab81260234014801720be031405b8093011a168480f44e78a0a1ef2241c4831072139c41b906109fa20ca273c4f51071120e80e88491fca031406080930052023c3d5902102de43d441a910909ae19c432b8655073a212c28b84e71f12120c7c1510990661eac0b780b7004a005c047812520b604746ba81511d0143d626a8658a043024c04784ef106d407680e87ab204214144195021a0c213ec41b501da1ea418480e84fb2041441622b865f094143d680e850509f6393c44550f1a06e19e2877c093012218c40468029002e417a873c5d30d09389671282d91c79436e44b86311125435631985cea18f0ddc23e505f86f20fda728ce3f1ca20c3482f50c18e9a1bc2834d069030606247134f0189a222a20a3c0930122023c78086310f86095c7818e9d028e3d7a780c7a9002e009c04782010f7e07b474c8f5b028e3c0285ecead030a383282fc08d011e417c72850ab831a3bfa852c093011a428e21d83f4a0f314ec2ad506f8f7622ac12b8e3e9c9f024c04784ee9c7f024471f8e4f030a06247584e4f9c7e02340488e110306393a830c093011e418240cd06f023a046c40c506f8f52047c3db50699d02381c0c28e82a0c31164278505fa0b20b6c7408eff031a38922bbc5770c7d4166046808f1eba3a6c0c68e3c9fcb03047f2500b84ae0c542dd8f618ec21be271fc08d0122023c71f8f5f031a3a72459c8b3063220da79bc09301223cda728c08d011e3906720900b1d6a06247284e419c823d82810c2fb1035407e22483f4a03b0bec3d4501b8126023c87b5019812602341fa50178bda189a807c2fb1025390674f818d1c81402e0c181851c2939660c48e58a00f0a540ea821e847b0a3c0e6823d043d401650b8a0706ba27fa245c6290c5a122a800c1db03ba18fa7ffc08904f2419a7eec1cd047e087a7ebc409068615b41c74fc1825a0f6a7dcc08b080e1c827d9c287034e1c4a7d5c5270a3d3e8e32586789f4306b40674f9b88360e6a7cbc28d20653e4629d855e9f0f0f8c1ef8e169eff18647bcc6930f153dce70f81531c0d3dbe20d867e9ecf03dc0748e1c9e970ec41d68f4a9e83024414b80ce9e17199431f442184f20aa421090f884b709e40e4826904b53c1606680bf043e006c03c4ee78c2a0aba6fac1af0216051240fc417103d231e1478241057d22d62238532912b14e42ad483d8ae21f063a98746825b117c2764127825a0064093437b8f8220f446385050a0222d444a84d706f522e622c8476910b135c76f481f869e0e5a1bdc37b1dce18d423b8884900b11dc31a867086f70dec40246df8ab21d143af437b9e0a37d44428359022e0dac45c881f010a02240f682750dbe1bbc3a282d10c5e157a1b9c373003a0dea782cf051109196632c86709e0b11e431a8ee7907a19c44634edf88b211e2768c6430cd93aee1e6807a9d4b116423e4e0188b237fe1b5847c9b6b199c25248c98cce0bba462c45708f522a622b8478907b20f4442c8950a0a1f0243ac3cd09e120f6442883d1192190c43a84cf0cd922163e08507110a37fc45484590116021404487850dba1d74402827503c238041e688c51b6a16fc45c85371cf30dac2b44e71820a05ea736c43b0a6939762eb85bc9caf151c2e44e47879a13aa6fec45909d53756220853290b717dc067483d9baa22d441e868310b60cd4299485b8f82216c6ea88b50876141c442485b90b637fc4548de31beb37d44424de3879a13bc6f184ea90b737f442d86351c0313ac4548dff89f61f0242dc8c501160224341867f0ba616f43b186fb10b537f641e86830cfe106414f860a9beb141c3e04de986b20fc26f1c6350d06377e0d880349bab14043e0485b810e022418b831310b536d604580891b3536963c3875e907b19544638661107a0bec40f4d9b8a7616fa4d2c05f0e2a433485487130016082a388c08b08121c8236ac08d01d2033a367c01903f11a862b8869f8eb21dda053c051014d0c8618683208d1f0f5c1ed834907f1107e347819d083d1a3e3478f05034a3dfa347c1a3033e069c78744e7806a3c3a20fc1a1033e3d0218dc6a10e2106ee1c4912b00e9055e2a685c881b309f483387050635035e08586da816b06bc085817a814303c4025900480f7117c275406f820a01060d4817a807f036402083e9014100d60bd817d022613aa001c003006a00fc6ef83390d9d011615f80cd088d00fe07883391f36056476f4037810e017c143819f215500d60018035007e0344057803700de01c406d80df01a601147b38fb31cae02346f48151083e3c6c7d18103052202d47e481b31f72104c09e813f1f560b4c23f856d01ae41c2022c0452146391a022c07b21c6107c80c4037807e034401b80451b4a3d9c06a89a51c8d011601b803f015e02b406880350006055c022868f1b6a39b40dd8291029e401c6cd8103036604f409f8dff05a611fc83886cd0e7a139c28d468f807e03443c4404585021b5403e80d10102416c113804520021a3c06a900e82af00dc01f80030d3e055c6da80e31bf51a7e80580d1134a1b5201bc0370d3e43146d2469f8d3e00de01a8281000637546d28ea500fa00da6eac03f01a200d40018dd5066e0a04736807d20c2011404082271dcd37560018337007e) (ReplayFast.packedGroup 6 0x210e1268080907309ec3c746898d12082a41bc1c7106b0a241054833809601fa386c70d0e4920b62c28fdc902f0d241e948138cc21a02406c1d70439202627481788203067408081368fff006c09147fd817202dc1a4805500611be6140820e8c570dc40298568877719241dd87ad16c518a60e087fe87771ff47db83170c8a191c324862b0c8218a424e8801025a05a418886f90ec20eea403c4190b860d5c1ea449d813e3edc2688f010a62441429790af05be115c24e84772092161c31f4801900213dc27d896a9003330428289868ffb1914323864119fe1ff467586830cfe0c5c2e985f917ee34144008459196a14144bc48018c5618a427684eb02d20ee41888f610b711ff632386290c8218ac32486450ff91a3e34783f48ffb33fc5d383270d02174c2fc8d0517ee25e4541816f20150eee1dd8ba719fe0c9c34085d30bf234142dd8a8304ae2fda1ddcfb7013e174c14f87fd0f5a0cac5e388451086180c2fc80cf179a07042dc83bb17121ffe21e85328ffb3edc193809f0ba62f1c5d785f900f62f341dc85b88f6b1ed408d811f12c91ed6485811d16091e9e3fe87a7023e1ed23fec11d0236205a3fdc065027e009406747f980ce087c01380ce8be717cc3dfc65d0cfd1eee22b87b98cce18fa3d8c53b0ab11eb633083270d051eae22f84eb103e12923d2c35d0ab11e8622c852d09da01bc76f4657835a3d02287c3cd07ed120e333849c888b175c29d86df0b7110962ea85410b71095602880aa84a7155c2d541478546186204cc7450ee1020e041809910c6403c4164099810620b44008099028e094c2d382fd0fa9094e129885d0ff2031406180b70126024443084250faa0afc12a82a7040e3fa43188fe110be182c2da8fee884b218442b80c5016e0234048884d089210a416c8fe71cca09ac1368feb04923f0a12ac85910c21fe406180b7002e009c3ea82bf03fa0a9c0f482071f79094e42b87f9018a030c05b8017004e167c2cd85970faa213443082bf089221640fe82a703d210a47e841478106026442b8801105a3f9406280b70052005c129885303b2214442687ab109e0dd4222814684a7020c04c8857105a3f9406080b7002e094c83088550386416c284883684a7020c3d6882d10021fe47f28025002e2144095808d0122094c12a8e851c0e3a1c16a826b1d160cdc74442558242204a129c08d011e41a428740998f5a026426b850510a1026687a8853100220b47f280c50186030433886570caa1ffc42e86110662219442f85df026a3d0c16a8f2e8107120c04182531002026421286710ffe095440444258f4a135c28287fa84ab16cc7f280c50186030432b8655100e1844198880d0bbe0c647a182d91fe9026640090f51fca030c060809101321ee421287c304ae1e84338865506621f2c18c82548f4302dc01280170122135c092905b026a3a1c0ad8d94884b43d43dc80b7012600a40128017012218c43ff87bf0ce2135c3db81250f62416c1bc813506be3a340ad8d968133200487a8fe501860304047842509c205bc04c86710caa1ffc19888330f42095c451851711951e86048808f1ee20b547bb4099811e0234712809b004a005c04884d7024a143c296883301324064443887d04ae04d47814099816e005c82d80930052024404785b30c6243bc001837910fa04d404c4425a1ea1e8421282570f761ffc33884d721de1ff23ffc093012243523fecfe5011a009400b81251c9e2274445887f0136047409a8e068f7722ac8308505112d1e8672783171166139e32a8682884b20047f280c30182024412a83310caa393c33884d70a0a222a12acfe305b23cca129d01d04a613ec3e442539c9e22ba041d01d010622dc129906109ea22ba129d01d010622dc27e889a828f10941ad8ff905b23d22041c147010620042418fe504a641840ec84e70f71094e12987bd09fa1eda129c0831002120c7f280c50186030405b8025002e09540e181250a1e39440b78331114a094c445886f1e6e06dc08e88ad089210a475e44e7811e20d444e425590023f940468029002e406c3fe888910da1eac43e809b06b60dd471782d91cc1051e049808f09de020c2418fe5018202dc0498029004a005c0488255028e22943dd889d11560764318888b038604944378379114e06dc08e835f1d6d051e4008093011e024400180c1016e009400b84e909ce070c092850f028e1e92287c08f011a389482c82d921563a02273c0c1016e005c04781d9113e1ee40e1905b036e20e416c8f5c84ab030405b8091011e16cc129825503b21ff444f87b90386095c0b781b71ebd095640080c1016e009400b808f04aa1e940b781c3024a416c41c82d920b1095612b80c1016e009400b81c3024a38fc27a87bc84a7030405b8025002e1ffc44e81d903860494837416d884e185a04cc08d011e025c43f886709d2363c78683ad1e0d025e04b8e3507be38ba04bc3e307ca3d22041c47f018a030427384831fca02dc0148017011e0e5482d81c3106e04d441c80830f7a14243dd40838342024c0468083012205bc0b687ff0f42229428781b71e2a389c78d8f1904a6095404b8099068642c241cceff02c2363a41bc1351e3e05846d0483582de20ce78782d91ee920060618027043a167c11244e7a0c2139c40084fd0ff5139e3d580c5016e024c0468029002e)) (q (ReplayFast.packedGroup 6 0x46662a085d50b75465e3248647155946568ca8b2d0a122c7a8cac5110a162c428c9c31706754646151833aa31f13fc27a8aeea31b12ec2678c2ea31713fc27a8b809fcb3f941fb518985f2211a8c3c36b230b0d241ea518385f22eea43ec5d710f946062ec844aa2ff113423b517d8a2e21f28bdc5d90c2d40ae213902aa2f32eac27c8b8283a307440fc5177870222b28bac50109fe255a8b9c34907b1450e28091429667243c2808b32992b3254283899085670acc1274ce78a16339a8b8c501122945be0f681eb137145b631782d0a2d719942a7863ea2d303ac3135167a2ca345c27d8994a2cb13d42808988a2c72bc427c8b208dbf14ec36f906e8e8b18e431a8744a2c32c8c27a8b2ea2bf457c48484fb1641457e27a8501120d33c681d866c8e8b086c2c946ef8a2e33c22afc6ef0e8a0b448aa855ea2bb0be45c5515b85f62e0a8acd0e307f1455e2648ad4a2ab0d6408b847ca2a72cdc2808912a2a345444ad84ff1329454628385011931324664884ff0a02254a648cc910a0e263264dd1511936141c4cb515189fe14044ae514f85aa1d7c3a58570a29b453457885071211453627f85011201452e57985071215452622c80571977014c23e4b0189f62c024b1ccbb09ea13ec4b14cbb997614044b05145998613d466744bd897a41ba89dc4f51601429e83790a7227544fe282913ea28713d44c2513f89ee13f44bf513b8bbe192c33b513989ee13f459051378912388289ac65b05d944be04d8912a25713f449051298f161d642b751278a82177c799511b8a02333a88cc501160533462808cd0a22f1d74837511384260baa887c66505e1120e22f8482a21b13f4484510b8572189a884c43b0a65441604a83f8a1f310ec29750db8caa19fa638c50718e143562838aeaa177140c4a950ab8a062402841c04f0155417e017801d20bd41be2a085df0b7141a620c80cea0c718d4276505f86ae0d242b485a303f141661ba856898df4164637894b09fe258a637c5010a0e31ba82cc50309fa14144a8503992da141c63c5021a1820b42761c41d0a5d3aae7558ec3030a388a3abc4110ead407620883d4986b12b42618c34a0330d3c20b83d4a01f0fb4208847708b611641ed4ff58cbe18fa7f7c4110a5d3fae25e84249fd30c0455e4fe786022ada7f2c3db08220fe2742c0930062048c7424ce78a22339a7f1c06f0a613f8606683da9fa300b400e81289f8714bc20e86168b83150432585c09f67176484c4181835e06027d5c0f708913ea63ae8fa78ede185a7d1c64b0bb219da66fccdf0bb233627bbc5d70bbe316a7bac1352105336e2eb85df19b53dc62eb85df168d3da625984c918393d96231863e85ff0bfc5584f5f8a2e33ca7a1c463027236d279bc4370eaf106431345c18eae170266ec5d519b93cce1c0856e8b8315042ef85c09e5f1d7c2df4f1b9da219b43238b1e93fb27f46304f0f8bb23c361c08ef69e0f175c84c47618ec21e6c33c47578eae1d7a6d2c5d91f4512fe3178314897b369484744a9897a12fc2548c3882bb067c0ae48ad8c9622b2781c0e51dcd3bfe02f8fb2901310047d5432185060c823c4c0f30f111e0606e87808eff06844044259850609623bec0e30efd1dee204877c8ed710143bd4285850a1daa3b4c0610ed137ee1fe8dfa9d2706ac09f449d8cbe1272463c0f1118d1b0e2bd86c2852f0a5c81946d3852a1b4a745c59d072d3a261eb83d508b23a161a4847c9d0715b43444e7383da09d2734c327102539960f488949cc307341104e5981ba1a2272ac63d05e1394607680a890cb106414c85c70c151a2643286889c93071c11582088df3072c37c4e3f80a604aa71ac4f70a0a140c4a74cff99fe39647b44c5f8ca2191c3268d5682bf057c6b94c5993fa445c62f49fd8bb2175c62c436186c20d7c4fe4e2f838e0a1c1044e2788b213b2712c643207219da6ffc3471ef937ee1a083df077937962bf8ff29b6f07548314da381de02026c8c5510796172247acd911b46239c0f588f49b47079c0f4890a9b23233446f81ed119d18260e682248c0f181c0668608907b14e444a85d910791b0e31986390486075c147821e83e7071c10481f30d861b226c7c051014935be6c481511d25358e025905a9ac303c442148358ada20d2451c1c71145341687c90ff1ffd33fe0c681831c912fde063801f02f52a0e31c847c9197115c23e48b79b6236dc1cf8db291670e7c6ce48af838e0822456c5d90add22ae0e5878e914f0a0485d48a3845220e244fcdfb07ca35ba44ecfa7074e3ea244dc5b10b5e15142b448978a721562179c023002a0bca444c8891eca062472a4889831a060c722488788ae37fa43ec6430ced21be1e685c890db21b46bb8d5f030a35d2436c86d1ac606246d1486d831a060c6b0486b83da1582432c011000a06ea385c2331b891a5e1b1870b0d2d212e425885090bf01a442f8861874e0eb4774485f80d2018c42ecd83073e3602428c06500c6214242cc6950e1e0e1a42bc229045a379242ac1551b212146359885102b2214e0a78d7290a301943598063109f36440a58d76824b007c00a81248d6705840ad81511d0504de10786b3026d212e06380b903852126198833a8fa71f4c17c82fd0f9d1f4e3e98303101d21160338845047608e47de484580ce018c6e782351b7905de32881772115) (ReplayFast.packedGroup 6 0xdda941c6e905510d361a68376a503159c931527fa0024102883d107055149f6324864716d949ee05d80cb088d46162089184a4f30e9c747527782f649be00c926e86230b14188485382c2214c90d8d74a4eb05644294e819d0205346ba4853836a1acc429527385c60cea84fc1b51ac603cc299442184fe427c5d241c9839209a421052719c2638340b58e10a4df00b41bb526d923e13e448c50a1811209e413490a0a043408443542d785b20b5a935c0f30101486e085921a9b8f050c0a080bb1b8d49a620b834f0739499e00680110f1d19de20785e88a2b176c28a8676a4cb040c0a04fef8366050a22acfef09d5004e22a8012885f0ff4217526380ae0802930c63909d9497e213835d0133185c04c8558a4bb33c42b0525b842e0baa34fc69f0add49661fc8449078e0fda92bc7570bde17228dfc401034e46fa929c3250675425618b820505d91dde3ac879a889b23742268995060e2422271d0951fd5113622685a51319113622685a7132511362cf898f0bb21134151861924a623ca226c59f131e14e432592570f363e8c6d28317067624cc479890906320b0c0f689210eee20f432d844d09c608148f2897f008213b292bc5d90a721d343ac86930ab222b430b839f127d49561e884eaa4a71dbc3a4889503da2422928cda521a22252927c66b0b5d396613d8e58a25b039489646a980b61aa2926c585208d492e0778534a493024414a80cea48f10141a1838683bb099413081dd0b9149162a385caa483037403a484b909648f600f801502453fc6033806505d50b5e16b8ff0891f0b6424752379ce213b28c4c6f7061d44fe8c48828a19718ec31982f09faf0b0c3454f038f8215ca5e6ca830ad120f6325883c974b09fc7814321833e0c824b1d13f12c506660818e9281b3066406c485b85aa38ba420c56d1fae432c106483fa47a216c5d28b87087a10d4420883f2466139a5d2cba5093a491a5d2cba50c3e49025d2d2410ba62f345d2841d248a2f3c91b84d7248f140c5ca52458c2e3de4921c647097619b2920d0db10b5181632e86050d0148de91b8530a47f01541ba523da46e14ca91dc0f721c148de91b83350d0548e60e09232a46f195442dd0e9179d17d62fa885aa46b0f14275523386560ca40675231860e0c244e6522f8192032c306522d8b961b4c2c9522b811a024c1fb5229903e404c1f8518f827212827b2d1f71ec9458e8c79162a43f13dc281887ea42b18ec31982eea3b7190c8ed458f8b1e18fa8f1c21f05d541662a5905888c3199c2304c5f98be478a801c5f1243e189a7e5c25704e139be02981f8999f0da422d847c993317ac2e54c799932333c27f8c78993313f42818c989cd7024c90a4e5f9cbe400c737826d1fa5397e72f826904de39aa72fce5f04d63f2a913d1f70f7148965698b4b16a2293c2a082570b7d488e14682648f73117c3dc5221a0be0f5290fc28d0526172a90ec28d04c1486e0d7813ea4330bf41818aba9adf35bc0ad814b1b3d485e0d7810b02791b3e01586cea42b0d24018521386921d5c1e951c3860e470a908c3d90a920d242b45059803600bc82c445188a2113c5ce520fa40229321aac35507a5483623e8f010c6a18f422e9035039a482e17882ed036604fa8edcc5f23b5482614d821e98130a7c3084aa398122a8a861d0c305d5481e33291f70c7d4636266918ca40b0bc4901c10f0c7d48065688257169d30266ad825718113d963338f64a3ff173c2f88260a3ef0b1c8fb51fda3f2189a8fdc497092618fa8fcc0bd017e18428fbc2c9006147d614e821ea357131c2668c20a03f407c8d58cce88c7199c23182c90c7d47ce2298517211547c631e82eca3df467c33651eda0b6093a260c427205d12d626084b4a3d719a431f51e9827636d28f3c65b23c9041e08381090c7d479616482ec82bb072c0ae51e38c8a340a8f0c46507a9477e2eb844a996f2c6c25b8ae4996732dc26284af187130d661a8c27096e32ca65bccb7097230aa7a4cf491b2e0e9c7a24b6985f62da28eec6430c8e342a5eac6430c922f528edc64b1a0147661dc85bea3af0d1c1cc51d58a7616e27bfc5d71efe3b428e9c0731b953cce2ea8f329f4f1d247d351d189b614c28e7c43d086a033a8e6c301060e2aca8e5c11708f13e460f690211f2145fe1ac917ea3932c4c25b8adca38f0d9423e51c5805e07f28e1c30913bd47060f4903aa37f09f407290a0a1e32d5417d8bd49a0b09e4682503b8cda40ec83c476da1e21db28dec53b089e1a2c3a386eb1f2211ac16851bb8a2e31fa8dcca0b09f2288a8dbc2f9172d46d638f874ea36739944e54ceb8a1614446754a818a162a023b0c761236314ec2dd4cc189fa13d4660513b89fa44ea8d7c0990c39132e1038570896b132c25a8c1ca35b13142578c2ea357132c61551a985321a128d3c10f028142561dc9094a34b0a9c30c446188c218fa6f4c3b91bd1468e3b68616a3431d4c3b6517ba2f63de484750af803600bc1ba4f0b8a8a3c2a825c54b03ea15a280fc4c1098a31327b4c2a704e1345e17d89ea99ef42bc82544ad89fa13dc68b44ab811a024c05b80c5203d12a625584a91ed24682255ccf7095a12aa67bccaf199e12dc61044ad895a130c61744ab989a12ac67b51a1996e12c4615519f8c8619243228bcaa33b04fc17544b389662b628cdc41921b5)))) (q (q (q (ReplayFast.packedGroup 6 0x381c6fa8e088e5f3be470980e5046e00e403a869d0e661a6c37486950e1e0fec888856b256a388c20c8e211c36022c923847f0912381c94c921b05c6382470a819f0e5d4ad6709823701ca09fc78b8615200e0ab41348e10a2230fec07291111c36106471186150a27144c21952b3828a381a958c40b1c414abe0248e23053a1604122821f003601fa024ce8b0092384a89bc1a51c413a2e1268da2809303bc024904500f2231470e404981de358c70b91370092383441b8e0f048a020241bc2291d1615b438a90a9106d4ab66b08e12a26f11fc89b8e0701de06ac09f8019208a01e470e88c5049a384a82ec343080a491c1c480371c4615b470782451b4500de23f905d226e381c0d580ef027e486c0a187fb003238241698293053e0a6414e904500f2384c70a8e111c1e387411380e5039600da82ec47f019638842448e07027e006482e522b81de39ec89b8e06a43f037c03a4ef9874e0e7c6af83831c2d23164628ef91abd46ae2e38db68a270e9c2068767071a1b142898e20a30b0cdc896c14f1c1544561a08e4b1c2d22ae04488aaa17b066c7105027845208c47068d5f203e1ae470e501f9eb6435c6af4f5b81ca0a2411883a70d2d1e3e1f69184852f09ec3c788a30396383414b8e109e4b069c7104c1582a2381a362c00d04fe185407283ff00c21abc362873318293c5e7098ef984fe039411383a70d2e383c30a83ff047e383401c80750d3a1ccc8968c1589fe10ca462c27f0c2a089c07282450496383c706856d106e434c37382ae80fb01f41158e0c8db70a2c2018395072e11fc24a856b1c42387c33a81a70bce202439e8764872703bc040905b002e006400e86db0356125470f88c51c42126423f80691e2e0e4c0678ef9072d0e4e70b839308260fcc1f28e1d0756305278bc1ab092a387c710849908fe01a420b881f019e3be62cf8e2d0a463be433a8e1505be074a77cc51f034e0c8c70a4e8b8ada0cfc206838e8afb11fc7458e210892103c33a81a7222915de2be85769c073ff40674df39c0637cc1d390269c070e7c1d18e029c5b407c26791aa990f13ec6434db9933e13ec690485590aa36e40a88f1c90ab059c42a4e299c5209b41348e2c9c5338a41358f249acb359476e8e1104de3b1a6b2cddd1aca384c06e92709d5b126c31f48c9a3ee2322750cea111de047c4734ea18236047451f4e9d82c2054478b4e4d9f0e3bb21f2ce4d1df20f9470e4e4d87d20f7c70d472f84fa1aa2217c3df085e16d43978723077d04ae02a812a885f0f7c2174e4b809601e267fc967023e2432639cab114b207b45d94c1189fa140446b48a5822205ea427c84f1822141c49f484f8a0213fc49b46b38d6649d442748918672214243dc3390a651ef6282850718e51ede67f8ea08f671ecc28285070a0221ec85288908f671edc28184fd0f6642943de47e78fce450c3f1488186d648aa43fc8a5110213d443f48a589f213fc45241c981ca0722445d21f111613e443d4ddd84da09ac7644dbfa17a3a626b4ce4b1eb606247564d6783123932444c8891d392a0e5418d659ace35941348d689acf09ac1368dc097e3024c04885ce8fab1f9c3e682570fa92a0e6b38dbf04de3772499c36b150639e2497cbf1126613f44974bf18a0214145f852ab88ca13aa678ccf10f6126564b684fd13292fbe28084fd12c924c649884fb09ee24ba498c9310a0a2fba5fdd2ab17f6140449852ab89f613d44994d199316140468c52a987f20fd41ac83b90889450e04880930c61344e8a1899109f6344a953d0070d86172a952c5930d8e1722951c4190d594a86102824e85ff0c1417f516f93a62cbc0f48a44951b45bc54681e7144d4a7e0f48a3ea15b42b42ac444d889a265a94ec5f5013d4a6e4b6811f12254a6609e802b044910860728420a52f199417a52958586095c18a52938a9a172a265c653099520362c9880d05ba18fa948c1e920f1203614d880ca51f041c018528d85da0bc40d992050f7604fa7eccdc907523f62372c01b0dc94a2e02680aaa51317e4734528781de070a942c36b08ed3d967b28030a35f46bc2b0435588be0d52386c05b0e192b2e5238acb04ae2d12386c05d00c236621b1c341077e1c341b151f19e02134484fc05508ed3d8e18c82c5061d32662a68c988213041408484ec88971764325844a9d7f17ac0ab4eb981220a6491d4e3d831a060c71e4e838c6a47c234bc40d1d05034e01d834107ca1a5c06980749d6f1a0c3034eaf8532098a754c41307353a9e91986829ca714bc07b85309c87390c0c481831ca5390e721818d1ec53a7674e8e189d373a6c7074ea3848249ca750ce1f1d4e061475f4e9f9d42061475b4e9d9d7206147514e9b9d3606147574a5b9d3a2acc0f38a5a9d3b07ac0f48a389b0b230440581ed1055214e0a7816102ca367a360c02b20811afe015812287cf189429a40d5836a035423a8530837b400413040d582b203540da853281ab427c78080d502d2214a06acf011bfe427c06a81611b05035606a818f0a46427c78086bf032a06f4360872302c2389c6c59043081636141a184e907ce0ef2740c45d027d35d62c0821e8d7f37fc06a80850a4635d4751805b1d52066c20581bd0d7e1c8474092851d3e0a1c1418e9b0da63a72942c06503663fbc09f82e305be0b9c1918025003200b490291cf0ac6) (ReplayFast.packedGroup 6 0xa4c87040e3866e0e42058ce210b72357c3ca8e1d01be14a470c82411c1e064c06580bb0802415482d8e0d003a0e5c2b580b111464ab2058c7951c3a037c2948e190482383c065808b010e02c470d8e09069e06bc0d88e071c2a002423f839481bf037c07186b08a53090470787751c0e06cc70a82870f2a38740d58e0b01c637946af83a707fe37ec2b685291c4537ee11986888a531e5470e87751c0e06ac70580e307fe06bc704808703260904707805f0366385414387210e5a38842948de51abe0e9c21683dd20a6184c355873d019603242b5860f0ce6139c28e85af09c213a41138e1b0d52205c01d8e169bcb0904707805f0f2a38743ba8e070356382c07183ff035e3824043819303663854143871321a6433405d8de520b60b4c0258dc71c2e11fc01ec39f007937961208e0f017641540408e0d044e38ba3bac7752259232e0248d5e8eeb1e5470e83ff0482383c01b81a9035a357c7048e211c2a037c244877490cb098470847958b72357c01b8e0b0482383c4328e1304f603843ca48658176032412691008f2b16e46af86b91c1a00dc70582411c1e053c70381b3035e1e5470a8e091c42434c0438eff0e13102c3848e188f2b090470781b31c2a0b547244709881e101c2c1ce231c360d3c6f242418482382c01b81ab041d09062c181b502c2357c120814f1c0e06cc19d4701819602ec22446db81c20374358ce0b006e357a32bce17209238622c1c5830cae357a2c1c5830cae083e1078e068caf02ec04045e782ca382a2dcc1611c1606ac60a458383560e422bec2430675146e02b856703fd1436382831e89cb01e46af443188360e720a2c1b302890ff607a8e7a877b13a41a2c1750a0e0ef2080c227053a0914121823f0b02357c7098e0d0072040470c83a7243e1a5486c834501960e4e397839182c2382a1a2ce13053a182c2d9825b0da63842080c0390b02107420d90470202385c2d983ad243e1a5486c870904b638444328e1b07ca0ff41a083be82030a7420d860a809344b401bc1011c32012401b8e14820303bc0808e0f048a4aec00e8078820303bc0808e231bca04de00e905a8203368c1a28e15049a384c16a81370202381a09bc0ef20aa38346d18227068a385442d90d30dce09347098ba51c3a104c366873d03561e5482d801d0af900de9578e0f006e368a024c0491c460e447078da3049609347068e13026e10546fa8e1c872303bc1c8824500f10e46122801b0536087c2c285811c3201247114345872204da155c397068e385a080c101041f05446af4101834603bc82a905b01023884706801d041e1c04080420f844e434c71782451c1d040613e831f0cea02b66f28e22806f03bc82a8e0d044e216c86986e70da21c5c366873d0e06160c36490c9049a384c16a82870092388c01b8e1101220a6405680cb035206ac91581011c1102b614c809101de018c75c8e1d1bea033a01bc0491c4603bc82a8e0d04d2096c15582a90b66184c05680af01ca0c7c01b8e1d0ce6105422486070c2e148c710856b0ede146c1c7875d09ca0d142dc413781de018c0d681371c320124711829f019e005c82d413780c603bc32b8e1120aa38346d1824d1c260a040e38227040a06b409b82090d92432412d85b30d9a1cf41078e230b6a386c40f859f20ba0e0c363906b08be138423f881f0ad60d3c71183931196381c710849f034a137c291851a87230e4470782450b0a3c121c8c41708260fec03180ef035a083c71183911d16384a1c8c28901de415470681c7040a017c70d808b1c42387411780e50c2a0e0c70b8f87026e082436486d121a61c8c39987131bf61434218420f853e379420d8029019d04de16980ef1c1e0b6473a8e0680bb388c30a840301ca15ac13b80cd08fe0e44703805d0346002470782951c223ffc39f85e7001f19d471040098346017416d80090e261ac4869800f041d0026004800b026d0e461c886da907302240e588a310723834113823104ba357a4d9c269046e26ca961ce0725830b8c70a5203821a480a95fc13d1c0d4ace23f84892565035e0d281a10336381c70480d71c1504060808e06a0a7100482952bd8b66098a95dc5851e0a0e5a078c06301e2033a95cc0572267159c89952b78a52388294cc61f01f50a0e04482830e2544462d99270a0bb388c6bac40f1c41358e11d86c31c251df63be851f1c411df6071806107fa022c6b08e130d5a1df485e87128efb0ff41a190cd071215ac923847f01c6018404586ad1c42066c29484890e421aac703872d0e7a1df482e921b0c26185405e80bf1c12388c30784e90ce6147228fc08b073e385c0508e130d5a3be470580e307fe01840cd90670e4242a428f88c5817e358a356c27704f209ec13f8e111c1e388c0ea82451ae9147e77c8e0b0a52066c045839f1c2e0284709804b01c60ffc03086e300fe435c1138245118a38347078e23038e216c13d8839055e3854355856b0702184c356873d0ce6147a6fac229038e09ec1ff806101ca02fc20c8e211c36022c6fa8e0b033614a4390872d20ba0e7c6b18e16a0bb0ffc2168d631f0d37d604583ff00c23be482e8715219a42a43898209034a06841698e0701ae3822397cef900c2384c0728237007201d434a870f216a1cbc707827b038e3d6c1048e2305a610647108e1b1f72491c0d281a108fe)) (q (ReplayFast.packedGroup 6 0xd16058810d021e02bc70a81fd05ce386c0ae856b0b1a06e470c42e78b86037431f41fd82ba01f40578e15021e04342bb8c088373036c012801f016201f406780d1015e38541458e0f021638241408405033f388404381a102eb1e34169833082bb036c012801f016201f406780d1015e38541458e0f00be042c7048087021e0434140802d005619cc33e863f1c4206840718e1b080e3ee427486ab0d5e1b8c39e87290a4211fc07882631c2222ac2b5860b0c2641f41578e1281e316cc2a683c308620d0c70c40db80fa043c086802d01b6074c70c40db804a02c403e828b1c1e036c71190271c2603c40ba40db805a042c086810f00fa009400f80b1019e0a2c707857705d203440578e1500be3824043828101fa037431f8e2103421aac35790b70e52036c70d80e38b860c8206ec67d05ce0cc206dc1a106860ef203ec28b1c1e017c0858e09010e0a0407e83fb01b603740718e1900fa0572071c0dd044e0a2c70780db01c638441fd80bf00be042c70480870502105c20d8e211c36388c0d084e90d5e1ca43bd911502eb08cc6af40dd8516383c06d80e31c220fec02f810b1c12021c087828101ba386420b841b1c4213cc70d8e23034213a42da90670d5e067c8548729144a41c40ba85a5164e0bec69440dd8516383c06d80e31c220fec02f810b1c12021c14080fd01ba057671184191c42386c0d084e906861aac35790b70e520d1206ec3fb021638241408e210ada068445540db815e38540ae8d5f01ba036c70983371c15057606f8e1d006e382c07082411c2501f68138e13046601f46af40e3821638243ba83fb015e38541458e0f00be042c70480870502006483387130d5e42a4866872902ba388c0dc84170822386470e856d03fa004419f88351c2e409c70980a101c6357a0fec0bf0ece416c6af41b982163824043828107f60a2c707805f0d5e1ca40ae802b04c6067e70d83fb010e0a0402f86af0e5216cc72b817509d238820bac3fb005a00641e183c106820f741bb8e1682bb0fec015841b083238647108e1b09d20d0c3ca40af8516383c02f810b1c12021c14080fd0056067c05781b903fa42dc0ae83fb083610643578e191c42386c39484e90efe0d0c186817507850576057810f021a15dc05781b9021638240438281033e0a2c707805f005a043408782e90d5e1ca40fe90b701fa00ac710815d1c3613a43bf830d1c22098c2e285b30c7e0f0c1a18e19093610c20aece0902ba0c8627683da82bb017c2d985c702ba3842174ce210816101c70c8e1b04b310c43588eac83fb02bc0dc810b1c12067c1458e0f00be021c087810d050200b43558e21081638642c68ff28373007c01280b101a2037c06784151c3902be0858e09033e0a2c707828101fa007c012802b0162388c0fe80d101be033c70e8413082238647108e1b0ada19d427480af0eca1c9c33b876b02eb16cc1318e10815f037c70e8e210822386c27480af216e1cf40ba851d0a4606e48328e0a83fb388c0858e09033e0a2c707805f010e0a040fe8d7520ce1aac38990a90e7a433412c847f05d238642b6838f0022448a174c47f021638240cf802d092a388470f86751012404c70e4259821638240438281033e0a2c707805f1aea419c39f90a9005a388412c856d0732386212cc6750516383c140802b0cee16cc1318e110df20b4c12c41fd9c460a2c707805f021600b42b581fd0cc6199412c82e90806103470e8f7d1c310ba62d9856b1c4638240cf80870502419c39f800f0bd109660858e090516383c140802b04c6384416a82e883fb15ac711810b1c12067c18b828b1c1e017c087810d05020064015863f0a9a15141318e1103960c3419082591aea22ac11381fd1c1a07a471086870cea300a190c087050203f436c90c9216e1a9c0bc840d0812138470c906b1c350ba60cf805f010e0c3437c8b610d9a434c38187130bc20c82145c10b1c12021c087810d05020a2c16982e905c618fc70a819f0a1a3864030858b042e16242a68e231b6e1034708830d1086419c3829076908736dc7088019003e009405880d101be033c03c8e1d0822357c70d8d630b6a27e22c5c50d1c320a2c1718e1502720ba40858e09021e007c01280b10b16034406f80cf1c3a104420a8e1b09e6388c710868709d219d48928cee8b17143470c80610216382414582e31c2a067c086810f05d218fc16980870502162c71188431c3a0ffc8338705005641dc70885c51d5d210e0858e0905160b4c1718e150a1a38642c58e23003e0094058923b082a033c07c92728b1701840cf8087050200ac20690670e0a41dc432450d8216382414582e31c2a067c086810f05d218fc09c82d3010e0a04016858b086249a41ce8e231c360fec2098e1d1c4213cc34380df09d219d4458850d20cd16462c585910c7d0a2e087810d00560a2c1124795a57a0f0a3bac1a11c410a2e05881430cc615ec31f428184ee0a2c711802b05021dd42c082248eeb0a2c71182810b020a0413b802b043e090c709827d1c2a0b8c7038151048a357a2c7c0391fba3832145c27f1c260a0413b802b0516090c10e428b84fe384c1458e1505020b8c8c28e068a3f0e9c28f8d5e8b1316242c742819c1e0a1c70a82810d8238423a2c67d0b8a18fa358c4190b863f022dcc2c70e8a45aa294c2312481090607c8842835f) (ReplayFast.packedGroup 6 0x3c058813f092a059470f4061806e382c3be8e1b001e067c70b8063009639ac1ff806101be02c40e383a51c3e435c419813f1c1a089c24b84932142400470841c7806e382c3be8e1b033e385c1a4804b01260ffc030828b0d5a018c06f800f0162071c00686c50e42388c3968419085a0f7409f813d100e489c1e9428b806e4adc70541c7806e382c3be8e1b001e067c70b804b06920ffc03086ad0162071c8668179070d071e06f800f01621cc4389842d10e205941ee813f223e387a0cfc3ff00c21ab401b80df001e02c41cf833f21ae04fc09e8e0d08fe0b4c1c38715219a42a438982351c921f5c7518e0e810f386470780871c1a071c1458e23106a434c3738ba4810f09ec03080df07f602fc00780b1203e388c20c8e1b1c42022c1a1851f033e419c390871321521a54866838725660b4c04390551abd067e00780b1033606947058e07006e067c6af92470e2a1c5c854869d04b2021a145c27b0546106470d8e210a3e022c06f83fb019a02c46fa8d5f00721cbc35482858336382a0eace230832386c710851f0686022c0e2806101be0fec00780b1040a07340ea8e0d1c2209e413480d720ce1c4c68290ff219a096c1c383890b6e4acc243848509121a84703830b2581035e06b8283834a069c96140f581ea0e42140c27b001e02c434c90d301b63dcc12cc2d3027902b61a386db08661854056424187520ebc32b41fd8a8e15a20dcc241083a06e47b380f30722357a0e9c7091c4106e6709861f082a02c40fe8e1f0502074c06780911c22096470785810c1e182c82b81b884b308bc70f82810c3e105412c88a720e215ac16a82d90c1e182c70a8e0720ae06e47e44259845e09ec36d825885031b6c13b829f05320a7470a8e111c1e0b54117907104b3434c37382a904d2383435c820f82ce357a0fec61f082a11242238e130db602c42968e211c161c240cd82811c1e017c11782590ad6083c0fe829f0532385470882d50d960a0a0fec60b03fa033a107c06300ca083a140ce130db602c4033829d0b021fe4924823f0c16089c88842598db602c441c81611c22357c048829900c6033a120c61f082a03e41208d5f0892059c70f852d072107f68a190ef09ae16a20e9c06300ca3dcc6af41b9a28616a20d7d1031c29067e00780b102f311fc09f4175a12638220aec0f9035d043e2b69027021b2694933838e801f003c085ce0702a2232a07ece151e823842078c2d91c1d021e043807481b708c42948087800a082203ec591072d003e14080fd005a042c086810f1c12021c03e80db001e388c149829f05320a747098e151c22383c36d830d00be05740788e191c42096470d877f080e42ca078c07d001e388c1498e13053a383c117829f1c2a0a647088ee300fa003c711829d1c1e017c0858e09053e385414c8e11061a072c1498e130db6036c0668087050203f401686c921a6432435b871304be05e420285b301e105760078e23021e04342bb400f80fa003c7098291051a0a3c70a8e111c1e057436481750ad60b5437c417582ba1b2403e800f1c260a3c70782911c2a0a3470881751c320b54142417580fa03348a3415d8216382403e800f1c260a4470a828d1c220c341478e0f0396036c066828101fa00b486486b704be05e42d985b501e313841ed8e1a801f01f4066810f021a00b401580f11c1e003c70c815d0b220e7409c822082bb003c70c80f11c1e01f4066802d042a0e5a007c10b1c1201f40788e0f0536385414a8e11061a036c36d8087050205746af805b081a1aac381800f0639057603e80f11c1e0a6c01b919081e301f405e801901e2089c11884e481e31b6c710840f01b6017c0858e09010e0a0438990cd20ce42a405880f11c3215b441a878d00220b4c1c7847f028503c603e80cd021e043401681d281bb1a94354856b00760aaa06dc10b015f1dd4704407d821638243ba8025003e02c403e80cf02ba382c7b380dd1c460ff4709840301b603440578e150516383c0858e09010e03c414b415d81ba388c6ba810b1c12065407880dd1c46036c012801f016201f406780d10516383c02f8087050200ac833873f02ba22ac0dc40f181e2386403e802d1cf905760858e09032a01f40788e19005a19cc73e828b1c1e042c70480870502009400f80b100fa033c06880db015e05d470a40f181e2386c06e8e2301b6009400f80b100fa033c06880af1c2a0a2c707805f02163824043810f050200b42b6840d033e382c0ca90670f1a1cfc19082d30b6617a4339833081e3037471180db004a007c058807d019e03441458e0f00be042c7048087050200ac20480f10ce6057470c856d033e382c0ca906711561cfc0dcce11257a17a20cfc0d1006e3d9c77c86971abd057603e802d072a03c433980dd1c461024012801f016201f406780d10516383c02f810b1c12021c140847f1c42068427486ab0e7a1482078c0b1015e38540788139066103c60788e1901ba388c20480db004a007c058807d019e03440578e150516383c0858e09050200b41ce856b033d03c606e8e230516383c2b681b881bb036c012801f016201f406780d1015e38541458e0f00be042c7048087021e0434140802d02ba07f42d982e71c360d1406e82e90c7e17141988e1105a604e40e590710d92434c86487230e26097c0b880f081bb02c405780dd1c29))) (q (q (ReplayFast.packedGroup 6 0x1a6403a8e17068e3fcc030407580760eb490f40098372001470c841300d200dc6af82970072383c11880b1015e021c7a08e1100121c94869807520e100260028e19082602cc2b58397067a002470d8e23016201a405780871e823844007877b09c2068471040b38012386c71180051c32104c0588069015e021c7a08e110b6a00e470781cb03a60a5c13d80371abe08c400788a70d921b4486487230e0e097c2f28613088e0f741e084e102e205d2057c0091c36022c0028e190826074c03482970072383c13d80371abe08c436d80b1016622ac05780fc81670a5c01c8e0f04f61b6c0048e1b011600dc6af805b03a61abc3948e230e221b8c0028e19082608c406e856b072e3aa4120833d1c3e1254703814d02ca382a057c1d3052e00e4707827b006e357c11886db001e02c43c682d305b64afa043cf251c2900260028e19103e15ac0438e15000a386436381d3052e1b6c01c8e0f04f611fc0048e07092a387c01b820e810f001470c834f0826074c03480371abe0a5c01c8e0f04621b6c0588f411c223df440f856b035e229c41c8e17216a00ec34a8529075e387c24a80d6800b003c05880050166021a002c00f0162001416992bf000a00e4078407585a6003c0588131257d001605780051c3a00dc6af82970db600e4707827b046201240dc8e230d120e8c70b820d0da21c1c03a88411c3610443c782a90b663ce203ac00f016211fc099807481af44dc70340af801e02c4043c10b02f2021a024c56d0091021e95880051c3a0a5c01c8e0f04f61b6c08780498372388a002c37d052e00e4707827b006e357c11886db01623d6c04383a707fe388c0248e1101220a6406780651c0e02bc3cf805b0e261aa436b90d3000a04d410440af8346040470a40498072383c01b8d5f052e08c47ad8e2306fa021c0248e15053e035c0808e071f92023c0574101853e02c40ce8e09011e2fdc06740d78072383c0e5808907fe00dc6af83a7052e09ec11886db00b6003c05887130dae434c23f8209026a01d2024c0391c1e072c04483ff006e357c1d3829704f608c436d805b001e02c402487130dae434c23f820905b601d609f8e0680930ffc01b8d5f074e0a5c01c8e0f04f608c400780b10346381c02482090da242d434a8529000e04fc23f8e62809300e416a8e0e807300dc6af82970db6012413b829d1c460a5470880d71c3a040470c83a7007238341518f172572385c01d823b006e01d46af410181ae387402482951c220a747118277019a0a5c36d80371abe49342c28e17103e00ec1d68e1b03760a2a03ac2910d361ba45d24039807208dc134910700e9035e02482951c220a747118297006e357c06b8e190b0a41b4809881f06a6386c2da8101047e398423082e11829040670886db006e357c706823702d5035e02482951c22022414d8e15053a388c13b82970db600dc6af805b081a040406b8e1b0f1e0d241f685b3248a0ddc792805720ce383487f825a81af012414a8e11053a388c14b86db054616d406b8227047e49c206bc049052a384414e8e230b6a040414b86db0546035c95c92708203012414a8e1104ee0a5c01b8d5f1c2e00ec1d1810103771b6c01b8d5f044e08fc03a8e0d0d3609a49414101806e357c70b83a30202012414a8e11052e06ec73089b31c1906ee01b8d5f1c2e0e8c01d8049053a388c20682951c22022413b829704761b6c01b8d5f0d520a0c710410180920a74711840d052a033414b86db006e357c2b5857b042a08640808e1b035e385c01d833f0746035c0dd41af855232643c741019c46384401b8d5f077216d42e880d7140a0e8c70b851b1c1a09a44df40d7806e08ec6af404980ce0a5c01b8d5f0162012470e90bf1c36040470c823b01ad04060248e1d00ce02c420980cf0052161480940d79c42012470e8297006e357c00780b101ae0ea40dc8e1f1c46040413f8343080a022c36d80371abe016c00780b10e26419c8668705038e1da41c78e0725660b8c16981ae838f09fc36d808b006e357c02d86af0e521c44371839102cb09fc29682af0c26175422183dd077d035e202808b0092387414b86db006e357c0dc8e2304fe035c34686a90ad6163a080c283034a4afa024c297054600dc6af80491c3204042b585811c463c5c0b2823b006e357c1488033007600e41498e1682cb18541ff80371abe0e9c36d86950d3a1c3c39985128203012470c8297054600dc6af80b11fba383401c823705221a6c37492b50202087c0ea87f88203012470c829705463f7470680371abe08dc01c82910d361ba495a8e230db604043098165038e38420b2c27902c9071e0338297054600dc6af80b107264922024c2970db600dc6af800f016220b47068e21007208dc20081c71c4618541468048838f1614058841b038d01260a880491c3d0a5e14b8e1285530fb42234297806e357c19c8390852744cc7064291874e487a0d0c1a102e901260248e06851b0ec42938fb5243d0a2e2da841d081200ec1d683e506820d8c21785570e75071e03480cf00520e5a0cfc1d7043d059613482ac80c310847114049892a04fa01bc0370092381a01bc0df08fe018470e86b90372383471180371c3e12546b0926b2262386470982451c2e20dc7074037806e179a030c0371c1642f403092ac81bf003c058813e80c300dc0308e191c16) (ReplayFast.packedGroup 6 0x2d4414f8b4d023204cc253917b168a0c242cc89d8836b0bb4099419182160dda099c90f0a0a13ec2978b27161222e43c78dfc82330b9c584829f169a10742978ae3084e2bdc48784a706162d4426b8b4f1da21e1437b874909a22c6421584230a6620844128823104e18a40df84fb164e389c22c8dfd02d2486c91a80cf04ee04cc08b811908fa0d641b583ef167a0ce42b0855914922b340f081e30c5e14f418a812f1c5104ce14f8b4d05ce2c2420e852f15c6109c57b8533121e135c5a7830b16a2129c27d8b271c4e05a476887850dee1af43a481b5032209b4882412f826604bc858426d86b20dac59e85610ab22924566826d097d0c2e185830f05da2d3a187c7ad1fcd0c2e41188271ca614c429787ad156e0c3c00590db06150c3e273830b86022d3a005c41500150ab67db800b013d096612c8476853f0a7c18582ad169d0c2e87c82ed89ae0ba658482e78a0a243a16dc05121e50ab648782db16a20ab428390f915ed0b6e413882315c617cc5a287ad156e0b9c0e081bf05b64a7429784cf16323aa40a1838121010b9e41188270a6610e422092330c3e1a1216dc52d038206fc2fa82af8672189a156c4a70ce6243c2838af7055a2c6426882da855b243c5a882ad055e0b6e2828b08855f442421d847f0672189c2e98e252132145c18b8b2708b213b46fe921b159a0c643148ab701fa0baa156c29f037e4422155c45b0216471a14fcaf70a0e243a057c0af20510a5e72984470a5d0a562ad90c104810a4e1498d550bbe3562149c5d70bb23542148cd571aba17546ad428d82220102145c03509dd0a1629c8fa30eee22b2141c5d71f4e1ec2140c5cf0b920a64307427d8eda185a04cc5d9013109e626784bb098e3072135c4b5235a308425c8cae837711d40dd42698a5a433a0dcc1b91c5238aa12fc0b5093d096e3678e3e84b314bc67b853084830b0c168421985de0bc414d819e842b1404477420f858a1de2106c1ed0e921bb48b6855a841700ec31c887483ab042c2aa907b0ffd073e22c8e468073151c01d81fd0a1e073c027803883a71974301867e839719442458572838f37c41f18dee834b025c7a341a18342069450641bb80aa3f441bc41b9812a38a4791826f1e6106be76d8394834b40140d0835b1405068e137826b1f8d06861b09004833733fc08e811b160d062607480a882f3014437f41758bae46c20b8c5ed1cd1059e20883d282cb0a441ff885882c7095c8cc415f896e0e04894908e82ab16ec7b0830e829b00bc13082670532364209ec13d029a36b41168f94829b08dc1148daa827b3e3c6d482311f1502762f8809c82630db423e410f8e3e0ed2086c5051279042e016801d02450406080811d023e2442080c96b02362c2a07ec09300ce0a7483440f581ea3a440ad8d9c81eb052c0a88d8681e3142468540df99d2144468840dd9a2a33ac69640dba08614ba06bc0d71e3e05446dd40d782c2053c6d040d18c6a18f417740b3870215d2058c30716a902be6f983ad1bf102b62a685470b51026629c8098810f395c1a685c880fb214c42a407586b233c2030c2c303da4a5412b8e7303120b4202ec4572509016e2ea86168093095c7b1403b879a173a01cc0a5017a03b43c98262806f2654282911a802312b48a2400f8c7618cc176400d9ade05540b3815e80170a7c7d0400985aa0c7a003c493092e075a002c6070c1e10642e740018216001401b8d5f01ea037c0008e19092a387c01b8d5f00120ec40038e1c8013037c0008e191c42125470f80371abe384c0058e0f000a03441408731000e38742008527085a10cc0568f870c2a160a003c0df0002386424a8e1f006e357c00280f702c6382a000ce130016383c13d80371abe08c406f847f00021a5438790b5000e0024024820b00220e2a004c0df08fe000434a870f000e384c0058e0f04f600dc6af8231216a003c0588e1d07fe0e1c00882590411001e00086951c26002c707827b01be11fc01b8d5f074e387402480088003003c058813d1c26002c70780df08fe0b4c710827b006e357c1188005081600040cd8e0b1ece3be414880db000e398c3684001800a034401b8d5f00b604340248e1d074e0002005ce1301be11fc00280d1006e357c02d800f016204f41718e1504fa08ec0058e19001a1a540b08e211c16102c1418f671df2000636b8001052100360058e191c2602c4007813d05c6385413e80df08fe00342b5800980123882006c6fd006e357c058800f027a08ec1718e1504fa0b4c00280d1017a016c7ee8e0d1c42102c14190a11f720c7c7088e1b0cea46ac711400b8162003c09e82e101be199c00280bf09323b6c03e400988161c3c00280d1006e357c02d838d071e0e9c0068f67050a1c82002c00f0162002471081a51c0e04fc0028e19006e357c005849502ce387a005c0d70013002470e81d3000a386403482970072383c13d80371abe08c436d80b100c2384402e8e1700760eb403a86a90d2a022c00590b51c36082420b8f4105aa385202ec0051c320d1c0308e110122002470e80051c3201a414b80b1010e0e5c7a080cf072a385414c805c810f00dc6af805b052e1b6c01c8e0f04f6001470c84171c3608c47108fb90dc6002470e841b1dce388a030c0091c3a074c0028e19052e00e4707827b006e357c11886db00b6022445587130ad6)) (q (ReplayFast.packedGroup 6 0x21dc314858f18b60d9429c84351d4e48cc31a868514da13b472385d302d2402c63045e589fa312a2e2c5c50bc3176c2eec50509fa24fa2edcc210a0224e22e2c0150b6e04342178e4f0c52163c1b284350b8a3a9c919876f0ee218d4320865f0d0a1d743c38e4709d6174c33683b923aa30d21b2c7ad06ca14ba2e2c0150c52107421a86172466439a217c5bb085e302a2ddc5050a0624da005c00b052e18d422a45b7984614144a0458f802a19740e98ea680d301a45ed884d021a140c5ec858f0b6b005432a84e70c520cac753919b051516462f987ad06ca43e2034cbe100d21eb45ac458f89fa2f7a2c6c54d245912862509078821b043460f84fb1271043627b810c8b1737a48ea44a189421d422c4c50709f6303a2c1cb6915a915de1b8862b08f915d60558255009a11f22a9c0ab04aa013c0fe453f879a377c277453d8caa116486d84e71c4e37f42e1837d0c7d14a6289863e8a4f195426b800a8a2700542a9400b802a393c005867e86cb136c32f82f3825a485c3d541c78bf21efa034c2fb157d019e1b2847680cb19b47bc816c80c728cc18389d48047040c09f4021a40604fa00fc1c71ad500560108015003e144c091806500c60032010c84b0042007c00a867109ae04a41798851002a212c010801f09ae04a40338065004614b43d3806906f2169419a82eb0fa50bce425802109ae0bca28fc42901e9144e337802085e721a428287ae818f0e8c7fc40b98a823cca010c021002a007c09188908043008417980b9002a007c09188508173031c05c852d03850bce0328063003e0054091800c824b19f419d40218a26019c0318125247a0bcc3f5824f00ce019489f802104da11f2179c06300ce01941798301049e008423e826d060e203a010c02125010bce18387ce824b049429382f3060e2052179c06500c6003403380630f4e136c034851f0fa60bcc1274527913214143e3406980d2018c42f8ef31dda0e8c6c345138612089c414852705ee144c42383331fe1149e00a802103f1144e2898233108914861d18fac82a72a0c72f81530371147e034806700ca14761368db48a37113c328853906be42b228cc539070215643e088ac85af0b5c79e451380c62114115850d845e3702279ce9d1b2e13a60a78db089cb21bc31c8e46846f08dc6ec44e185f623fa030c7470ea21bd437086f300c112fe2e485cf053206f225acfef09cd12b65f78cc70a0a2632246c8e70a0229120c6ca8d22dd060e6df8d69031a060c71d4421a32a1234590440388061082250c6e11f95022e04d800081131f0c3e285d70f95021604480850116399a230c4611ec9119631f81a588ce11940184097812e069471983e91ea9002e3418531001614ba24fc4ff0a0e11321d5c4410c4d0c6e6988cfb0a2235320cbc307167d06560cb8f21032a3c420cbc19d032e3db201fc3ab12b2140464b403d807a0c6c01f449b874e396224bcb71176a0e045cf448d9672145c589448b8dde34d2243c50b0a1230ea219c063008e4a3a218c1e903d6293a217c5070a0624e2216cc130a0e250220dc45f0941105e5278a47149628f48158a40882740e4282850312b5103e6ee8000881b0c1c527440b94c60be4526429381f21122148c293052110261fa8d8f07e1101e3109244880b13dc4c443ef87de256a200c5390f490fbe27c898882af0f340ab41af835e164a1f5d2850c7239e20bbc4b108a614240bb434789f62ca217ac1d912c506b632f83471ede0e5a0c0c1ad1f6d044e0bf8113005a199c088817d0302032c8f481b105ea0e5a1f1c4fb17610f7655784fb11f50f261d783a11b050f0e2fe81568537034414d826c825741cc09543c189f62cb21dfd29b023a046c586434f89a20d3c78043bda2e22ce21dbcbff0a0224d21d5c4ff0a0e264a1d4ccd112dd0e76282910c8727229483f817a87234374419926b07f10bd62c882f4871f0d0412fc45f04be13aa1c6d0dd07f1097e22f825f02590e2e0b98225053a49121c4c80709d50e1e22f812d0cbe1a0c7fa837d836222921b1c3530f550d86096835b808214ca1a9c0b502590d3e7f1812c822304440bf434d8a0e25fa1a2c429084e3212005c0f700150d061e492aa807b0ffc01e433f811a447219ec22b10b50cc633991da861f19ac187431f88ae47c2070c2c92409036607080d8863b0ca48d4430f8c86317a185c27919650bb6163916a85d30d1c1a8847c85cf30b4622851118790aa63638dff07e9029e07480a6853f014c843427d8246049c02a88b880a301441a483ef06ed09de20882a884db18d472a40af815e37cc1d483a5074237c2057c0af04da0ebc1d58df684db408c1d88dec815f02bc81241e3883a18720efc14b1e3d06d618c8fb28267176413e406d80da2cca097c21b03bd046626b847880e3151473c406d86162d440da8b4f0c8604cc2538119053e2d3441088251da21e143c587830e921cac38e86930e6e187430b85db0bba078c59e826d04ee2bdc2818b0909a22b8c58c835d0f4a49741db862d0a7a14fc0368071025e123428b8519164e1e446fe83b907d509de09982e909a218a413689d902320a7c5a6830b16a2129c0da8b4f1da21e1437b917b168a243c27d8b271c4e116491a921b04ee496c7f3427782d2208c41381b1159a033c8728323156d09b60da8309169d078e0da8b4f0616) (ReplayFast.packedGroup 6 0x2432c4fb18d9217e17d883e906f20dc27e8505131d20de664850112cd1ef627a89508e5f20dc3de872e90b7216c855890290b7141486a484d909a25a42818956909b14142838c748f871f0c4264859932613ec68a485592520bec488485390a625ac2808ccc90a713f4282899290a30b045b1484d98ee141c4b5460d882a1832245cce70915212e2a0900a908f3a6c71e8d671eb9210642088468c93191432440df81be142c7af484798e2259241bc7bd12cd203e40787eb906e14043f54845908a25bc281895c908b14142838c7a8f4f1e9c5c785011235210e28084ff11a9210628290ba907306fc2994837923213fc49047698ed220dc41c82fb120520e628382fb15d520de282850305f624023b4c76916fa141c48d47698a0a140c48c47678ed214143b347bf8f7e304450a46498c8e19245d1482d89f213fc68843898c660e22414c50512490e761ce8b068e071c0c72e47079e02042c3834827904e256427c8986904f141c27d8c8c87770eec5ea482586fa1a0a411c301060e2ae2410c06d14962b3c0248b54902b240427c89069027141c27d8b80900f0c04403480f85f64532404c8d10a0e2792403c30713891ffe22b84ea8fd7141c5c147d793d6140446847d3a3121e5a3e7c98109f2254a3e5c50117651f1e7db86290c551f165c482fb15f11f0e282850312b11efe28284fd11b91ebe28284fd132d1e9e282912a8f3f1414485479597221414491478d839a087a1c4c639071219fa3c3d2450c6217fc1e9477f873a4464481477d8c760862196c32d0bee204a3b0c3690ec11dee22e876c8eeb01ec80c84828edb07dc0fa80308ed70c8c1754769940e141c46b47678a062352398c0c901760afa0d9c6330c7618e410c8103027e03240d987308ecb28ac27e8a1c8ec315141b883928e7f13ec2838c888e7b2b5428388fe830b39fc7c481851f751cee80391f50b951cce4e18a8113711cc62a5821f001d10fe333918e886f10fc21b80ce865f198419786828e5f140c4aa472d8a0a266213ec27d1dbd1cae00f8c9c8e530c1c5a54727860e275a0cfc0d1033d1c9622b84a48917122c68741dd83ba1732391cea524ee389a390c45f23d1018e335830900c51c5e22c863e8e2b086c9464393872618ba388c63d05c212920bcc3f102f20fd2387c50709f22582383c31f0e0d1c2684f84788e0f0ddc8084705898e12ec57f4703877237f2377c4590ddd1bfe082817e8dfb0adc19d46f98a0a13dc4c046f5860e2c52377d14906951ba608b82408dcf038490546e38bb618fa355c8eb0a0e299a2c4c5890d5624f236dcc170a0e2512354c6950d51096622b82588db3134480842599e02134412c46d785ce142c28b8c2e8dab095c3b0431186321bd418886d182d2389a13fc27f0f211b3612b81748d4f175c8ea43e98bf617f406740698f5a01a435385a707d11b1680082668d730af484246a78d4e1eb4354cb7905f22b9a353c7ad0d2b0c0435c468d8a022502343c69d067513862808946885b137476f431586b24972034c3150a0201a421682f915b90c5603482f911fd01a6034831509c21eb435444e189ae149c84486a6885b01a434a83158d8a138418a8501189a0bec56e431580d210b436284e10a0e13ec18a8ae71886306c22c8e4717c21a1c631853b02360a5218ac49d0a0e13ec16986cd08b21abc253868d0f0a1bdc17d84ed02d22b5455f8e47058a0c5451d825700d91b361838ada89c313844a346c58f5a1b12365c2b70562033a362caa7060e2de235ec15d06751ae61838aa68d6f3adc34046b18e8e1d6c8d8442d80d221cc62a894118ae140427d842d188e30fc22c8e471bfa1ac43148c530772129c2c78feb18a11ac622c8edf1fc613b2357cedf021209f2356c63d25191aae27c89368d53245c2808b708d4f245c27d8b6e8d4b06ac0a143e98d420fa22e8c3370d050fa64e483df85f2278a04bc5130ba1007e04b8151003e227c1ef83e91ad91a8618182fd154d1a7619380830c551a6e30586848d332b9c25d8ad88d2f12ec606469589ae415a346d27d0cd91a2662484f518811a1e3438ae6835f18e431e81ae8d0f07b45374677860e2b7a33ac1c1019d119607580a8802b005423241a5802a0692230c01508c10a7e00a829e855b0054156409d802a0272331c015217d057600a815c8cbb00544644657802a380a317c015240d18b600a8ea68c5700549194603802a48e22fac0150be917ce00a8e6a8bcf005490645e5802a489a2eec015239d176e00a91f68b6b00547424591802a1b52233c01520f9033e00a80ce806300540184393802a40d21b2cee91de21224746406986ca16441c98939184601a456b85a713fe166c612853903d6156c17b8b6b14d205c40308c26872704341b285910bba393c86d85ed0caa3ff42da86830be617140d8817b08ce0e4a2e2c4ed23c213ba2c8c365021a10bc2e289390b22140461045c5821a0d9421785910bb916ee7289169015116de32f836286cb04341b285b70b8a16ec2ed45c5821a16dc1b285dd0b77393c2da446b88d608322dbc7ad0b762dac17c8ad686cb01a408685b7085e171461585e5002a1eb45bc82c510f218a42c78c5d06ca14e421a92331d4e1a1431a8a6f0ba613b472381692016318a2f2c4fd189917162e28c29085e16dc034810d0bca00543d68b77058a))))) (q (q (q (ReplayFast.packedGroup 6 0x194c1038f031cc91816194860487df0fbc2838a6893fb27f42d849b9919a14044dc4b8f944e25ae28088de91df23bc72b4843908625aa027ce01009d284e27a88da941313d427f8a0892cb259427d850514252e3634d8e70943f28b428088e29273287c28288e2915722ac49c469b8192032c195869a9707325c27a8c8c9703269c2808d3896fb20dc2ea88c8930f1364844485990b2140427a898687eb17741fa4b6f88be3fd24d4c9a90a0234ea548c8f90a022a4234fc44f058a1a7a5b0c4eb07aa032c91b4b55870215ba159d05b05652d4651580cd14292d3e108821314552b8e5718d488aa318e42a890c68c631e1c1a48630969b390c74f80008d0340fc1018680968b136c0054b3d803a006c30085ff04c20f4c2e745cd8b9617342a883d2836305f40d8868290cb21945f2470f9c6a1c3a2e3c45909d613b42e3817b03621a12527ca4f07a52cce2808cae85770aec2904b2d809a0fe2593c0b51c4d2c661218626829b144c0a680308f13189c3c4824e94f3494484a883c87d30fa42e544e38cce0d8a02dc4e300b51ebe29c857087531ebc1d4496f8a9a4a922e4c96f0a0a172245bc8b70a0a13ec53c48ef8d8e163245bc8ef09ee23c244ec25102d2082a290d1f90755128e25384a306150eb645b889d075a1482584c72f0bb21f0a4c5c5d309c9172627b898a83e3207c0f885c8829306e40a48a8296033d346d083a31ea511ce23984ea94cf23e427d8a8a8497207c533802f04952bde57b8d7f02c23ad257bc15b02b236ba402c4d710092bbe90b8e26878715341e190330b9d2b8e600825715292b361fc83f70e0203cc3314ab7817a4962546c0b509d911ce8b984731d1126ce4d48507195515be29c856f0f82156a4c9cce113262fd24b6c96d19b6337a1e5c551029b05341e5460f817a02fc307424b8aa217ca057c24b015d25b66728cdd19c5037e06f89b2880b101466184fb12d90f461e881a509d50a662e782990b912a062458d2109ea34d2538ca8302a206e2536c501190929a627d8c8e94cf0e5c7f9881f019a07722f9d1ff0b91021e2f991ff010d29662c085ca949f17fc3424a498cbe3dea4c8c99119a928ae1308004944b21043e1872f24a22112099c64b02650f2e1e585ce81bf037c69385091a0526ce06f8d36928b26a427d8d2a836b00fc8a8894519362fec0da882c9123224401f91511efe326a433c093011a007c433452b885214aa274c9b309d1288e1498a1d819a02fc15f422d845a21b250ac817050121864308eed07463bca42ec85d1b0d0f961f28e4d1dd528367ab8f4b1b3d06ce2a281b28bd717ac2c6422d830608b44234097a4f6025a505c581049d22ce3638f9b1cad13a645b84e9029e22cc6cc4a07816e030c15f49bf937e1b5a4cac9d9067525364ca894c940b03741a28429237527fe0fe85f30c61025e22384150cc6031404b4005800a172a4fec6c70afe395a14cc29904c1215e2e585cd0126144a11bc23710ae372c1188fd2846f3fb411b8fc4874f372c7ef83a71fb527e64668505136d27960e085f4890f159c4f240c7818e121a4f2d1c506f1276605e80c90385275611d823904663ef236bcdc51b920e7c6e1448793aa375a173c6d705ce121c62749d59ba20e7c6e949bf8466031e06383ad074e3fda063c0c71ff5265662c8994936705444d98f4889d313a47a449b3875a0e8c7a740f182b6054493c404581f2011206ec0f101b926ae2148c7e934b092c86f49979fde1a0a34fc5d50d3d26567bb8c689327095c53f44058a0a10124c8c50513391a462ea869081bb33d469e851701b903c667580f101b91a7e1c0869e931f0d7c22790ac929b27f4632410d899e04324a5cc7d09f62532027c04f126520b64168c8909ea324a39fc73f12a90d3627f84f9069921965f1850917cd013e1b58ccf1fca013c05280bf01da0f6c83a470f8e1e21944a5496f92de13ec662490f91de141c5384815902a141c487498d865e198433f828b08320f542e28989805a05ea1e0c3c11229240e4c4890709ee240a4c4c5051601260648a8505161d259646d84f711ad162e3a4875d0b161ec237cc6f9197a13ec4b24973996214144b9495189f613e44a8496b9416141c46e4969931e13ec688496191ba13ec511495d8682176a43ec64710f925660348ae892af2e6c282892c92a7438c052843d0a69253e49084fb175525168c591789193232427e8505132124fe18c8da4926f045c49b493d8a82177c265487fa0c221fa49ccd0f09f626321a3c347122124de1ac8ea4891f123c2b94919850e18fa43ec54102bd1a2e8bf868a904b0c6478348138bae3dfc783887d237e185a212c42900b50f8621283e100b51ef6409926c80d701ac95047118f7a253a1abc6370e2106b60d691d681c718e407142878c6e20920b2c3a702c90026143800881c70d5c071491784864a9a05cc6510171243e27d8aee8987130c25b8b8c913322644ab49019bfa0f5406588eb9ce2389a412c63d104a13b2239c0cb0e45062e31f818b08e648fa46ac5dd0a65232e26d85349193332c28089689163346427a84fb132d22ae27a85011301229e474850114b1228e49385051729227e529850511d1226627d8507191522468ba8c9490f30c1c5584877862e464222ec14124ca117423c47cf8f9e141c6434871995a141c4d54869a4ca) (q (ReplayFast.packedGroup 6 0x16642ca854706d2450c1b885db0f7627f41c985b90bf2174c317846f0436065401586650316154c0bf8e83062e0cd484c87b711ca0c1448a4361800a1eb40028547045a07f41b4914306e2176c3dd83610b46021c0ca8c9b06ea00fc2ec882c86eb0c3c336878b0d26389406e82e70c2e01945024361810e065440a83051411065633581fd045a0da48a1800506e2176c2a387bb010e065214bced1211e1ca20b5c6d31d050396072816a845b31bc043c1fd000a08b4253808706c2168c1dd845908aa0a5a13ac4cf097624ea0f9c4cf0d2d021e002808703fa16642d18547228607ca043c66b000a08b404381fd20e609d4021830a845b151c0fe9143000a08b41b483710bb60dd42d1859907761c5c3308b4f0bfe0e2c2cc85a30a8e00140fe837122860da42ed87170cc2494c19d8323145600ac0bd8e26877716642d181fd06e2450c1b485db0a8e0f445a78a1516a20eec065802b0666430a1e8c3270ad90eee5a78a15118a093a1c5c333164e0baa1bac22d03fa00141b0c66b0a8e0dc48a183690bb61eec1b085af0cca18bc477846f0bf60a5a1b0c5530a8e450c1ba8bdb200621ec92b8361037e19d21bac3750c4a21ea1bad25706c206fc3d081c1013a189a1b0d25306760c8c0678441106603ea116c54703fa450c002822d0b4616640f9422d800a1eb4002866b010e154c0fe91430b6604ac2d790af20e609d433283750086012c4fe858d0ba617f42c08261045a0d16022887a845b0cf418b8335064a42640bd822d1386359447289df02422882116c305045a2452043c5530a8e07f48a1859520b21cec83985f3080e021c3ab921300960cf4191833520820c949229299019d0cf619d82eb037e0104096813e83e71eb48578b4f03e62d4213ac5470b5e42bc5ec85fb0bfa205c13085ce84e709cc13a431d8a022cc217fc2ff1a2e274a002c005059f0c2440342cb837e2792144c1c101390a1e4e58507119d00163b485a3000909665dc84c916ed07c659a84c915c900160f88005050e09640f884a7000a0a1c1a68edf11720da44804287894e0a2422c84551172461c6fe425984b2456c2648b6884b3455c578420f95c2132459841f1901e09640f88827041e1e0c1438cad17120c445f4428784b2141c42a420f9da243c20f8c259000a16640f887c5093a0eec143820f0e721d541838b4716522c6c5728ab90a82114c1c0848e841f0a1c24e83bb041e0bec27c8bae841f2d1c5948b1b15721504229820f159d0a1e42f806c84b3166414380050512096416782cb06b20c4e75282d982162402167c259059e160c16c8b8505f62bd216cc5d510fa2bb417d8b7e859f01b417c8b86859747bc3c586930e3a1e143ae919f0a0e0b2c36d83e112850b2e03284270d220ecc4d0838112ed0a263de82fb10290a1e2cc849d000a07c432480da83e31a6c22c84ed02f637f45c6802d1d12407420c8533036b0cd434240db8b12036c44c873f1296175443e40db8a0e13e403289830baa2612002c005101d002e1838fe8800b00142d181fd04b241cc0058043825a0d8493d817a801700140fe85a30b32096400590af01b5002e0fe9073215e151c4ff82cb16dd001600585a30cd6010c2cc8669036a31bc2a384590e2e071406481bd0009071645284ec836b168c00580430b32071433581b48087166400585a303fa151c8a18043215e0e2c0f881f394560dd4158804b049d07c62cc81fd008642bc00585a301b7151c5a840438b3219ac00586690b4607f42a3804308b212fc1e780db0bfe051492292a3209e0cea0a2d00124fe487419d40db83ae0e2a021c547142a1e1c5ef804301b6395a021c4150a5d002e2d1866b0086129c0a284a9001627fa0a2c043028a071681882fb23921324259414583fa129c2cc85a3001618c40b985e88087168c3358043028a2d1463741458086168c0fe866b028a0dc40cac42d030b0424091414588b2151c8a182870c7e05141e8867d0a6649ec35e4145a48a1a1436085c6808727fc0fe85990c6205cc2d182270bd220d4021805f8e2213e427f897e808707f4318831d04c200ac1b4833d028a0c5c0bf81c50c6e05cc12886730a8e07c42a985b30e8a395c40b83fb0c9219b43c5871d0f0a1bdc1ac804308ea06142838b8310ca0d140b783128087155c0c1884711120a2402f81951d5622d4167804304f607cc3c882d91c711d1633e8745031611bc3db433d8c92293c19d8e570546174c19e48b58c920cf6336878b0d26186401f40099c82060c423833d227a002241ac1fd0bff0ce41c1824e8bd307f41b883690b4615b41998335049e4114299456d949e395c2ff83d106760adc45a43d1837e07045ca4375a15e0f441ba4289906a0a242b68f3f0bd10d161a28c0e8f0f28545a880cd03b6001231bc63d0c6e151c25f878707a603340de4b3d879a21bc140860f082a10224ffc1fd0a8e42bc8398bd90c022cf413089fe868b322463e8345205d2f7e23784d123d5021e85780868b7702a48fc85ba97b7187c8218e5684e708d41394407a43a101a5ecd2451cae0984066881697ab17ac8268ebe8f9b086c9054237811a08dc3e64bab942623723e6ce5f0f992e968fd82f08d63095c35845f58c4217d21fac5dd07ea164429a4b95a2862e522fac61f01f617d2358c6b120f12e5630085ff019d282650491b894d3) (ReplayFast.packedGroup 6 0x97e04180fd114e1e9c22c84eb0772167425b8341071a1e1476884a704be40c21c6c7490eba0e340f69079112a2f121c6cab520de01b207ec2b9096e19cc3358557087617cc41c859d0ba6148420483c501fa302419d838d091e3b443c2858b01a50e361a786690dde093c2ff838c8ceb14044674083896e020c2ab866b079a3afc2d64083896e19cc15c8083079a19d4348c2fb1bfa1dfa33ec98b213119d625b86730572020c2f8c3cd1bfa1e9a041c083087617cc41c82890be22122324c4591d4a13b4314858f171918ee2e9858a8beb10ec2fa85f28c6f29243e34631a21616b22fcc83f17a117d616585328bdf10ec41c85f3079a3aec2f785f109b60fd22f9c43b1072429435c862708120f1423345b9929e14042dc45e992c2140450945c78b8e13d427d88f28b8f2a1c28088f08b7313d448f45838a022492188cacf06220d1a144c1bf0511018603090788adb0b0c428454b8dca498a263c21712dd0e2622c838912310ed62a6862e8767273c5208e65162d0d26649850112a901961838064850f11043a482870a02017c0a388ec850f1d245398c85028f083449b886a80cb4534032830706120a1a032c4b70f5a0192035c1c10df90196183806515fa141c48a4065800a16e48a5858904ea12ec92187850f161d2438e87590d2612dc13a88150c8601ac002866b00ca2be456a81db0a9e199410b831307fe15341ad83950b26160c2e98147049d076e29c917680cb141c2b688ff1222153c1ae8065084e1e9433282170ba642441d9406b896e1eb425b800500d60ed40ed91c300c60c1c1a4866507a20c4c40a434986923b441dd854f0f0a1d242b691b2885b131c91843b58a96076a035c005057216742dc858900d60c1c8a5406b860e19ac03584cf0d3101ae187800500d63b4440a82750a9e1e143c585390e921d642ac856d06b22b54752838102be15cc2e982050f1101ae5748afd163e10b45a5835d07021d1c3a785390ea61c7c2b9806b076916e6002854b0b130c1c42d45838cca1164830831307fe0bb405683930866012c752456d8a0e100447f454f95ea141c486454b89a21c1a15bc2b70562033c22388388a932c142818af289f3243c281850511d912fe180830709762ab225bc301060e23ec259c5071551128e0158266893708ac0d0449985f6255a247c30b025a01ec90b881f0945064623c8709032211da239c3ab0c4e10e434e445b8a7229a21ffc45924a908c611883fe825f153c097444189ea2542071c41901c5019e22d8066887f0fcc39543ff87fe126a0afc64702bd10b657e8b4b080225620d4c1a91c4d105e4c4901c882b418c33f43fb87f62be2203c2c515810c4e22c82d908e60c4a1fdc50316150f8672881890a650f4675f85eb17aa0d3c36343cf8a02242a1ddc8e70a0e28f21c5c6650a8a450c0fe8761058e1c521c1c58506ad0dd605c806c86c332046568ca71832449c651435b879e37f21a4c275096e1cf213acaed0a0e24120f9c4dd117107161838b1a821b18e43be40d3860e01b202ccdfd1dbe22e41a48900800b016402184a7000a034c086418b81a64632086c2750a0e07ca06dc1bf24a5021e22c81c50e2d01660028043010e129c335830b0eea0432021c0430f5a0012021c0db000a010c2a28059010e488c09785950b32281c3b083130329036e04380430b2a0164151884d0f863dfc4224043810e00140c58043064e198435b4043810e062c02c82a30cd6224402c833306b6021c002804302560c3c0c5805901b6116427680b504860baa1add24f0317016415c818b00b20ccc00280590086065415a82b91c4e02d4175821f0c4a00ac1ad4043808631ba131c1ab05d5010e021833900b1010e002866b04c61c3c02191d084c7016412ac6250a6506be3b081af025d016602c85950cd6166444d805904aa021c0028545035e04bc3b090610329095602c859903b71d9c182885a825f0b1c09741af8cca080c6db826704ca40fc36281db019a16e494b8499035d016600287ad00b108de175822d858e087a02cc05902730c1c8a6405980b2021c002812b061e04e406d80591bfa0164043800502560b647528ccf1c4e02d412a839902721e3c1ea8533019a0e0c1328a710c0e1aac183841681b7036c413413980b2021c09c8dfd032b0c1c40a418ba29a0c1442140d388ae22a438480d282731d5c910412b9e020c7c22b84d101a710fc09140ab860e272202cc05918dd010e333804302721eaa02cc70f000a016409580870ad218ec31985490c7249845b080b505de0bc419a82450d6501663358005010e04ac2b4863b0c66152c13385490c72155c0c592110432016400c8139020602ac03f839909b6397c7508ed500023bd47728efb1b123bbc11a83a301a501660958005010e1eb4093866b0b5e15a42a4854b0b76148404080590f6600c20c5c12b000a15a431d86330c72498405a821882571c3c0ca818b010e095409590af000a19ac4c6860704ce136c72f8ea11dfa2c244224195831641cc021870e8317062c8578087000a19ac12a8195065a39a419782630b46087c26d8833046e0b2c2fa41958316021c29085a31c96095409590af010e19ac13384db1cbe3a847728d8904761d9a0c5c00509c61c3a043c087000a151c11681fd06d20dc48a185db03161eec8c6418b86c2001433581fd045a))) (q (q (ReplayFast.packedGroup 6 0xcea0c5c55700a616a206fc08300a6089c10685a72112196c0ec84a703e2127c14381cf10b222c48af8bfb0b8e0f2c0f6831109321d040c585db0c7e29e429b868901be25a414a81590a55062e1b6818b02610c462d38639169e130a0c5c117009a0a5429b818a850f213c01f83491936453414385d90eaa1dbc0ed89ab0c2d08368b381cf22a1053674982ee80a7199410b854d251a0b1c2ad805309a23c04085831080a7085c332854d251a0b1c31e80e10b3a167c2ab83b5029a12dc1b68131079a25bc08b804d008e014c2e983f91416107415189450c361dbc2af84fb16560834545455f9226083447c43b5842e19942a6928d0c7a167c1f7835b07fe11b437783b506460c94199824f00ee033a2adc59f0ab6073c8b3455b8b3e4542263c1ed16a9130e32d86390c7a1b9a25ed21b1c4d12ee206889688db3a0c235c2eb0897486c276442583da1ac21dec2c902060ef2030c1ed00c11036206874e8837174c0aa434d869a1092206c73508d90aa636382a907ed0f068688896869b468405c43478852144422543298aae16a218ac43705da47e431842ed886e033c79b840884f314ec0f6845909d60edc1dc82c304ae157c797405f869a017a0f0c1310695062e55b8a2a8107020c07fc0c101260a2c07ec3070f5213ec40d408381fa084407e8083094e09e4333812d016a106a041c0fd0422020c3d691c31da21e143a4864301fa155c0fd80652462141447a903b0ac2156c06983590a6e03fa041c0fd042203f40c587ad03c20c1c4c0885b03c63b4475d878500da083c3ae808283c3062c07e830703c61eb478d87850eba216c4c0820f03c2020c03641e391ce141451f408390b6095c36691b10106174c2f941e18f5a19ac2f7867d079a12dc18b8b3d242a18e490d887481fb062c07e84a702561abc18384bb08d503f62ab80fd03f6062c03283070612233c18a84fb09861eb41a78f1b138e1e143ae85fe81fb062c3d68307061204ac78d878b0f061d6434990370782190c07e87f30fe2239c1dd8a4109f6290c0e7806d1476204c8938a4b0b3a291a07ec18b0f5a0c1c09583c11e361e143ae81e1102a078c03680fd068e0ae421d863b0c4d03f636680fc83c720543d6812b1e361e0c81b878b0d261d640a3834705da13ec5888329164a078c1918325066a2352194c1db15b5078e19482a30672078c29942ed920a241c28b917d1f46174c4868665098d07863d6855702563c6c3c2875d0e92116420681e12292080483c889505da01b40e7854e881b01940e7806d1bfa0ee425e8d9b23aa095c56585d70b3a2b3a1e0c3071e361e143ae83c1081a24542838afd039e17e456945ff839e17e6036853b04ae47646fe45f588b24524032843b04bf0db459681308317097c0c585f1860e457a2c5c30913a5130e18489d0891b2c948bd8b2883171eb40c54315860e0c244d7418b862a129c0c543bd842e443a18ac4590aae0c540fd91c30c863b443c28065039e034c26191c109320c7633a89d2862b0c541de81cf063a0c1c246431d9da21e143ae8459093201b427583b9063a366c8ea859d04ae175c56743bd860e0ef218ac55700ca078437791490c8208040158123062a3a922c3c213049d0a6619188d481ff0f343c9850f0532006c07f45218bd20c148af44c393720c1424644bf8a022442220c0530401085627e821480bf017c2208a6c896f19942a681f1053112663a4820d22aa21aa247c50111e911ae58884fb120911167b8806c82030404928819a87bb0c24393438d86120c1c4ed43878f7e0c143bf41ff804e005c0ff4329842e199419d925b23ca3a4a188c6650a9a0e4c946863d0e11097e183877e84230c1c48141f180560b1c108920a839344e489d8b0280eb0cac194862b0cae18cc92b4051860201d443c84cd00ea16e425b87a710f2014400581cf21d2072481d8501114e07b447d41c98c8207c42db809f070e2bbc2c3872480eb01d40e441f1860e465a03ac05103e217e412f86af094e12dc22c923520c2014400586290c5a17d432080750c91097e18388fb04b3141455541f1896e0f346f18abd1bfa1262028c30100a2072618383dc82eb240c1828964828f0ae421d86270a5e174c14484a72326426207eced10f161a4c3c2875d0c8640ec2eb8f7f02ea185c11a81c8810724442828b0a80a30b3c04184b70aae03f40a382fb04be01b412c845909d60ee418884a71172403c0f880512551097e25b83cd0d21096617d877e828f020c12f87a7028e129c6fe88b90d2a09641dc8359099211145db414781063b443c28147114d097e2f884b681fb020c25b80fd05f6097c036838d069e116427583b90622129c65b88b906b21112188ced10f0a1e0c3ae86a706210e361c684a7071e1c121c6c06d0ce63b443c2820f0dee2094410425f81fa0bec25b83cd1bfa3aec10783190e0a19f2107c8fd0a0a2b0a07ec227010612dc107825f1da21e143c587830d2640dc07e814714be29843fb87f51025051e3ae8749028e2ae403686cd154903f676887850c86228c44f903b01fa07b4555425f894e0e3c25f420f896e0f346fe84b71d76097c107889e84bf130c34a420f9da21e1407e8307155503f63a4850511f611ac4354083859e020c07e825f05f601b43bf845909d60ee42ce831d094e083c45c83590dbd0c7625e831d1219) (ReplayFast.packedGroup 6 0xb1c0a6426184c20d0a119cf8b046636a21e2c14f02c2364a1a1c9d50a1a36f2130c235045608e46e7425384a64a2484482530a9a196c13083430936094c844854d04c20d0c0ec921d078a4a4c2bf848f08950d0e02387312242196c1a186d3093f130c0a24343808e1cc4199854d14b20ca2130c2530a9a422432d834304c2126e163821b174909861a181d92112094c2a6826120820f14949857f091f11ac28e403d80023b1c7678ed31d9a103c01e446d86e623d45a6849b108d11ae24986a284c3153419d89d904c2172c2c0844b85d60d4c4b142319d9235e47678ed304623b12212cea10807056c5414343a112094c2a6830d0cb60d0c16387cc8687422412984d90a9a0c34023865b06860c948208021010e0f14261840285d3042c1744403a08213642a6855703f6172c2e785fb0b6a00741e98391078e100c21083030bd1100e6e681511e510f1e2ab848f03190f162a68a588687153419d89d91d26098452c82ea861b00ac00c802d08c60e4c26c4253808e094a09ec3330b96245c00740e583f6063447a81b7027a3af475980e51d61025e10f92091329011e0418557008e005c01280971056218c3e481230236023400b8091004e023c6c2880b0402060c7638e99081e0c3419b8eca812f169c02380c50186030405b8029004a005c2ab859f21120e5c82d83c521ea135c09187fb06f2206404b860b1cd2030c062860b06860224282896c86873a5c0a88d8c812f02dc00b905b0186009404890ef012e0d0c43343c5808e169c2558e4f00bd0ed619384e687570bb421d840905563f82189c06b06250e8e0b78b2a8563141448941858cb643d40f8859f0f5a0ac487a80db0cb607c41d581850c520064067820107690d0e430885c82cb3ba47768d81068605921a4d033049d0c8609d80d11b690b261e68e4709de18d431e921b0a7e0bba0efc2c902b2077a164ce95029e3b0213fc02120f604fa0cec70d0c0e0a1c4a68b01059206740a88dcd1bce09fc6b842c99f063e041d18da68097008435940318cb6169c86e8245159a012c070803081eb03c40b08deb1bb637848a08da681e33e947cc8f6b22823e7206ec70d0886181c06e8287129a03d407884031bcd04460ec865b03e2167c1558555022212f404382eb035215f2088c5a705920cec37e8243226a0ca426181110e02032c1908408859327648328fab07b60b2405d84088593164434740df9dae056c6e640dd88860b9c06f80dc853f021c7138e7102f600642a841e18886040606b84e905cd027614f808680ef033c04e875703b9011e041804703c20b243d683c50b3e169c03b88010b9224c44818349062e22dc0f6810124a20a5429d8cd90a0a26821a4c08305920f1403b890321ea24c43d685c90b4e2004093865b03e2167c303822704ce22dc0f68349078e06fc06d82a3048609246b084a1226a2bdc87581111d8a3a6435a8ec6878f049c87a8329040a084c11f8243107a17740cd8ed31d92185476c4329a3ce467203bd0f50cb607c42cf87ad0aae0f1c191832506920d042ee834b0aaa0ca406781c100ee257400a407780ee0ffe05180fa878f43d43d6846d0692090c06d806a878b020c20283c5042f04b42718353042e443c1be925a878b020c1648413077a0d2c03583230bba033c0e088ca877b06fc8e8406b80d60d2c067821305d63a0c546434b878a0a2a194c3370a650b2601b82b3a11213644b1865b0b3e0d8a14fc6390896432a12fc21724b63a0c22541e1808e097c0298083056604ac1f787ad03c20a7c15c843b0576036c1768409019a0f6c0168184853f0ca40f0c59d0cca085c2ab83ef0f5a0b2419183250bba0ccc1a581e10c721ab20f0c66503e2085c0f083bd0046042c14f90cb0866093a0f0c13103c247b21a5c1c10a650b2610b866500d6496c741800f23ca04fc065922f0b260aa435d90b908f90ace22c8557062648d43d682c906520ae42f982bb01b60bb46048213067a00ac00c820105650b262ab834f08b20c4c91a821708d609e619183250c52033a12fc0470106097c330832704f2167c2d386b684f309e48b3425f808e0b242d3825f1a2622c48af88590bae171c2128bfa850f38140a88f5884bf076432d81f10b4e167c2ab8459050e0d042aa80870c7e1c0412f85da850f07642d3859f044e127c143431185b21c8a164c08322ce011c0418279a2a62e0413c8a90822b137435740478f5a011a06fc0f5085203c42138a8314e5011e0418557008e037c172859f0b4e196c87a81f10692049c1888e470562036c1d5817d030a006416481150c520d2c3fd83b5a0b6161a1d5c0bf078e10d42044185827e18a40c280ce85630ac41998243001e28aa1a4d0f50cb6169c2cf85570e5e21143e1885b09f210bc29c864b0bb207b492f8a25107a29e45aa8317040a18f4235894a85cb104c2028ebb079a17bc25b85a881bf00dc8448c6f09b23aec4b1404781be011c029c4d72111011e0418053008e0ca414cc2b90876189c1449108841b0cec9298298830b0c8c889404787de155c02383ff06ee0614752418b8402152c01581231d49011e1f791490aae11640c884eb03160ae41d58ea5008e093c36983490512170c19d82e504190eae15c91490376012c127834905120db693986b28693084c15c8b1907561e849298662841b18fc2e582dd0512)) (q (ReplayFast.packedGroup 6 0x5c42ab804703fe02dc03c80c3004e063404e859b043e0984312901b0126155c00b802906f202341f9888a813b063400f901b003e155c10a8017031a02dc02385ab21120094094817103fe01e450382610b0215ec2c28e6901c20d5c1c191fb013908560ec818d803e02dc023801700f2031405b80c101861fec012801702fb048c0e186b282e3007c0238017018a030401480250aae42240b890f5027e135c3ee812710321f641ca83790fb60d7c1b24171803e011c3f0817109fa1f6a0b8c7e1016e005c03c80c50186030483081d90fbe1f743fd85090386035a00fc65b003e05f42cd8215031a19c426b90f5008e155c0b880470aae07ec0f18047087617cc16488390c4247e41c882ed053a09820f1c30310b505f600f865b0ce208540c684d721ea052e02385570296141447a830311fa078c1168910829705f4181814b147e2b0c116c85b054e0b24250806c842b007c0c6865b0ce2135c25390f5008e085428288cd11a6233c46c835f023e113c206886a842b011c4e689b713ee1d9c46b80610592286a0c6c18d003e196c33881a389ae067e1818902831b011c00f865b0ce2135c4b241718cb6166c87a832f065a0c9c0b8827f01d505f61818b0a829707ac94f414989fa2c2a083c215020329ec28288f281f71c2c2b940f187f231ba076c3c51b52054478940e18aae063421881e9046a08e40f58a430a16379a04ec15b0296364a04bc65b0056087c070401f81f6011c00f802f013a025c06f87be81d7196c0cf82ea800f001c10f40978c4239a415a859b21123584023855703f6196c0ec8097078e0c0c07586b308e20ccc11b821881d712f421080ed1f25025e15a859b1ac2011c32d8097021a1acc08381230666006c8f14097808e42246b0855703f60f1c0ec86211cd2189415e859b2446196c16980b504fe12f40658325073603ac2dd809703aa06ec238863f05c203c417383ad02c21b5a078c0f101db05846e640eb8556094a06fc3030efd0276844809d09b2007c023873112c60d4c22f812d051636d44528578813b0274023801f0e62155c32d81d90b56017c181915e813b011c00f802f01f60c840238731143a155c8448d610cb607642d5829301be017c04e817d01da0c8c15f80eb012e042c0dd8023072a0402076c65b0aae011c84485ab03b2037c02f82931ac20ca42c2857b067e0084025868f0376078206fce69064e1604194409d808e0f1a017c65b13b24194890833707fa1cc417782eb0b3608b200fc0fb008e155c0fd802f06760c9c00f859b01da037c0938321013a09841aa927324e904be28289cc81bf011c844833b064e166c076820324a6155c0fd865b03b209fc086808701be09840eb84710d6503b6040926b23f9037e2ab81fb0d66041c091804d01ae29c4399401f805e03ec844801f0642011c92984d901be0e4403f80810032007405f817b07aa43dc4b140df8aae011c09381fb06da098204ec1270aae063447a81e9046a06dc7508eb2803f155c017833b064e494c02381fb2112196c0ec85ab00be007c1e3809d04c20d542c085850af649cc406847124e9028e7ea823b1b99027686f807f003204fc181842103bd007e017925301f6196c19d832703b2155c02390890b56017c0be81fb040604bc19183c7003e039c051809d017e42e405286b3003204fa04ec09d019d028e2ba928b0c72012a04ec0ed008e039c2b5855703f60aac051839507b60e4c1f8857b037608c40ac815b1b51007e2ab81fb003e437c0c18baa803f155c0fd8097021606ec0118fe508860f6400f8a711369025e2ab81fb01bd017e04e857b010d00be07d80470aae07ec84489d91b464194132805f0b36123c26c812708fe04ec0d1826105ea025c00d802f000e0de432e8397064a070c07b803d02923a820d1c04713b2419402f859b211203ec24784d90276068c3d68610827743cc2c8801b043e04ea0d1c557008e422407d805f091e27e426c859b13b209948328da303f6196c20781a30d72189c0e18269027612440eb41a386e606847e681a31cb5103e09384250002103c1378edc891f166c4ec804703b2123a1c1cec9047635e202fc05f0706011c6d1855703f609843df4383a112017c26c80470aae16ac2bd896307061ee217ac12703d208d411c8ea11af9017e0ec805f066a098a02fc65b01f6155c02385ab0af606a48328fab01d21a3c02f40e9a1e60624074801d04a70f6c20441a98352021a09dc32502760baa07dc0fb04a6166c12582f508be0d4c6da42f585ea03ea1aacda904763e3a0eec61f086e07742e6835502890c8602387be84d309a421b833506410b8e11a82391af903ee129859b0cb603ec15a8621122e130c0de813c81bf060c06f88dd11ca142c46d40fb84a612ac84484d90cb6011c929833b064601dc05f82e30986027493f84e90aea173430f80fb09df437c419847c89d3094c0b8859b0956494c32d908909b20b8c04e833b098649fc19180770c2616cc023855705a60f2c1c8843701f6028c2ed85290432040c072c1fb09d205640b080e51af113a60fd84e91f1e3e346d487811f1513a647a80e50236056c2108dba85c7094c2cd84ab0676422426c80470cb6025c17181d7003611c425bc07f0d6512ae2cd804709372764247c3350685075e0eb80968687196c0a6821f04c7098c194414d8056) (ReplayFast.packedGroup 6 0x1dc063808701c6166400180e509be03a403d848281d30c1c0e440e580ee031c04380e30be204e4059c59906d6221c15592290e4223aa043c7ad00ee031c072859900060b4c07484a9010e19b43c190370f161a4c3ac8101075220dc22685d922f63ecc7d185050c3210ac21181a7111e223465782a50e26057c05990d30a860822074c0e5018e000c07480f189ba019c45c8567000903a607280c700061374033830722c50396063807701c7007c06ec307165d035e1ac902e818f01dc001801f1a66031c06b803680f7207c03d40d78b32459c8a8866700ce035c24a87aa81af199c1a98724818f01dc001801f1a66459c8a88085006d021e323864519e501de001861300ee287c26480870f7e199c00185e908ae025c051804306d6226a051d14903a1025e00f8062810f007c0018077143e140429083871086021446f40778f5a01da042c36b03e501de03b84290006166427a850109fe02148a984c9122a184c768917b091a1e2c1ce8af50d26116430b8e470889021600183070a0226b42cc80850cce0d8c8b240858a0210a419880852302268a042c51112f5019e03383eb0ef64a1203bc7ad0852000c00f807716822d0c2648ed10f1645ec3498b3b0c2e174c2eb806d0a9a13fc8b0886f15e501de2808003060e007c4ce405f860e353a00ec54710dd002612b900c80070ed400f80030b2e12b484484d30006166c2cb801f0b3e00740fd896b0012130c04184ef04c1002600185970b36007c844859f003a25ac03b84d30cb615ec186800921be231c4198ea524e62a040ef4009803e07ec004873100be04fc54080d68013007c929805f15020022041c3330e620ca203bd08909a6000c2cd8597003e167c0fd865b1b46419419a83391f56098c369857b0b0a160418681a90b1a3a4c54080e9001229c44dd4003800601dc2d385a103f501de041800300ee07ec2b385652112435c042812709b2021c23586b2810f07ec2b28567010a0cec8768a2301e10216844865b09a602143b9928d098640f423e408586761cc411e83288107000c03b9089066a126c4ec84d30f1a112a03bd0890006007c2d2823f095a196c26981f1098608049318cba8097060c1158846807b08cc11582391b5500ce11580c68013028c11c82351bcd000e3d68002800f267c0418b42800700242d09089003e000c0258006805f0b8c1c1401d965e0c0c51340078cb616842d39089003e126c26c8007064a09fc08680871155001e84484d90b42169c00f833b056a03ac25e88aa8007196c00485a10b4e422400f824b003a11fc26981270f6a001c19a83330006117c1a9927f03ae043410c85cb00760df430f8373007a1aca001c009003a168400f908909a61ed40038333064a0c8c03b80bf066a049c32d85a70226077400186390c7a124c04b82f0800700242d0801f2112134c3da80070666189c32d824b1e860cd4093847f0b66169c93f81d7094a1a8c16f851301c600cc0bc800306e600bc01ec0e708da00f2017c37304c206840b24007a112134c09385b30b42169c32d8007005e188406e4007a112196c00f833b13b241946d1813b01d6001c2498261037a35944dd401d8cb600242d085a72112126c26c808524a6007422c8e47053d007600485a70936021492990890cb6136400e8639098611c401080978e76006c25b401d8012169c24d808524a60cec1918077017e422432d84d90b661684169927f03ae039408682f10b9e172c04b82c70c3e16d400e83d307220ffa072c613027e008c00c802d08fa01fc1bb843701c9021632d8621122e127c09e40098f5a002432d85ab010a0d8c84484d312c503d61b3836f0bb5021684484d9010a2f340d98568810b42242b1808481bb245c09e8e830289021632d837108de0da437140838242335a004c01f0b4a4224004804b89a612b2018c0e90d1d00262d280832112196c00f81f1130e00c40048325066a09fc1888a8103be042c0dd81d508660e640f040098106169401889870cb6002425e82d905d6485439182430352494a004d0890106169401884430cb607c4133801f044e0b4c004810b03761bfc94581d5086636e41cc83d90916012c19d824301e9012e30383390332067414385e3087d002632d81f104ce1694113801f05a6012c19d8243049a11948f3832902fe064c07a848b0012267a025c65b03e2099c2d2822720ca0ce40c4826307ae0e6c122808500960bbc146841f01b9012e0d5827e8063261c32d81f10b4a422408882ab06460c9419a83330aaa00c412782dd0c7e11c40254083803e169464880832112134c159409d803e12b2041c01f0b4a261c0e788aa808f0c0c415401f82e2011c00f8083012b0ac45864047803e020c0b88913031a293402389dd013a068c03692010a764a443a387510eb61b842df82730772025404d90a315f5068e0c6809d0346199475f85eb07a21b1c26890f88347007c02385570b5906360b88083003e454a0b8c18d013a0c0c0418047003e24e400f80470106238c4e0811b02e227040f689fb04820a5437885390e9a28d443586651d7e17ac1ac86d90d8d0636023801f01060c0c50f4171946e01844fd414b86062b9a070c303166d027600f80470aae16c200fc01f013a196c33884d70f66027432d867109ae43d40b8814b013a196c33881a302e1027600f8017042a)))) (q (q (q (ReplayFast.packedGroup 6 0xaac05180210e622874876839507f23f940ae858c8043199406d820d06fe0fe41548fe50bba17f42c6400180060024011812b004202ac88480151baa049c1df803b01021acc05a80a9000202cc0a5830300e621b448940ab800604ac0938015077e002401d80050156062400080b3060644bc57d40ab838210ec055840909c6417c1ed83390ead02ce471809b141d008e00480150046025649c83030129008e00180230042020c12a8002813b10ec1b583f921da42e4499408381b60cec1918dd5019e10e4299402386720cd40048005002a000c0df80210382020402983e1010600ec0118003038206fc04e84390a5a033c23c8e8105350276001800500a60f840e08009010200543138289207e00ec04e86cf0ace3a4c068847c813b100c017408380762774471811b141e026c00083350672008e01182eb200e43ec5384053838210ec1b583f9015642e40274021802a00242d74015802a000c029800903c6014c3b34015800600142d0859700120054106873121ea196c1998083051e1b0c01080ea802b422487a865b0a5a0cd400a814d03f2015c1bf83f8802b422429681bf0b2e43d432d8335013a0ca41a1814d07f2401c8fa80cd06de03d42b19245002a1a3a04ec2db21e615a400c8e9302190016004801f000a000c00f8053013a02cc181879e8167141446f40ab88760a24157409d942e0c0c582405d89a2017204bd26907320d4427540878f3a3e8a004c0030012021c2cc812b21ea138c20240878006002487a801f133a04ac05940098012168c00485a7003e267405980090b4e007c62b8cfd0b3a350c1c08c010006267454a8b410572036c08d808707c2328404d8001021639c41cc8e4502de389c68f40878f5a167415c80db0b4e0a6415d831507560c8c1894009813a166400185a50012104c20287ad00b6021626d83bf0616049c04b405b8a8e2cf2004c5990b4a1eb400483ef00b60a447138169010e141c4d389a3126a244c04288f8810f2bec5f58ca514ee32a4042c2c31095016e2d2800907de11644d987ad07c216642a388b306b615dc15b80db010a11f423c8359094e016c4a389a312f626b44ad85d902da130438d877080b7141c60d8afb194a29dc64183810236016a042c123004600ac008405b88fa0004770856704de3b3a004c7ad0b321694033836b055601ec8259229009e0a44303826708e2002402d80868013251c4d389a3126a25ec00488f880b7181c14884fb00b62c745428d071a022fe467682570a820b0c80580c7030e3e7a02dc4fb0522181c1559229010a02ac27583b9018e037402d8c5d153630146a88257201216f41cf8fa880b7016c1c08ae717c2318c1618257214e12142e040dd9f62063c0c38e771f0a032684e8e70818f1e848ac405b80b62a7c88b8754815734a45338d25188600245fe409d8006007c3d6809d0f6a049c055859f132102ce2828cd481571eb405582e509b60c2c04b40ab803e25cc37c88410f5a06141a08399015614144cd899f0c0e02ac28289411e1e2662055c6071846334c4b68f0c813b007c0298b411a9633f44ce805f0c9a13ec2838d1f194230040e782c31a922b8c2eb85a904be0c5c3e98678812f0a443038efc810f31ac6868d5715460e04806408598ce2a846848d55180e3564004c381001101ee1b5904b0f5a151c0fe8a2b002207dc06480230bcd016e5428a6f1536299c05c81cf153d00ee06389c0800b01ec5194003807600140018309015500ee01d8003000a0c1c56e403b8f5a00ec2d18003000a016c1838ae880b700ec2cc8003000a016c5728ae10bb213348bd85251c49016e1838002807f19b43c5869300b500ee002801f0d19000e0028003189a001400184e080232d3c3b58a2a800b00ec0028011060e162a008c0110b46001400f80dd00750046002803b00220c1c59a40058f5a00ec042803f000a025c1c3803b0b2a038c2904085807600441c6803f810a168c0088085000a021c01f80b310a5021e0088858810b00ec00f8501001f0c1c48540058076003c1c38003010e003c01d809d010a0014367914909ba048c76f409d8076003c29040878076003c00f8b8f060a0f3a007c00f0b46021c04e405f80be2d0a043c08700060452043c01f1155003e01d8011001e021c27e8765060a2c2a043c01f002200ec00780e1010e1324021885881c328c41828b3e810f003c00185ae801f00ec008800f0b32007c0cb400f802200ec0078003010e03c41838148810f004401d800f000613fc26e808700ce3302043c30715f1003e26491dd0cda1e0c39b90370f161d6400f8d4d1a8233ec18d9127211a47cc1c084ff0396351c18b8d1d193e08140078086807700ec00180111a7603940708a2c81cb000c00f85a31a6500ee001803b22a5038e22f86670ffe0d4c82f810d0aee179201dc303007501de3bb91268077000c50f8003002214044d48003003e168c4ce401180ee0c2403b800301c201dc001842909fa03940718c79002229fc58682a703ce18743b786dd1ed209444c985470075038e00180770852038c22c80e515220a9c30e876f0dda454c0f39151076e0dac374847c81cb089c30985b081c7000c8b240c786062932051c459014501ee1818b4080ef000c03b807b145a0c1c4e940878cfa391c01d831702d5010e22c86650a8a028c73c804280f7) (ReplayFast.packedGroup 6 0x7b455d401f89f624aa00bc0012305005604080f3249500461cd8399017e04da007c2e9073100267cd867e80030004004800f0b2e00542cc8008801f00040078011002b005418480468023004400080b7002e003c03c80c5018600248a1801f0b4243d43058e69016e031422480c30c1603043fc80170122009c01087e70fca1fa43f787e10fb21f542ef84292029004600080b7002e003c03c80c50182030c3fc80270ff60bac008801503f20ccc1304021857e07e413040158fa20c1c3f640118002009400b80110246031406080b70186003c3fc87fb04da023c04984f10232067c3ef84fb0f45004600080c5018202dc061800f0ff602dc00b8079018200940be400f8002023c00485a50022003c00a812d0256084420240158002009400b8123002200242d280010b46450c06280c30c22005471684df018202dc046808f038620643db80891df90056440887e802300040049143018a030c73485a30c15003e0008025002e048c00080092286168c00a863d0b4a023c04984f10046000406280150c7a00242d2800f002e02dc82d85a3110211f42238533066a002400080c5018602dc06087fb0b4a004417540158002009400b87ad0246005431a80010012450c2d185a5011e024c2788021004703f404240218002031400a8635001216940078017016e416c2d1888108fa111c29983350012000406280c3016e03043fd85a5004a430c008c5670486004200ac001018602dc06280c10ff60bbc012920b0012450c2d185a5001e005407f8084802b005c05b905b0186031406087fb1102111c2998337047e0046046809100ca29c4405400f802e02dc82d80c3018a03043fd84dd00190026000801f0012207418383031182167c3f14009803e000406280b7012602340148025002e2074183830311821f8c2d3800921ea0764224889302520de41f9811f07ca220a004c001002e02dc00f830711820c0c3f1905b10e6169c45f88bb018a030c06088a10ff61944004832921960c5c1938bf1118622f403b8da480130234048823f048629c44014005834213ca001c033137d00063d680030022007c000800500c6002400780650d9e470c0108ed10f0a16243ae859508b217d41ee84eb21fa0ee483780d310ae0a24041862310f500460008195001f007c000800500c6002433580030876003c41c834b08ce1654271801500a6020a007c01f000200140318009000619ac008800f002b136c87c400f80a6375404e820c8013000400280030012003c00a834f0b11005603286cf002a0086253827d0859005600f806300ca1b3c1c691c31da216243c2878b08b24524021875d0eb213ac2da90fd00e20734922835b209e4a8c19e400f80020654004c00500020e3400f80632386000c00780090cce3aec096845f071e034c05a84a71efe1eac1518f0b01b62292004c00f003e00040028063000619ac00491c3085a3b443c586930cd60ef41a5838d09b6493c00a80d30bae3f0a00ac01d079a17f41fa400f8006007c000800500c6003c008c05d02e9003e001801f00020014031866b02ea002601085ae800b0004002800f0b46019400f803b0011003e00180050572036c000866b003e10ec2d1859d00be051c18a80cd064601ac018833a800b0014000800f00ce008c0018001000a0194008800f00ce07dc0fa81a50cd6166426d830b012e115414b87850f161d743ac801500e21f0a00ac66b09b6166403281f50a8e28ac05e84470ace02bc217401180060004002800f00ce01941a78599061e004402c84a7052e1e143c5875d0eb201c41b0850712f200544384071860e0eec13a854f00da02e40b18abe802316640fb81f5034a151c6fe80110b6a040c2b385e680cf019400f803b908245240c5400f800200140ca4009803e1f3a002c0050012003c011c59909c5003e00180010cd60014004800f077a0d2c365859900b6181c011833b0646177446540238d96070419a80cf04260cf425182a0801f000c00080050012019c1b581cf0b32129c752830f052e031c6fe878b07721d6400780b1038a00561838b4715ca449c036400f861e129c1b5800f060e2c5c01f806c801f129c14b87850eba003c1839224801f0a5c3c586930eb21e143ae800f18b2186443b9098801f0c1c0368703224e2b2a004c005042e007c0008015001214140074015803e000437a81970cd6017c002800308b21abc0e79235094e3b4433b878b0eb2005413c825e802b0c1c1ba8b3a800b000c000800502560842002c003000a00042cc821106d601ec1558fe5009e3f3c871820c800b00140004009860e2c12002c01f060e242c27d8b2280031eb400080050b2a000c00480050002008c01d801500e2104c50e87310a8a025444d90970d9e43b47cb817b07f20fdc096843d07d20f6a04ac54506de0d9c07a862f08c20ccc10d8e8280e3001400085450046000c01d801508c6036c0bd812d080900ee2a28f01063e115c085862e804700040028595000600140048015012a000401083450006002400a8095000a000403880db00421514332803b00460cec84b86cf1e5a028c1918f7d027e059c1e1860d0b2643ec35940718006002400a8095000214cc00180050012005401dc0db0a8a008c367813f0ace00ec23e8577024500ee19a80d0804715141c581af11350086332807106d6)) (q (ReplayFast.packedGroup 6 0x18a405b81c7006a171205bc0c70b6e18a405b85310192136c092838881931eb429980c70b6e023c0798527024e1aca063c0b701621a1a05bc5330162393c31180f902ba163c34d8de3088d02c606580b10a66104414540b181960a2c20c81b4815b000420540218042298a04dc5d903b6468430b408b8a1e116475280c910e900d620b803480ef362c2448d7280eb168c2d0803a80b7296c4e289b103da27b2023c1d9003900860108bc0801f00ec03a8b410b462b445a980011576003c5ab80751682011c205859900f624fc062879700da1bdc87280af00b60e8a023c04700ea2d040008abb001e2d5c05b8ad10632168c5a984270b3204cc03d4075815e01d40008abb001e2d5c56884fb1656141c02480b680eb000455d800f16ae2b4418c82c500da483c29d81550bae177c5a9859d00f5003e8a9808b00ea011c41580011576483c04d80af0a0a01dc24e8b1d0d4a04d4053807b0b52003c1c082cb1e6a080c34240a7838206fc30281d3019d026e0008abb15a20b1403a920f22a6022c5a0806d0a76102c04d90510d0202bc2828077093a2c744cb81351e2a05840ac8d951d0e269412690dd0371026e15c833b062e106c239407580ea071c03d4075811615ac03a91530136029c19d84730b51029e15c85a8813717b42d440759056026c5a982b9202e17b407b80750d09026e2b5808b0c2616a2045c09b0b462d4c2cc807b018e02b4000840b008e2aec06692450c02022c58e86a501a204d425c8381044a182412181b90162412c73c80a6811720ac0459152819b026c2d18b530b3201ec063882b000205cc06680d10302022c94389d906910346023800115762c7435288b3026a0e0479582d5066a0b5a066c09b0b462d4c2cc807b018e011c0008abb049a09242e8921d03fa197c00d802b035a2c743528123026a0e04747815b1b31031e000840b157601b456880c584ae031204dc59900f6168c000840b16a62aec568809b00da483c062409b8b32000403d9153008e20ac55d808b163a22cc09a83810136056c0ac8db31b8e3c6204dc001008e2aec41585a30b3201ec8a9808b163a04d40638381016222cc05780ad15a2026c1e58de306d639e459580c30eda05bc74781051e11026e0578001081602dc2a9809b10d238c2045c0af0002102c24e8637077e049c05b85530115031e26284b900ee127458e40c5858a194c2a085d502c6453c0aa40c3a4ca469c23e40c180021a844f140bf800201448e6400b8002002c5eb4047808e2b9a03bc077161902de000915d15f500ee00082cf24320004167803a8047117471b401f8002141c5c5801f004502d651c8aa92106022a059cf5102a2053c6fc90c51f5d02c626d83bf024e004477a40af815e0be41808912815f0004495830711f502ae08e811b155502a6482850515fd028e282890c813b04bc4674095955a2af428b8aae8127000441140918a0a279a047d217234e13b2046c9cf03d22902044c42901ad01264c58048806f0a9c0f484a0803b00740468852803b00742e98037075231bc4b185d90bae20dc0ab88c8803b000400e84ad006e0ea43d380891192041c497864f06321b52044c001006e0ea44b187a718de24bc024c64f063219e43cb86f71ec62274872401d80021e9c01b83a90c9e258c6378107125e0c6400e86790f2e1bdc7b190e5009209440b4820b1191007663789630efe00dc1d480010f4e174c00e88c90bae214c2d182f70f7d00de3bf803700020bdc3d340378f7e023c00084ad00a200dc32a877f12c6167c04882f30111024641b80010f4e194c2f0808d10a631bc4b1810703da2d542e984e516f9023e3df877f00021e9c2d282fb006d023604684ad01be168c3df408d8efe0004028803700021e9c17b85a70f7d022604484fd0a0a25c2044cb3312bd0216016926f1d4a0f4a041c8d70236273203dcb4900020be45e4407987da410c13b84430dca0dcc93787fd110901de00082f9173101c625c908a80d30bf417c89ce802300448eb83991d5200b40a08a0c80cf006c35f406597a601445df4013802600043544047860e000417c8b788027000400980470b3e0192023c0010026017c02380658d422722023c5a515be019c5708001154e01ac3a3889706b2011c56e88ff0a0a201456b40478a0223fa009c0010026017487a81d905f201945b8403180020c0c1ef401380be000418182f9105e20c44f1859f0b4a2dd40348b730ca22dec29c85d900263e8c02388950ade1d1c2428fd716b1004e2ec85390ca21e5c3cc879b0e921d2c3498895115a15c430c82cd03ca07bc1c280310ef2004c364406b8bb2193c81b87531b4a0b543d740678b4a2562032c4fd16d5017e02f8ae480c714ec0f682d11f221a2c375405f80020be45bb405d95b2017c618800100ba2db450082fb0b4a30e202fcbdd0aae01a461d805f1866000402e8b6d0d52280418c8a6b03da49442d38c3680bf2b6402f8a0100022db417d859f1871017e56c805d80020bdc5b64059874e3f641d883a51b89014e25c91d2808f2a9c0f68a50808703bc725403b93e60be44ee40339bf212046cc403184f608a4457402980020142011c02316c9007e00f892a804f0f047d1401f8a0a007c5cc81cf1761008e5e780231732095c2eb801f176237f41dc85bd0ec61bec55d86d12529008e282892a8043) (ReplayFast.packedGroup 6 0xbe430980070ce218cc31a824720ae196484480230702009402285a50ad211dc12d909707323bd477b8ee90c1e09741e440458c6a11dc3ca402f8a0a2e42012c0050702176417c86710c82422428c84c7050a0d7c28b8a571172294a011c2f9000a001c32c908900462e8429c8a5503da0a545ae402385f2196484485a5001b0c0c4f440058ce218d4002804f0046091c844800d0b4e011400685a10b4e0d640118007048e42240128023001a16848448247000e00141ac802f05ee160a022ca5d05ee26f2012c9ef004a28ba006c0050046091c844800d008a2ed417b8a28808b091c00685ab000a19c431a824709fe0074280928512a900361ac80050046001c33886410c6a091c82b865921121694017800d19f235046a280370a2210a427f91df09ea327469f8e471a350036006886b0f622a5c27f84f514ea391c544400d801a07b4026400d8ea21bcc3a787430e8e40dc1bd82d104820b04009883b17462f2c5e384290cf6144428a91af01b20032017cbb51a5e2a3c012c2c103da4082006c4b10a55001600686710c6a001408c847700aa008c12386592112048c0159281005e16948eb81910a6202e4012804505f22ef2022c045009b0be452e404583da01640094025800a19c431a802f004616940c88531017206fc08c804d08ee0154091802b2502009400683590082001c3208633048e415c844841d086a01e408486cb0502099c031804502a62a62031c153152501160228bcb1aa62a741608062808b0a0c4d084fb1a4500be01186710c6a001423b811900aa048c0159281001a091c84490df044200bc13083390a6a021c022402f85f227ba006c6710c6a00142d090f90321001604190f90146049c2d085a703f6001c32c9089000a1a94006400587ce0cec0178fef0009028e2d380148107020c011824721120be45e340838046091c84480a30b4a031c0418b92818f20a428280c68147184c01186710c8218cc12390570cb2422405180cf0a0a032c4928975134223dc16091bc8147008c3388635048e028a067c2470e59032e397850509ee2cf44c140a392ce334c5f984fb197e028c66c806114f9028e723872e8047028c1238b070082008c57040418cb2422422e4023848e010406580cf21122ad40518b070ce218d408c847700aa19640918191026a12e40158441148e0134793802301aa09bc78e83391e75010606780a3048e2c1c33886350232422455a80cb0cb2169457089d7002a0102067c009048e0336280890c8197091c32c8b168147091c05140c981462c1a063c2f711c1020e17b8a18800f032c00382470335001e0638659000e020c06485a70196284417b8afe819319640418007018e19c408b863520ae11e457f8cb90192169417b8a10819332d402e8cb100520c645f64083800e045c04185a70b4a032400986710c6a091c82b86590702033408c8edf08f6002421091d7096240b2066cb0f16162c141a3809b1d860022064c2f9018d020e00380cb01060bf40634007818e415c06480cd0242001c17b88e4800f03240668121019e031c16084690ce2190482b85a51292001c29c898e819f415c32c897c819b032482b846913010326063811f01920bf428288ce8193047c06485a70b4a047448888ff12160d7c28c40c9823e19642828904818f032408f80cb2112031a065c6710c6a472a064c671022e18d423c90891556141406440c7818e246a064d08911f5031e84480aa81870ba41ca40b9a18a03bc098905a800b0dcc00240518b4a02e201ac0511776167c5da8539006a0a5408d892081730c0c4f540b789a60072058c64b08524602014c0291b49021e1f58e6d0b5501c62298517010e01c2053c0010d41024e0498b52809b01344a9405780ae121a04fc09f000227c204fc2f913b5021601889c880eb00dc03a8012806f004c0008b7315be0bec17b8c570b4e280a014c5390bb21e5c3cc879b0e921d2c3498897115a0e7c30b4009814e274c0008029166e16940238029166e2b7459780b10cde129c0428b310a722ac458984d9070204d404f8009096a00dc1ac81bb0ab23a3c3a7815b021d00de01a80371e8a0d74578808b12122c840d8816f1e11027e56e808516622c4c1c08b2f0a72027c59a803716721764142925f0842073c57840b1810a2cc4558809f166a00a459b90570cb22ce458985190702007425c813506b200440618f50814f000417e8ab0810b00a459b859f010900de0538029166e291404f8b350162274c0368035006e165c59740b180522cdc2cf80a7966200a459b809f166a01b45228add006a058c3af874b003a02e40ec8b12813f00a459b85a7010b000455882fd13a501be73287c1127900a60428a4500de01b40008ab100522cbc17f8b31013e168c59a409f818a00d2037d14d00522cbc8af806f0071021604280010b320bfa042c029165d01be1b5801c802f005c0074035806a2b1a027c477003901069328f74806b000417c8b5e805b393c0588035037e180c05381c1055a0a2c06784e70d061a142fb86010c6a13b40378041005a0f54042852f09b6013c2d44085816200d4727860303821a0c31a84ed0082006403787ad055a023c296905b001900d605885310a6602dc86d809f0cfe1054342863506561a74275817b1ce218a401580352082491404284da816f14cc05880c70176))) (q (q (ReplayFast.packedGroup 6 0x6c280800c804b002c010801d001a000401185a50f95008e0058021003a003400180010a0227aa010c00d00160044001800101221694000802f0236000429c850516b60a540f68a52803b135c003401786ba10048da84c0801b002c00880030002005c46880010b4a007449185a7002643d4000800d094e135c0108b6717522e6c161851a804300040168021023e0d7c22884ba8043000448d401d8b4e004c2d290f50002192c0118539004200742b68ba709ae263c5cb40238002248a010c5d90c9643d400088e9098e247200dcc730069005e0058019002e00442d3801300020034494892d016e011200cc0030002234200bc003000223440059057094e004400085a70b4a004c4918921125213f448d81d90fd616e448e8459069a23a424c89270e320224045400b815e0044183800b0a02005a005c00b00220004183802d07c5002e0008011060e00ec00c85a317a602b4005801f015d0066008830700022f0429c80af00220c1c08d80011782008414a8b648023000c00089c500322ad40088aa68033167c2cc80bf001d004600088fb0022002400c8029000d006600088fb0006271400780bf099e168c0498505155612cc32288fb06d600fc03684fb00722aba008c0010045000e000822706060bf400180e71b4601fc796808121be006c00c80bd017608740bd804b11f5000e11382fd060600ec003800111f6000c01286b3242e029c039886d004e134c26a8011001206dc6bb40278282050c00c80bb0149009617e80c100060bf4181803b000e0004039802b20ca002401384d3002200947d58ab90852361a012c00105fa00ec0038303005627642cd8223004900ae47d802989ae0962012c07305fa000418188fb000600ec003802509aa135c29686a5155a00446bd80770456360c6bc86c706fe02d402b83f2804b01cc001800106060bf4408803b000e2764832802709a600446bd822b045e35e46be81fb07fa1684012402780e60bf4181803b00021a9455680250b36168455a805b03f60e041cd8dc4804b0c0c00482fd00023eac28f8ab8800700ec003800100ce049c23a802503b2135c4ec9065014e39bc10e80c304c2000c3128a22804b134c000926521be019c26b8e6f01da0094000830305fa002447d805b036e165c110803c804b000426b87d705f20c7200ac0bf01590046055891b023e23ea003c005002a00342d08659000e2c5429c85a7139e4224556820700ba415c58f86710c66091c0fd8a41011a0ecc037845b0e8e1d4403687530dc2132c2e985cb04a205cc1388fc505460e8413080431f7d001e00a85a7001a001400382470cb2422401289c500220212012c0150b42169c0069089004a002405181fb05fa2a9c52d8052804b003484482fd0047140447d4015803a003400290572112008c55e85d9004a2acc2d289c5002a3e8c3cd8693234a28e200ac00d0cb242245569057157a0014553834700120e044e28247012a025c00a808f00e600ca012c01d001a415c8448023157a001432c8aad004a00245538ec301350096006905721122af40028659155a0d1c5534023801a0014003824720ae19648448023163e00445744023a11219641238007000a007401180250022004a012c005001a196402e802906322b12011c00d000a001c12386592112008c2d28b15002200da011c01300d2004609a8010803b00740068005000e091c32c9089157204d402f8011870212e40088f5124ca3bd200ec00d0cb22c6a006c01d0ce218d423b800d004a1964844802305f2009a011c00d004a008c02f85a5003a001c844812700560be45df402b9dde0d7c8db4023804a00340114027974e12bc5cb4025803a19c431a86590056009423b826a804b00ac012802703d616842d3801d000e19c431a84770146049c0fd8ecd1af20ebc018402b804a009c0f585a10b4e007400386710c6a11dc09381fb1da9009e2d38659000e007404286710c6a009c17c85a1211211dc09381fb00b63b52013c4c5097211dc50840258b42169c844830305f227b200ec0250b42007401b8659048e475c84485a7000a009c0348ba0804f0e0417c81fb00b612e47ed402585f200740069089177e1694011c303013d00760068005000e422429c82f9003a29840f6829516c5007632c824723ae422482b85a700860be400285390aae0d6400386710c8207ec02d855d0e8e1d443a986f304822d644f08b5d070203ea006c2f9004a008c1ac8005003a00347618098801b1964123802323ae00940028007211201d40068ba1097201c41c08bad1dea023c059400da11219643388007000a008c12391d7003a01d431a85a50ace20cc006804106e2046494281230056088403e833904c22022006c127001a0e0425c8ef4803b009c2ab8025000a4224026801c804f00940118359000a091c32c9089004d013603a834700a22eca00ec659000a422402e8b9f0162142c5ce86af0039011648e83471241009e0228539112e009c04c87470ea622b42928496808b01d45d083471765010e05080431c96426c19d402585f2008c12390570cb242245d480250aae159c03a91d70972001432c905721122ea42ab8075070216944fa8fdb03ce2992012c00520ae42245e18539000e009414a8b66804b07b453240238ce218d482b908905f2008c23b89568047184c00980050bb2) (ReplayFast.packedGroup 4 0xc04007800b0006167c0028523000e1364009800d0012243447e8539069a0b1403681770a7a241a006c00500020be428089048017004c002800105f20c040078003085245c42cf80cd0bb201ac8d140098a020012001c003000a000417c8674800b000417c8301001e00240018005000e135c04e4005800a000417c8301001e169c004800709ae0034036800b16162b0c0628a3e8017000417c8301001e002487a85a70b4a004c002800709ae0034036800b0a0a0044482400d801a000417c8301001e002400384d70b4a005c00a8ac8802f001400082f90602003c00490f5001a001c26b85a7002602a40088ac3002b240c01680491301004628d82c5041d003600082f90602003c004800709ae16942a4800105f20c04007800909ae129c00285a7002643d41fd800d15fe140c576400d801a005c575400d8a36140c203400b8a82194c5648b3f162a1a7c582400580020be4180800f0012167c00284d701910006001800100160034008801513d6167c5da4015801a002c0008501002a167c49240158a020062008c00b001a000c000800509ae004428280150b3e234200ac001124900464f3859f172500360058011060e01ec057803b0b3a00042cc80651782005400f8bd7038e2f3c0308b648017008c01285570022002c010801d0002)) (q (ReplayFast.packedGroup 1 0xbe4180800f000a169c00140058006000417c8301001e1694002800105f212fc00082f9000e0f3c0024007800a000417c8301001e148c023800105f2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27402 : (runProg 6 (evenMask 217) (s27402,get4 s27402 0) p27402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h96 h100 h111 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s27402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4228 u86 86),Z7637,(R u1 Z4 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5129 u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5575 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2866,Z6873,Z2866,Z2866⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4528,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5277 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5722,Z2196,Z2196⟩,⟨(R (R Z3259 u125 125) u128 128),Z7037,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4941 u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5374 u90 90),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5809,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3609,Z7174,Z3609,Z3609⟩⟩,⟨⟨(R Z651 u93 93),(R Z5030 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨(R u116 Z2646 116),Z6740,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3854,(R Z7374 u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4297 u90 90),(R Z7720 u111 111),(R u65 Z26 65)⟩,⟨Z967,Z5156,Z967,Z967⟩,⟨Z2033,(R Z5665 u100 100),Z2033,Z2033⟩,⟨(R u116 Z2911 116),(R Z6898 u111 111),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z270,Z4600,Z270,Z270⟩,⟨Z1177,(R Z5310 u86 86),Z1177,Z1177⟩,⟨(R Z2238 u111 111),Z5741,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨Z459,(R Z4959 u78 78),Z459,Z459⟩,⟨Z1579,(R Z5390 u90 90),Z1579,Z1579⟩,⟨Z2427,Z5827,Z2427,Z2427⟩,⟨Z3661,Z7201,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),(R Z5047 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z5475,Z1820,Z1820⟩,⟨(R u116 Z2703 116),(R Z6761 u111 111),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3942,Z7438,Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4356,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,(R (R Z5199 u86 86) u90 90),Z1002,Z1002⟩,⟨Z2076,(R Z5682 u100 100),Z2076,Z2076⟩,⟨Z3018,Z6923,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2255 12),Z5765,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3470,(R Z7079 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4996 u78 78) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z5854,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R Z7262 u111 111),Z3759,Z3759⟩⟩,⟨⟨(R u96 Z804 96),(R Z5071 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1895,Z5497,Z1895,Z1895⟩,⟨(R Z2745 u61 61),Z6795,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4103 u78 78),Z7495,(R Z4103 u78 78),(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4412 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5219 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),(R Z5702 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3057 121),Z6963,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4916 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R (R Z5358 u90 90) u100 100),Z1381,Z1381⟩,⟨Z2295,Z5784,Z2295,Z2295⟩,⟨Z3534,Z7121,Z3534,Z3534⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5013 u78 78),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1729,(R Z5427 u93 93),Z1729,Z1729⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6715,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7298,Z3806,Z3806⟩⟩,⟨⟨Z864,(R Z5088 u93 93),Z864,Z864⟩,⟨(R u46 Z1926 46),(R (R Z5530 u93 93) u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2839,(R Z6826 u111 111),Z2839,Z2839⟩,⟨Z4164,Z7567,Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u86 86),Z7666,(R u1 Z12 1)⟩,⟨Z938,Z5140,Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z5586 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2873,Z6885,Z2873,Z2873⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4556,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5287 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5727,Z2207,Z2207⟩,⟨Z3318,Z7042,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4945 u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5378 u90 90),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2402,Z5814,Z2402,Z2402⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩,⟨⟨Z657,(R Z5034 u78 78),Z657,Z657⟩,⟨Z1788,Z5461,Z1788,Z1788⟩,⟨Z2652,Z6744,Z2652,Z2652⟩,⟨Z3861,(R Z7392 u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u90 90),Z7823,(R u65 Z30 65)⟩,⟨Z971,Z5173,Z971,Z971⟩,⟨Z2047,(R Z5669 u100 100),Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z6903,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4631,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R Z5316 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,Z5748,Z2243,Z2243⟩,⟨Z3385,(R Z7065 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4963 u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 Z1588 96),(R Z5394 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2463,Z5833,Z2463,Z2463⟩,⟨Z3670,(R Z7212 u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),(R Z5054 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,Z5480,Z1827,Z1827⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6779,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨(R (R Z4060 u78 78) u90 90),Z7463,(R (R Z4060 u78 78) u90 90),(R (R Z4060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1009 116),(R (R Z5204 u86 86) u90 90),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2081 u100 100),(R Z5688 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3022 57),Z6928,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4707,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z5334 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z5769,Z2259,Z2259⟩,⟨Z3500,Z7084,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5001 u78 78) u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1692 65),(R Z5410 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z5858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z7267,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5076 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z5501,Z1902,Z1902⟩,⟨(R (R Z2766 u118 118) u125 125),Z6801,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4116 u78 78),Z7506,(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5248 u86 86) u100 100),Z1077,Z1077⟩,⟨Z2136,(R Z5706 u100 100),Z2136,Z2136⟩,⟨Z3069,Z6977,Z3069,Z3069⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4922 u78 78) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R (R Z5362 u90 90) u100 100),Z1387,Z1387⟩,⟨Z2310,Z5791,Z2310,Z2310⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩,⟨⟨Z599,(R Z5017 u78 78),Z599,Z599⟩,⟨Z1746,(R Z5443 u100 100),Z1746,Z1746⟩,⟨(R (R Z2611 u118 118) u122 122),Z6720,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3824,Z7303,Z3824,Z3824⟩⟩,⟨⟨Z877,Z5093,Z877,Z877⟩,⟨Z1937,(R Z5539 u93 93),Z1937,Z1937⟩,⟨Z2851,Z6850,Z2851,Z2851⟩,⟨Z4180,Z7582,Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4256 u90 90),Z7674,(R u1 Z17 1)⟩,⟨Z945,Z5148,Z945,Z945⟩,⟨(R u71 Z2007 71),(R Z5656 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2877,Z6889,Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4564,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5296 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2217,Z5732,Z2217,Z2217⟩,⟨Z3326,Z7048,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4949 u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5382 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z5818,Z2407,Z2407⟩,⟨Z3644,Z7187,Z3644,Z3644⟩⟩,⟨⟨(R Z673 u30 30),(R Z5038 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1805,Z5467,Z1805,Z1805⟩,⟨Z2659,Z6749,Z2659,Z2659⟩,⟨Z3875,Z7405,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4323 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,Z5180,Z976,Z976⟩,⟨Z2054,(R Z5674 u100 100),Z2054,Z2054⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6910,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4645,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1213 96),(R Z5320 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2247,Z5755,Z2247,Z2247⟩,⟨Z3425,Z7070,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4971 u78 78) u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1605 u93 93),(R Z5398 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z5840,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3691,Z7227,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z745 71),(R Z5058 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z5486,Z1836,Z1836⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6785,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨(R (R Z4076 u78 78) u100 100),Z7473,(R (R Z4076 u78 78) u100 100),(R (R Z4076 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5210 u86 86) u100 100),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5693 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6937,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R Z4906 u78 78),Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5338 u90 90) u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,Z5773,Z2269,Z2269⟩,⟨Z3506,Z7089,Z3506,Z3506⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5005 u78 78),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u65 Z1700 65),(R Z5414 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z5864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3783,Z7274,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R Z5080 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z5505,Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z6810,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z4128 u90 90),Z7517,(R Z4128 u90 90),(R Z4128 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4487 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5258 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7003,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4929 u78 78) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u92 92),(R Z5366 u90 90),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5796,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,(R Z7149 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z615,(R Z5022 u78 78),Z615,Z615⟩,⟨Z1758,(R Z5447 u100 100),Z1758,Z1758⟩,⟨(R Z2635 u52 52),(R Z6728 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3828,Z7320,Z3828,Z3828⟩⟩,⟨⟨Z885,Z5099,Z885,Z885⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5544 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2855,Z6858,Z2855,Z2855⟩,⟨(R (R Z4189 u86 86) u90 90),Z7598,(R (R Z4189 u86 86) u90 90),(R (R Z4189 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4276 u90 90),Z7706,(R u65 Z21 65)⟩,⟨Z956,Z5152,Z956,Z956⟩,⟨(R u71 Z2019 71),(R Z5660 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z264,Z4582,Z264,Z264⟩,⟨(R u71 Z1171 71),(R Z5304 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,Z5736,Z2230,Z2230⟩,⟨Z3353,Z7054,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z451 12),(R Z4955 u78 78),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1566,(R Z5386 u90 90),Z1566,Z1566⟩,⟨Z2420,Z5822,Z2420,Z2420⟩,⟨Z3653,Z7195,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),(R Z5042 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u100 100),Z5471,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2696 116),Z6757,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3883,(R Z7420 u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4344,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),(R (R Z5193 u86 86) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2064,(R Z5678 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z6916,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4675,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1226 96),(R Z5324 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u12 Z2251 12),Z5760,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3446,Z7075,Z3446,Z3446⟩⟩,⟨⟨Z535,(R (R Z4992 u78 78) u100 100),Z535,Z535⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5402 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2509 57),Z5848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,Z7242,Z3718,Z3718⟩⟩,⟨⟨Z773,(R Z5066 u86 86),Z773,Z773⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6789,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4088 u78 78),Z7478,(R Z4088 u78 78),(R Z4088 u78 78)⟩⟩⟩,⟨⟨⟨Z87,(R Z4400 u93 93),Z87,Z87⟩,⟨Z1044,(R Z5215 u86 86),Z1044,Z1044⟩,⟨(R u121 Z2115 121),(R Z5698 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z6942,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4912 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),(R (R Z5354 u90 90) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5779,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3522,Z7094,Z3522,Z3522⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5009 u78 78),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1712,(R (R Z5419 u93 93) u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5869,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7291 u111 111),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z853 65),(R Z5084 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1922,(R (R Z5521 u93 93) u100 100),Z1922,Z1922⟩,⟨Z2830,Z6814,Z2830,Z2830⟩,⟨(R Z4144 u100 100),Z7547,(R Z4144 u100 100),(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4508 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1132 7),(R Z5269 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5715,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7022,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4935 u78 78) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5370 u90 90),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5802,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩,⟨⟨Z625,(R Z5026 u78 78),Z625,Z625⟩,⟨(R Z1762 u100 100),(R Z5452 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2642 116),Z6734,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3835,Z7337,Z3835,Z3835⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5111 u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5557 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2862,Z6865,Z2862,Z2862⟩,⟨(R (R Z4200 u86 86) u93 93),Z7607,(R (R Z4200 u86 86) u93 93),(R (R Z4200 u86 86) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4232 u86 86),Z7639,(R u1 Z5 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5132 u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5576 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,Z6874,Z2868,Z2868⟩⟩,⟨⟨Z194,Z4532,Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5282 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z5723,Z2198,Z2198⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7038,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4942 u78 78) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5375 u90 90),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5810,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3610,Z7176,Z3610,Z3610⟩⟩,⟨⟨Z653,(R Z5031 u78 78),Z653,Z653⟩,⟨Z1776,Z5457,Z1776,Z1776⟩,⟨(R u116 Z2647 116),Z6741,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3858,(R Z7380 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4298 u90 90),Z7798,(R u65 Z27 65)⟩,⟨Z968,Z5165,Z968,Z968⟩,⟨Z2036,(R Z5666 u100 100),Z2036,Z2036⟩,⟨Z2914,Z6900,Z2914,Z2914⟩⟩,⟨⟨Z286,Z4608,Z286,Z286⟩,⟨Z1182,(R Z5312 u86 86),Z1182,Z1182⟩,⟨(R Z2240 u111 111),Z5744,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4960 u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1584 96),(R Z5391 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),(R Z5049 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5476,Z1822,Z1822⟩,⟨(R u116 Z2705 116),Z6764,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨(R Z4052 u78 78),Z7455,(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4358,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1003 116),(R (R Z5200 u86 86) u90 90),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z2077 u100 100),(R Z5685 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3019 57),Z6924,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4692,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R Z5330 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z5766,Z2256,Z2256⟩,⟨Z3489,Z7081,Z3489,Z3489⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4997 u78 78) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5407 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z5855,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3762,Z7264,Z3762,Z3762⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5072 u86 86),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1897,Z5498,Z1897,Z1897⟩,⟨Z2757,Z6798,Z2757,Z2757⟩,⟨(R Z4108 u78 78),Z7496,(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u86 86),(R Z5220 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2125 121),(R Z5703 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6965,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4919 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R (R Z5359 u90 90) u100 100),Z1384,Z1384⟩,⟨(R u46 Z2296 46),Z5785,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3545,Z7122,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z564 12),(R Z5014 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1735,(R Z5428 u93 93),Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6716,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3809,Z7299,Z3809,Z3809⟩⟩,⟨⟨Z871,(R Z5090 u100 100),Z871,Z871⟩,⟨Z1928,(R Z5533 u93 93),Z1928,Z1928⟩,⟨Z2842,Z6833,Z2842,Z2842⟩,⟨Z4168,Z7569,Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4248 u86 86),Z7667,(R u1 Z13 1)⟩,⟨Z940,Z5141,Z940,Z940⟩,⟨(R u7 Z1995 7),(R Z5653 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,Z6886,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4560,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5290 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z5728,Z2210,Z2210⟩,⟨Z3319,Z7044,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4946 u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R Z5379 u90 90),Z1458,Z1458⟩,⟨Z2404,Z5815,Z2404,Z2404⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩,⟨⟨(R u46 Z661 46),(R Z5035 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1789,Z5462,Z1789,Z1789⟩,⟨Z2655,(R Z6745 u111 111),Z2655,Z2655⟩,⟨Z3862,Z7398,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4308 u90 90),Z7826,(R u65 Z31 65)⟩,⟨(R u28 Z972 28),Z5175,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2049,(R Z5670 u100 100),Z2049,Z2049⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4636,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1204 u32 32),(R Z5317 u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2244,Z5750,Z2244,Z2244⟩,⟨Z3386,Z7067,Z3386,Z3386⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4964 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1589 96),(R Z5395 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2479 u64 64),Z5835,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3672,Z7220,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z736 71),(R Z5055 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,Z5481,Z1829,Z1829⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6780,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨(R Z4064 u78 78),Z7468,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4368,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1012 116),(R (R Z5205 u86 86) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2082 u100 100),(R Z5690 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3029 57),Z6932,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4720,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5335 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2260 12),Z5770,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3501,Z7086,Z3501,Z3501⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5002 u78 78),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u65 Z1694 65),(R Z5411 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z5860,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z7268,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z823 1),(R Z5077 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z5502,Z1903,Z1903⟩,⟨(R (R Z2767 u118 118) u125 125),Z6802,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4120 u78 78),Z7508,(R Z4120 u78 78),(R Z4120 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R Z4476 u100 100),Z141,Z141⟩,⟨Z1079,(R (R Z5249 u86 86) u100 100),Z1079,Z1079⟩,⟨(R u46 Z2154 46),(R Z5707 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3071,Z6978,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u92 92),(R Z5363 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5793,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3563,Z7146,Z3563,Z3563⟩⟩,⟨⟨Z602,(R Z5018 u78 78),Z602,Z602⟩,⟨Z1755,(R Z5444 u100 100),Z1755,Z1755⟩,⟨Z2613,Z6723,Z2613,Z2613⟩,⟨Z3825,(R Z7304 u111 111),Z3825,Z3825⟩⟩,⟨⟨Z879,Z5095,Z879,Z879⟩,⟨(R Z1947 u54 54),(R Z5540 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2852,(R Z6853 u111 111),Z2852,Z2852⟩,⟨Z4182,Z7583,Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4260 u90 90) u93 93),(R Z7675 u111 111),(R u1 Z18 1)⟩,⟨Z948,Z5149,Z948,Z948⟩,⟨(R u71 Z2010 71),(R Z5657 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z6890,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4568,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5298 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2219,Z5733,Z2219,Z2219⟩,⟨Z3335,Z7049,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4950 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5383 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2408,Z5819,Z2408,Z2408⟩,⟨Z3645,Z7188,Z3645,Z3645⟩⟩,⟨⟨Z705,(R Z5039 u78 78),Z705,Z705⟩,⟨Z1808,Z5468,Z1808,Z1808⟩,⟨Z2665,Z6750,Z2665,Z2665⟩,⟨Z3880,(R Z7408 u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,Z4332,Z35,Z35⟩,⟨(R u28 Z978 28),Z5181,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2055,(R Z5675 u100 100),Z2055,Z2055⟩,⟨(R u121 Z2955 121),Z6911,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4648,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1215,(R Z5321 u90 90),Z1215,Z1215⟩,⟨Z2248,Z5757,Z2248,Z2248⟩,⟨Z3427,Z7071,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4972 u78 78) u93 93),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5399 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z5841,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3696,Z7229,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5061 u86 86) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u52 52),Z5488,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2719,Z6786,Z2719,Z2719⟩,⟨(R Z4080 u78 78),Z7474,(R Z4080 u78 78),(R Z4080 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4388 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5212 u86 86),Z1025,Z1025⟩,⟨(R u57 Z2095 57),(R Z5694 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6938,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4909 u78 78) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5339 u90 90) u93 93),Z1341,Z1341⟩,⟨Z2271,Z5774,Z2271,Z2271⟩,⟨Z3517,Z7090,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z555 12),(R Z5006 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1701 65),(R Z5415 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z5865,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3784,(R Z7275 u111 111),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z5081 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,Z5506,Z1919,Z1919⟩,⟨Z2825,Z6811,Z2825,Z2825⟩,⟨Z4130,Z7518,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4492 u100 100),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5261 u86 86),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4930 u78 78) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1392 u92 92),(R Z5367 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5797,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3570,Z7153,Z3570,Z3570⟩⟩,⟨⟨Z620,(R Z5023 u78 78),Z620,Z620⟩,⟨(R Z1759 u100 100),(R Z5448 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2637 u52 52),Z6731,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3829,Z7326,Z3829,Z3829⟩⟩,⟨⟨Z888,Z5100,Z888,Z888⟩,⟨(R Z1973 u118 118),(R Z5546 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2856,Z6859,Z2856,Z2856⟩,⟨(R (R Z4191 u86 86) u90 90),Z7599,(R (R Z4191 u86 86) u90 90),(R (R Z4191 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4284 u90 90),Z7712,(R u65 Z22 65)⟩,⟨Z958,Z5153,Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5661 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6895,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z267,Z4584,Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5305 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2235,Z5737,Z2235,Z2235⟩,⟨Z3357,Z7055,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z452 12),(R Z4956 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1574 u32 32),(R Z5387 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2423,Z5823,Z2423,Z2423⟩,⟨Z3654,Z7196,Z3654,Z3654⟩⟩,⟨⟨(R u7 Z714 7),(R Z5044 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1816 u100 100),Z5472,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2697 116),Z6758,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3884,Z7428,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4349,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2070,(R Z5679 u100 100),Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z6918,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4676,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1227,(R Z5325 u90 90),Z1227,Z1227⟩,⟨(R u12 Z2252 12),Z5761,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3447,Z7076,Z3447,Z3447⟩⟩,⟨⟨Z538,(R (R Z4993 u78 78) u100 100),Z538,Z538⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5403 u90 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u57 Z2512 57),Z5850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3722,Z7244,Z3722,Z3722⟩⟩,⟨⟨(R u12 Z776 12),(R Z5067 u86 86),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6790 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4092 u78 78),(R Z7483 u111 111),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5216 u86 86),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z5699 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6951,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4913 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5355 u90 90) u100 100),Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u100 100),Z5780,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3524,Z7101,Z3524,Z3524⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5010 u78 78),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1723,(R Z5421 u93 93),Z1723,Z1723⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5871,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z7293,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R Z5085 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,(R (R Z5522 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2833,(R Z6815 u111 111),Z2833,Z2833⟩,⟨Z4152,Z7548,Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4516,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R Z5270 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),Z5716,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7023,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4937 u78 78) u90 90),Z386,Z386⟩,⟨(R u28 Z1398 28),(R Z5371 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5804,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3596,Z7159,Z3596,Z3596⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5027 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1764 u100 100),(R Z5453 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2643 116),Z6735,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3837,Z7347,Z3837,Z3837⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5113 u93 93),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1977,(R Z5559 u93 93),Z1977,Z1977⟩,⟨Z2863,Z6869,Z2863,Z2863⟩,⟨(R Z4216 u86 86),Z7613,(R Z4216 u86 86),(R Z4216 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4235 u86 86),Z7654,(R u1 Z6 1)⟩,⟨Z917,(R Z5134 u100 100),Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z5579 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,(R Z6882 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4535,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5283 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z5725,Z2200,Z2200⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7040,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4943 u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1409 28),(R Z5376 u90 90),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5811,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3611,Z7179,Z3611,Z3611⟩⟩,⟨⟨Z654,(R Z5032 u78 78),Z654,Z654⟩,⟨Z1779,Z5459,Z1779,Z1779⟩,⟨(R u116 Z2649 116),Z6742,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3859,Z7382,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4299 u90 90),Z7799,(R u65 Z28 65)⟩,⟨Z969,Z5168,Z969,Z969⟩,⟨Z2041,(R Z5667 u100 100),Z2041,Z2041⟩,⟨(R u116 Z2923 116),Z6901,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4624,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1186,(R (R Z5313 u90 90) u93 93),Z1186,Z1186⟩,⟨(R Z2241 u111 111),Z5745,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4961 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u96 Z1585 96),(R Z5392 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u46 Z2456 46),Z5830,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R Z5050 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5477,Z1823,Z1823⟩,⟨(R u116 Z2707 116),Z6773,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨(R (R Z4056 u78 78) u86 86),(R Z7458 u111 111),(R (R Z4056 u78 78) u86 86),(R (R Z4056 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4360,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1006 116),(R (R Z5201 u86 86) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2078 u100 100),(R Z5686 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4695,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5331 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2257 12),Z5767,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3491,Z7082,Z3491,Z3491⟩⟩,⟨⟨Z545,(R (R Z4998 u78 78) u100 100),Z545,Z545⟩,⟨(R u1 Z1675 1),(R Z5408 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,Z7265,Z3763,Z3763⟩⟩,⟨⟨Z811,(R Z5073 u90 90),Z811,Z811⟩,⟨Z1899,Z5499,Z1899,Z1899⟩,⟨Z2758,Z6799,Z2758,Z2758⟩,⟨(R Z4112 u78 78),Z7497,(R Z4112 u78 78),(R Z4112 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4420 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5221 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),(R Z5704 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6966,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4920 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R (R Z5360 u90 90) u100 100),Z1385,Z1385⟩,⟨(R u46 Z2297 46),Z5787,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3546,Z7124,Z3546,Z3546⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5015 u78 78),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1743,(R Z5429 u93 93),Z1743,Z1743⟩,⟨(R u116 Z2590 116),Z6717,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3822,Z7300,Z3822,Z3822⟩⟩,⟨⟨Z873,Z5091,Z873,Z873⟩,⟨Z1931,(R Z5534 u93 93),Z1931,Z1931⟩,⟨Z2848,Z6835,Z2848,Z2848⟩,⟨Z4172,Z7572,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4252 u86 86),Z7672,(R u1 Z14 1)⟩,⟨Z942,Z5142,Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5654 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2875,Z6887,Z2875,Z2875⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4561,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5292 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z5729,Z2212,Z2212⟩,⟨Z3322,Z7045,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4947 u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5380 u90 90),Z1461,Z1461⟩,⟨Z2405,Z5816,Z2405,Z2405⟩,⟨Z3635,Z7183,Z3635,Z3635⟩⟩,⟨⟨Z663,(R Z5036 u78 78),Z663,Z663⟩,⟨Z1790,Z5464,Z1790,Z1790⟩,⟨Z2656,Z6747,Z2656,Z2656⟩,⟨Z3866,Z7399,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u93 93),(R Z7827 u111 111),(R u65 Z32 65)⟩,⟨Z973,Z5176,Z973,Z973⟩,⟨Z2052,(R Z5672 u100 100),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4640,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,(R Z5318 u90 90),Z1205,Z1205⟩,⟨Z2245,Z5751,Z2245,Z2245⟩,⟨Z3388,Z7068,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4965 u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1597,(R Z5396 u90 90),Z1597,Z1597⟩,⟨Z2498,Z5836,Z2498,Z2498⟩,⟨Z3689,Z7221,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z739 71),(R Z5056 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z5482,Z1831,Z1831⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6782,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨(R (R Z4068 u78 78) u93 93),Z7469,(R (R Z4068 u78 78) u93 93),(R (R Z4068 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4376 u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1015 116),(R (R Z5206 u86 86) u90 90),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2083,(R Z5691 u100 100),Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6933,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4904 u78 78) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1290 28),(R (R Z5336 u90 90) u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u12 Z2261 12),Z5771,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3503,Z7087,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z551 12),(R Z5003 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1695 65),(R Z5412 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z5861,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3780,(R Z7269 u111 111),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),(R Z5078 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,Z5503,Z1905,Z1905⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6803 u111 111),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4124 u86 86),Z7514,(R Z4124 u86 86),(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4480 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1082,(R (R Z5255 u86 86) u100 100),Z1082,Z1082⟩,⟨(R Z2160 u58 58),Z5709,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6986,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4926 u78 78) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1389 u92 92),(R Z5364 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5794,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3564,Z7147,Z3564,Z3564⟩⟩,⟨⟨Z605,(R Z5019 u78 78),Z605,Z605⟩,⟨Z1756,(R Z5445 u100 100),Z1756,Z1756⟩,⟨Z2632,Z6725,Z2632,Z2632⟩,⟨Z3826,Z7306,Z3826,Z3826⟩⟩,⟨⟨Z882,Z5096,Z882,Z882⟩,⟨Z1951,(R Z5542 u93 93),Z1951,Z1951⟩,⟨Z2853,Z6856,Z2853,Z2853⟩,⟨Z4184,Z7584,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4266 u90 90) u100 100),Z7681,(R u65 Z19 65)⟩,⟨Z950,Z5150,Z950,Z950⟩,⟨(R u71 Z2013 71),(R Z5658 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6892,Z2888,Z2888⟩⟩,⟨⟨Z247,Z4571,Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5301 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,Z5734,Z2224,Z2224⟩,⟨Z3351,(R Z7050 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z436,(R (R Z4951 u78 78) u90 90),Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5384 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,Z5820,Z2409,Z2409⟩,⟨Z3649,Z7190,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),(R Z5040 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u100 100),Z5469,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2693 116),Z6752,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3881,Z7412,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4336,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z981 28),Z5185,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2058,(R Z5676 u100 100),Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z6912,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1217 96),(R Z5322 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u12 Z2249 12),Z5758,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4977 u78 78) u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5400 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5842,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3713,Z7231,Z3713,Z3713⟩⟩,⟨⟨Z758,(R Z5062 u86 86),Z758,Z758⟩,⟨(R Z1842 u52 52),Z5489,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2735,Z6787,Z2735,Z2735⟩,⟨(R Z4082 u78 78),Z7475,(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,(R Z5213 u86 86),Z1028,Z1028⟩,⟨(R u57 Z2099 57),(R Z5695 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3045 121),Z6939,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4910 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),(R (R Z5352 u90 90) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,Z5777,Z2274,Z2274⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5007 u78 78),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u65 Z1703 65),(R Z5416 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z5866,Z2556,Z2556⟩,⟨Z3786,Z7278,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z849 65),(R Z5082 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1920,Z5507,Z1920,Z1920⟩,⟨Z2826,Z6812,Z2826,Z2826⟩,⟨(R Z4136 u93 93),(R Z7519 u111 111),(R Z4136 u93 93),(R Z4136 u93 93)⟩⟩⟩,⟨⟨⟨Z164,(R Z4495 u100 100),Z164,Z164⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5263 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2177,Z5713,Z2177,Z2177⟩,⟨Z3231,Z7016,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4931 u78 78) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,(R Z5368 u90 90),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5799,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3589,Z7154,Z3589,Z3589⟩⟩,⟨⟨Z621,(R Z5024 u78 78),Z621,Z621⟩,⟨(R Z1760 u100 100),(R Z5449 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2638 u52 52),Z6732,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3830,(R Z7329 u111 111),Z3830,Z3830⟩⟩,⟨⟨Z894,Z5101,Z894,Z894⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5549 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2859,Z6863,Z2859,Z2859⟩,⟨(R Z4193 u86 86),Z7604,(R Z4193 u86 86),(R Z4193 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4292 u90 90),Z7718,(R u65 Z23 65)⟩,⟨Z964,Z5154,Z964,Z964⟩,⟨Z2030,(R Z5663 u100 100),Z2030,Z2030⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z268,Z4592,Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5306 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u111 111),Z5738,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z453 12),(R Z4957 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1577 u32 32),(R Z5388 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2425,Z5825,Z2425,Z2425⟩,⟨Z3656,Z7198,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),(R Z5045 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1817,Z5473,Z1817,Z1817⟩,⟨(R u116 Z2699 116),Z6759,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3885,(R Z7431 u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R (R Z5197 u86 86) u90 90),Z997,Z997⟩,⟨Z2071,(R Z5680 u100 100),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z6919,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4680,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1228 96),(R Z5326 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2253,Z5762,Z2253,Z2253⟩,⟨Z3452,Z7077,Z3452,Z3452⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4994 u78 78) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,(R Z5404 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z5851,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3754,Z7258,Z3754,Z3754⟩⟩,⟨⟨(R Z782 u32 32),(R Z5068 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6793,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4096 u78 78),Z7490,(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5217 u86 86),Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z5700 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z6953,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4914 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R (R Z5356 u90 90) u100 100),Z1378,Z1378⟩,⟨(R (R Z2293 u76 76) u100 100),Z5782,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3528,Z7107,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z561 12),(R Z5011 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1724,(R Z5422 u93 93),Z1724,Z1724⟩,⟨(R (R Z2584 u52 52) u58 58),Z5872,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3803,Z7294,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R Z5086 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R (R Z5523 u93 93) u100 100),Z1924,Z1924⟩,⟨Z2834,Z6818,Z2834,Z2834⟩,⟨Z4156,Z7552,Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4520,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1137 7),(R Z5272 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5717,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3255,(R Z7024 u111 111),Z3255,Z3255⟩⟩,⟨⟨Z387,(R (R (R Z4938 u78 78) u90 90) u93 93),Z387,Z387⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5372 u90 90),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5805,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3606,Z7169,Z3606,Z3606⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5028 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z6737,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3839,Z7364,Z3839,Z3839⟩⟩,⟨⟨(R Z913 u86 86),(R Z5127 u100 100),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1981 7),(R Z5564 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2864,Z6870,Z2864,Z2864⟩,⟨(R Z4220 u86 86),Z7618,(R Z4220 u86 86),(R Z4220 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4236 u86 86),Z7661,(R u1 Z7 1)⟩,⟨Z926,Z5138,Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z5584 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2872,Z6884,Z2872,Z2872⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4540,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5285 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z5726,Z2206,Z2206⟩,⟨(R (R Z3263 u111 111) u125 125),Z7041,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4944 u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5377 u90 90),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5812,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3613,Z7180,Z3613,Z3613⟩⟩,⟨⟨(R u46 Z656 46),(R Z5033 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1787,Z5460,Z1787,Z1787⟩,⟨Z2651,Z6743,Z2651,Z2651⟩,⟨Z3860,Z7384,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u90 90),Z7808,(R u65 Z29 65)⟩,⟨Z970,Z5172,Z970,Z970⟩,⟨Z2042,(R Z5668 u100 100),Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),Z6902,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z4628,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1195,(R (R Z5315 u90 90) u100 100),Z1195,Z1195⟩,⟨Z2242,Z5747,Z2242,Z2242⟩,⟨Z3384,Z7064,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4962 u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1586 96),(R Z5393 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2459,Z5831,Z2459,Z2459⟩,⟨Z3666,Z7211,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z725 7),(R Z5052 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z5478,Z1825,Z1825⟩,⟨(R u116 Z2710 116),(R Z6776 u111 111),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨(R (R Z4058 u78 78) u90 90),Z7461,(R (R Z4058 u78 78) u90 90),(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R (R Z5203 u86 86) u90 90),Z1008,Z1008⟩,⟨(R Z2079 u100 100),(R Z5687 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4703,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5333 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2258 12),Z5768,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3498,Z7083,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5000 u78 78) u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1689 65),(R Z5409 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z5857,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3775,Z7266,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5074 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,Z5500,Z1900,Z1900⟩,⟨Z2761,Z6800,Z2761,Z2761⟩,⟨(R Z4114 u78 78),Z7504,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5247 u86 86) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5705 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R (R Z5361 u90 90) u100 100),Z1386,Z1386⟩,⟨(R u46 Z2299 46),Z5790,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3547,Z7139,Z3547,Z3547⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5016 u78 78),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1744,(R Z5430 u93 93),Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z6719,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3823,Z7301,Z3823,Z3823⟩⟩,⟨⟨Z875,Z5092,Z875,Z875⟩,⟨(R u46 Z1933 46),(R Z5535 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2850,(R Z6836 u111 111),Z2850,Z2850⟩,⟨Z4176,Z7573,Z4176,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4254 u90 90),Z7673,(R u1 Z15 1)⟩,⟨Z943,Z5146,Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z5655 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,Z6888,Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4563,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5293 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2213,Z5730,Z2213,Z2213⟩,⟨Z3325,Z7046,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4948 u78 78) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5381 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2406,Z5817,Z2406,Z2406⟩,⟨Z3642,(R Z7185 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u46 Z667 46),(R Z5037 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨Z2657,Z6748,Z2657,Z2657⟩,⟨Z3868,Z7400,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4321 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),Z5178,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2053,(R Z5673 u100 100),Z2053,Z2053⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u32 32),(R Z5319 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u12 Z2246 12),Z5754,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3390,Z7069,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4969 u78 78) u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1598,(R Z5397 u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5838,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3690,Z7226,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5057 u86 86) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z5485,Z1833,Z1833⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6784,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨(R (R Z4074 u78 78) u100 100),Z7470,(R (R Z4074 u78 78) u100 100),(R (R Z4074 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4380 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1017 u92 92),(R (R Z5207 u86 86) u90 90),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),(R Z5692 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6934,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4905 u78 78) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1302 28),(R (R Z5337 u90 90) u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2262 12),Z5772,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3505,Z7088,Z3505,Z3505⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5004 u78 78),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u65 Z1698 65),(R Z5413 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z5862,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,Z7273,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),(R Z5079 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,Z5504,Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),Z6807,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4126 u90 90),Z7516,(R Z4126 u90 90),(R Z4126 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4484 u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1088,(R (R Z5256 u86 86) u100 100),Z1088,Z1088⟩,⟨Z2164,Z5710,Z2164,Z2164⟩,⟨(R u116 Z3105 116),Z6988,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4927 u78 78) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1390 u92 92),(R Z5365 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5795,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3566,Z7148,Z3566,Z3566⟩⟩,⟨⟨Z609,(R Z5020 u78 78),Z609,Z609⟩,⟨Z1757,(R Z5446 u100 100),Z1757,Z1757⟩,⟨(R Z2634 u52 52),Z6726,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3827,Z7314,Z3827,Z3827⟩⟩,⟨⟨Z884,Z5097,Z884,Z884⟩,⟨Z1957,(R Z5543 u93 93),Z1957,Z1957⟩,⟨Z2854,Z6857,Z2854,Z2854⟩,⟨Z4188,Z7587,Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4274 u90 90),Z7699,(R u65 Z20 65)⟩,⟨Z952,Z5151,Z952,Z952⟩,⟨(R u71 Z2016 71),(R Z5659 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6893,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z261,Z4576,Z261,Z261⟩,⟨(R u71 Z1169 71),(R Z5303 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2225,Z5735,Z2225,Z2225⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨Z440,(R (R Z4954 u78 78) u100 100),Z440,Z440⟩,⟨Z1553,(R Z5385 u90 90),Z1553,Z1553⟩,⟨Z2413,Z5821,Z2413,Z2413⟩,⟨Z3651,Z7194,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R Z5041 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),Z5470,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2694 116),Z6756,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3882,Z7417,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z5188,Z982,Z982⟩,⟨Z2059,(R Z5677 u100 100),Z2059,Z2059⟩,⟨(R u121 Z2957 121),Z6913,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4668,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1225 96),(R Z5323 u90 90),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2250,Z5759,Z2250,Z2250⟩,⟨Z3443,Z7074,Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R Z4991 u78 78) u100 100),Z519,Z519⟩,⟨(R u96 Z1640 96),(R Z5401 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z5846,Z2507,Z2507⟩,⟨Z3716,Z7232,Z3716,Z3716⟩⟩,⟨⟨(R u12 Z771 12),(R Z5063 u86 86),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1844 u52 52),Z5490,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2738,Z6788,Z2738,Z2738⟩,⟨(R Z4084 u78 78),(R Z7476 u111 111),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5214 u86 86),Z1032,Z1032⟩,⟨(R u121 Z2112 121),(R Z5696 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z6940,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4911 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),(R (R Z5353 u90 90) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2280,Z5778,Z2280,Z2280⟩,⟨Z3521,(R Z7092 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z557 12),(R Z5008 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1704 65),(R Z5417 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z5868,Z2560,Z2560⟩,⟨Z3787,Z7283,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z851 65),(R Z5083 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1921,Z5508,Z1921,Z1921⟩,⟨Z2827,Z6813,Z2827,Z2827⟩,⟨(R Z4143 u100 100),Z7533,(R Z4143 u100 100),(R Z4143 u100 100)⟩⟩⟩,⟨⟨⟨Z179,(R Z4504 u100 100),Z179,Z179⟩,⟨Z1129,(R Z5266 u86 86),Z1129,Z1129⟩,⟨(R (R Z2183 u110 110) u122 122),Z5714,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7021,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4932 u78 78) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1396 28),(R Z5369 u90 90),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5800,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3591,Z7157,Z3591,Z3591⟩⟩,⟨⟨Z623,(R Z5025 u78 78),Z623,Z623⟩,⟨(R Z1761 u100 100),(R Z5451 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2640 116),Z6733,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3833,Z7334,Z3833,Z3833⟩⟩,⟨⟨Z906,(R Z5105 u93 93),Z906,Z906⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5556 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2860,Z6864,Z2860,Z2860⟩,⟨(R Z4195 u86 86),Z7605,(R Z4195 u86 86),(R Z4195 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4295 u90 90),Z7719,(R u65 Z25 65)⟩,⟨Z966,Z5155,Z966,Z966⟩,⟨Z2031,(R Z5664 u100 100),Z2031,Z2031⟩,⟨(R u116 Z2910 116),Z6897,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z269,Z4596,Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5308 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2237 u111 111),Z5740,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3372,Z7059,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),(R Z4958 u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1578 u32 32),(R Z5389 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2426,Z5826,Z2426,Z2426⟩,⟨Z3658,(R Z7199 u111 111),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),(R Z5046 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5474,Z1819,Z1819⟩,⟨(R u116 Z2701 116),Z6760,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨(R Z3927 u100 100),Z7433,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4354,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1000 116),(R (R Z5198 u86 86) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2072,(R Z5681 u100 100),Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6920,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4684,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1231 u86 86),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2254,Z5763,Z2254,Z2254⟩,⟨Z3469,Z7078,Z3469,Z3469⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4995 u78 78) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5405 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z5853,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3756,Z7259,Z3756,Z3756⟩⟩,⟨⟨(R u96 Z794 96),(R Z5069 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1894,Z5496,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6794,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4100 u78 78),Z7493,(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5218 u86 86),Z1049,Z1049⟩,⟨(R u121 Z2121 121),(R Z5701 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3056 121),Z6955,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4915 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R Z5357 u90 90) u100 100),Z1379,Z1379⟩,⟨(R (R Z2294 u76 76) u100 100),Z5783,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3530,Z7112,Z3530,Z3530⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5012 u78 78),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1726,(R Z5424 u93 93),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),Z6713,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,Z7295,Z3805,Z3805⟩⟩,⟨⟨Z859,(R Z5087 u90 90),Z859,Z859⟩,⟨Z1925,(R (R Z5525 u93 93) u100 100),Z1925,Z1925⟩,⟨Z2836,Z6823,Z2836,Z2836⟩,⟨Z4160,Z7557,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4524,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5275 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7031 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1403 28),(R Z5373 u90 90),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5808,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3608,Z7173,Z3608,Z3608⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5029 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1766,Z5455,Z1766,Z1766⟩,⟨(R u116 Z2645 116),Z6739,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3840,(R Z7367 u111 111),Z3840,Z3840⟩⟩,⟨⟨(R Z914 u90 90),(R Z5128 u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1984 7),(R Z5570 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2865,(R Z6871 u111 111),Z2865,Z2865⟩,⟨(R Z4224 u86 86),Z7619,(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27402 ok27402)
