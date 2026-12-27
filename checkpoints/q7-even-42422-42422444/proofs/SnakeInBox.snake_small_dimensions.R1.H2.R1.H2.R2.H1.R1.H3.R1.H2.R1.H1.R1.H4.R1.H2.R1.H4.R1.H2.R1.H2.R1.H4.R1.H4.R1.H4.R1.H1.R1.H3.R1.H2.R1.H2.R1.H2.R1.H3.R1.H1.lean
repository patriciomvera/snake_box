import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s18072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150548940839411433544) (lf 57349) (lf 57349)) (node (lf 1062946280693858444) (lf 891794095985967124) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101305045) (lf 116557561364544)) (node (node (lf 1663115) (lf 1103483073842315286) (lf 1663115) (lf 1663115)) (node (lf 1613893) (lf 87967239176224) (lf 1613893) (lf 1613893)) (lf 16644866248) (lf 954848890426392604)) (node (node (lf 116558702747794) (lf 6051207670890045292552) (lf 116558702747794) (lf 116558702747794)) (node (lf 129207314768067) (lf 936857580050448454) (lf 129207314768067) (lf 129207314768067)) (lf 3195149) (lf 1008900880973856812)) (node (node (lf 2885984291) (lf 6789068428839538032652) (lf 2885984291) (lf 2885984291)) (lf 14295916691) (lf 3539285) (lf 1026932871938015290))) (node (node (node (lf 1335443) (lf 8486484175180238897236) (lf 1335443) (lf 1335443)) (node (lf 1450156) (lf 738672808166719510) (lf 1450156) (lf 1450156)) (lf 6510223393) (lf 109960491827272)) (node (node (lf 385055) (lf 1103483074916057126) (lf 385055) (lf 385055)) (node (lf 117111747289221) (lf 882795692824231972) (lf 117111747289221) (lf 117111747289221)) (lf 15906480301) (lf 1116987273641295912)) (node (node (lf 5972959253) (lf 7674566185375712411656) (lf 5972959253) (lf 5972959253)) (lf 114912724033677) (lf 3440925) (lf 918828889500385324)) (node (node (lf 55528894341157) (lf 6789122472035066576908) (lf 55528894341157) (lf 55528894341157)) (lf 121510330671253) (lf 3391851) (lf 1035937872303685696))) (node (node (node (lf 13221568645) (lf 1035951067114553440) (lf 13221568645) (lf 13221568645)) (node (lf 1515687) (lf 909809594007109654) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 1117015861950873696)) (node (node (lf 5436088337) (lf 1103492971728814136) (lf 5436088337) (lf 5436088337)) (node (lf 127008023060679) (lf 828753597209968678) (lf 127008023060679) (lf 127008023060679)) (lf 1859795) (lf 123151745286184)) (node (node (lf 18143888236565) (lf 7674593206973476683784) (lf 18143888236565) (lf 18143888236565)) (lf 14027448523) (lf 3375413) (lf 116553870213172)) (node (node (lf 31338833174565) (lf 6124994653782087483412) (lf 31338833174565) (lf 31338833174565)) (lf 14430027926) (lf 3383707) (lf 981902372551442496))) (node (node (node (lf 1122313) (lf 1103490769484300296) (lf 1122313) (lf 1122313)) (node (lf 172627285393434) (lf 738678305724858400) (lf 172627285393434) (lf 172627285393434)) (lf 9003074083391570215076) (lf 85769423585308)) (node (node (lf 12013707411) (lf 7453115184498247565320) (lf 12013707411) (lf 12013707411)) (node (lf 48933703852041) (lf 828759094365454384) (lf 48933703852041) (lf 48933703852041)) (lf 16376496348) (lf 116555749425192)) (node (node (lf 2080595991) (lf 7674728314962298044424) (lf 2080595991) (lf 2080595991)) (lf 123709085556937) (lf 3227975) (lf 123152819290164)) (node (node (lf 128654404575370) (lf 6125057704176870785044) (lf 128654404575370) (lf 128654404575370)) (lf 8120901717) (lf 9329049640) (lf 123152819290176)))) (node (node (node (node (lf 548899) (lf 9150593976835685220424) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 936830092259754004) (lf 1450033) (lf 1450033)) (lf 14832803997) (lf 125353386082368)) (node (node (lf 81000834017446539126980612) (lf 1103478676466827296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55531042086981) (lf 7674593222366639472676) (lf 55531042086981) (lf 55531042086981)) (lf 1630361895557480490) (lf 981870488190664732)) (node (node (lf 5838725143) (lf 7305586267904576503816) (lf 5838725143) (lf 5838725143)) (node (lf 8634058124478159274122) (lf 111056983359562) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162383) (lf 900814488306450476)) (node (node (lf 12013838499) (lf 7674512144379207122956) (lf 12013838499) (lf 12013838499)) (lf 14698569923) (lf 3277151) (lf 117655261069370))) (node (node (node (lf 1089541) (lf 1008922872280514644) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 747680007421476886) (lf 1466419) (lf 1466419)) (lf 123709823778976) (lf 963886877550231636)) (node (node (lf 1187975) (lf 1103496269055787046) (lf 1187975) (lf 1187975)) (node (lf 7822338331541218279556) (lf 936838888755429412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892559) (lf 119852807651368)) (node (node (lf 5973155849) (lf 6493992579054663139336) (lf 5973155849) (lf 5973155849)) (lf 8707854109071898132676) (lf 3162407) (lf 963864885774172204)) (node (node (lf 94569074278532) (lf 720652912099065868) (lf 94569074278532) (lf 94569074278532)) (lf 9003002017000365523092) (lf 3285391) (lf 963882476215304256))) (node (node (node (lf 11074183301) (lf 1117018059967430756) (lf 11074183301) (lf 11074183301)) (node (lf 101167016493206) (lf 6051252716781923729434) (lf 101167016493206) (lf 101167016493206)) (lf 1876069) (lf 136348770959472)) (node (node (lf 11879456909) (lf 1103496271069052996) (lf 11879456909) (lf 11879456909)) (node (lf 8486466157489772093574) (lf 882796792738512934) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2040053) (lf 136347495432232)) (node (node (lf 1279039888305635348) (lf 7231889363602151653384) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1695947) (lf 3506485) (lf 125351036977204)) (node (node (lf 31338833174537) (lf 7674521155976508391444) (lf 31338833174537) (lf 31338833174537)) (lf 5973401685) (lf 94567328481320) (lf 1053959967663112256))) (node (node (node (lf 79791760605864921497911300) (lf 134699301978120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 5033730115) (lf 7674593220167616217120) (lf 5033730115) (lf 5033730115)) (lf 1612353544697692198) (lf 85769423634460)) (node (node (lf 14161207443) (lf 5682263782215928414216) (lf 14161207443) (lf 14161207443)) (node (lf 14027399367) (lf 882802289893998640) (lf 14027399367) (lf 14027399367)) (lf 925793) (lf 1117010363385823272)) (node (node (lf 4362346525) (lf 891787498916200456) (lf 4362346525) (lf 4362346525)) (lf 1008921229322191048) (lf 3162443) (lf 128650377510964)) (node (node (lf 26941055131685) (lf 6789149498030877360148) (lf 26941055131685) (lf 26941055131685)) (lf 8120901705) (lf 1116987274916986924) (lf 126451354222656)))) (node (node (node (node (lf 1335429) (lf 1117002666804641864) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 6493974572352735019030) (lf 35737416605737) (lf 35737416605737)) (lf 1843297) (lf 136348502523968)) (node (node (lf 95118293049477) (lf 1103475378200330276) (lf 95118293049477) (lf 95118293049477)) (node (lf 125907571876035) (lf 7231916400593078714404) (lf 125907571876035) (lf 125907571876035)) (lf 15772442795) (lf 1116978477548830748)) (node (node (lf 2214780949) (lf 6051225685288554807304) (lf 2214780949) (lf 2214780949)) (lf 42336231399437) (lf 3293455) (lf 1008900880973955116)) (node (node (lf 15235080355) (lf 675616915825278988) (lf 15235080355) (lf 15235080355)) (lf 48933972254741) (lf 3375461) (lf 125351842578490))) (node (node (node (lf 4630585349) (lf 9150593984532266614870) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112869924) (lf 7305703369191469744150) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 6913040483) (lf 1008923973335646294)) (node (node (lf 113259362467974) (lf 1103483075184492586) (lf 113259362467974) (lf 113259362467974)) (node (lf 8412670172896167501956) (lf 7305703377987562766374) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974947) (lf 4295442472)) (node (node (lf 85232590831888008332066826) (lf 7453223270889304653832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8707854107422429315212) (lf 3408169) (lf 9150593961442522431532)) (node (node (lf 1026915284114751620) (lf 765688908372852748) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 52232775720983) (lf 3391859) (lf 963886874261880896))) (node (node (node (lf 73735) (lf 1103458883646619656) (lf 73735) (lf 73735)) (node (lf 3825639465) (lf 7674566195271317061658) (lf 3825639465) (lf 3825639465)) (lf 1603336999258325028) (lf 954848888546983964)) (node (node (lf 14026940553) (lf 134704133767248) (lf 14026940553) (lf 14026940553)) (node (lf 48933166964805) (lf 91265774059558) (lf 48933166964805) (lf 48933166964805)) (lf 8121147479) (lf 1026930672914726952)) (node (node (lf 121506840682645) (lf 7231916385199915925512) (lf 121506840682645) (lf 121506840682645)) (lf 62128917192781) (lf 3350935) (lf 109958679560244)) (node (node (lf 31339370061833) (lf 7305604288900155785236) (lf 31339370061833) (lf 31339370061833)) (lf 66526426882121) (lf 109960223064104) (lf 1026940568519524416))) (node (node (node (lf 109960827576454) (lf 1103490769752735756) (lf 109960827576454) (lf 109960827576454)) (node (lf 14161584323) (lf 7305703374689027883040) (lf 14161584323) (lf 14161584323)) (lf 1892519) (lf 1008892084880932892)) (node (node (lf 3557007381) (lf 6493920521460625080328) (lf 3557007381) (lf 3557007381)) (node (lf 14027399305) (lf 936845485422542896) (lf 14027399305) (lf 14027399305)) (lf 3318163) (lf 1117015860944044072)) (node (node (lf 123705863938193) (lf 936823495189987336) (lf 123705863938193) (lf 123705863938193)) (lf 1008921229187940496) (lf 3178833) (lf 117653516058682)) (node (node (lf 1351106279510458404) (lf 7674638249566820237332) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 120960977617098) (lf 123154362794036) (lf 136347495825472)))) (node (node (node (node (lf 1597575) (lf 1117004865827897420) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 720658410059857942) (lf 62126769446953) (lf 62126769446953)) (lf 53332689952801) (lf 1008916274136809479)) (node (node (lf 6346382602072256233604) (lf 1103496268921569316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 117111747322053) (lf 792723700276658212) (lf 117111747322053) (lf 117111747322053)) (lf 15906726093) (lf 963864884028997672)) (node (node (lf 5972959255) (lf 6051252706886319079432) (lf 5972959255) (lf 5972959255)) (lf 130306155323595) (lf 3277079) (lf 1116987273641459756)) (node (node (lf 1351717) (lf 7305604284502109274124) (lf 1351717) (lf 1351717)) (lf 1531272257522401300) (lf 3506533) (lf 963880277192015936))) (node (node (node (lf 4630814725) (lf 1026940569324912730) (lf 4630814725) (lf 4630814725)) (node (lf 1387139475112755220) (lf 7305793441184017317910) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15369789635) (lf 1117010364392734806)) (node (node (lf 3288473613) (lf 1103496269726875696) (lf 3288473613) (lf 3288473613)) (node (lf 98531217785703672605851654) (lf 7305739406784581795878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 112155286831144)) (node (node (lf 119857237680266) (lf 6494001586253917896712) (lf 119857237680266) (lf 119857237680266)) (lf 6376005711) (lf 3309867) (lf 1116987273641852972)) (node (node (lf 10847144904496058220550) (lf 891789697939456012) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 118211661586583) (lf 3539321) (lf 1035944469373550656))) (node (node (node (lf 1122439) (lf 1103473177297993736) (lf 1122439) (lf 1122439)) (node (lf 8120705081) (lf 6125057710773940551712) (lf 8120705081) (lf 8120705081)) (lf 125909316706469) (lf 774704902110019612)) (node (node (lf 7674638256168252833928) (lf 6272523563778688778248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 48933166964745) (lf 882798991359115306) (lf 48933166964745) (lf 48933166964745)) (lf 16712106168) (lf 1026932871938015272)) (node (node (lf 990879889489084556) (lf 792708307113869320) (lf 990879889489084556) (lf 990879889489084556)) (lf 101553901350691461298454544) (lf 3227973) (lf 1117009263874179124)) (node (node (lf 58827831877675) (lf 7231844334202947633172) (lf 58827831877675) (lf 58827831877675)) (lf 66526963769429) (lf 123154362794024) (lf 1117012562409111616))) (node (node (node (lf 614411) (lf 1103483073708097556) (lf 614411) (lf 614411)) (node (lf 15235342531) (lf 891800693055733792) (lf 15235342531) (lf 15235342531)) (lf 16711983305) (lf 85769423683612)) (node (node (lf 117108525670547) (lf 7674512142180183867400) (lf 117108525670547) (lf 117108525670547)) (node (lf 99739700883462732043010058) (lf 891820484667686980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3211529) (lf 94562295382060)) (node (node (lf 123156108116112) (lf 5903624713299868942348) (lf 123156108116112) (lf 123156108116112)) (lf 6107619411) (lf 3342673) (lf 7516717114)) (node (node (lf 792728653582860428) (lf 7674728321559367811092) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101305051) (lf 9329049658) (lf 8265096218100487585864))))) (node (node (node (node (node (lf 286725) (lf 981894677446475848) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 7674755343157132083220) (lf 3288719403) (lf 3288719403)) (lf 15101305037) (lf 117656804573248)) (node (node (lf 42334217805837) (lf 1103490770423824406) (lf 42334217805837) (lf 42334217805837)) (node (lf 46734412161093) (lf 6494001601647080685604) (lf 46734412161093) (lf 46734412161093)) (lf 1925227) (lf 9150539909450900865052)) (node (node (lf 116558232961156) (lf 6124994647185017716744) (lf 116558232961156) (lf 116558232961156)) (node (lf 8043708269824413548682) (lf 936857580453101638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3244301) (lf 94565516607532)) (node (node (lf 2886000675) (lf 7231790286609372577804) (lf 2886000675) (lf 2886000675)) (lf 14698602707) (lf 3359067) (lf 112157702848570))) (node (node (node (lf 1597587) (lf 8634058127770183745620) (lf 1597587) (lf 1597587)) (node (lf 11879678096) (lf 6494001593950499291158) (lf 11879678096) (lf 11879678096)) (lf 123709890896033) (lf 963882479503720524)) (node (node (lf 647215) (lf 1103489671985922086) (lf 647215) (lf 647215)) (node (lf 125907840311429) (lf 7674737337554715590692) (lf 125907840311429) (lf 125907840311429)) (lf 1067481769849749676) (lf 4295393320)) (node (node (lf 5972860937) (lf 720650713075810312) (lf 5972860937) (lf 5972860937)) (lf 130306155323533) (lf 3490077) (lf 7896161321232462676012)) (node (node (lf 88255274378863047984037892) (lf 7231844329804901122060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1098999269653364932) (lf 3441003) (lf 1053952271081603136))) (node (node (node (lf 10000375941) (lf 1053965465624068192) (lf 10000375941) (lf 10000375941)) (node (lf 1515671) (lf 936831191771381782) (lf 1515671) (lf 1515671)) (lf 15772442819) (lf 125353386180708)) (node (node (lf 5436219409) (lf 1103496270263746616) (lf 5436219409) (lf 5436219409)) (node (lf 7896134315035445444742) (lf 7305793449980110340134) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859763) (lf 125351036977192)) (node (node (lf 18143888236557) (lf 747672310840082440) (lf 18143888236557) (lf 18143888236557)) (lf 14027448519) (lf 3391797) (lf 117653516058676)) (node (node (lf 22542605918217) (lf 6493929535256949604372) (lf 22542605918217) (lf 22542605918217)) (lf 53332287348821) (lf 117656804573195) (lf 1008923970718318656))) (node (node (node (lf 2751537157) (lf 1103492968507588616) (lf 2751537157) (lf 2751537157)) (node (lf 1414162721943142426) (lf 738678306127511584) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1892455) (lf 1116978477548339228)) (node (node (lf 14161191059) (lf 7674476113383164837896) (lf 14161191059) (lf 14161191059)) (node (lf 114912455614661) (lf 7305793455477668479024) (lf 114912455614661) (lf 114912455614661)) (lf 991345) (lf 1117009263874179112)) (node (node (lf 6375596059) (lf 882780299661443080) (lf 6375596059) (lf 6375596059)) (lf 114912724066449) (lf 3260743) (lf 1117015860944044084)) (node (node (lf 1053936882281627786) (lf 6493992585651732906004) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 66526963769417) (lf 136348502523944) (lf 1117015860944044096)))) (node (node (node (node (lf 1106053) (lf 1026930673720262728) (lf 1106053) (lf 1106053)) (node (lf 26941189365801) (lf 936830092662407188) (lf 26941189365801) (lf 26941189365801)) (lf 14832738461) (lf 126452897726528)) (node (node (lf 81000834017453136398098442) (lf 1103483074513403936) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97926090784102505085681668) (lf 747687704002871332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906726115) (lf 1008892085954936860)) (node (node (lf 10256777031044682629126) (lf 7674521149379438624776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1679437) (lf 114355518242896) (lf 1679437) (lf 1679437)) (lf 3211535) (lf 918828887084367916)) (node (node (lf 15235063971) (lf 666609716570521612) (lf 15235063971) (lf 15235063971)) (lf 14698569875) (lf 3318163) (lf 119854284357690))) (node (node (node (lf 872488965) (lf 9150593983432754987092) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 747680007824130070) (lf 3959857203) (lf 3959857203)) (lf 15101198496) (lf 1008922873824018516)) (node (node (lf 1695889) (lf 134701315194918) (lf 1695889) (lf 1695889)) (node (lf 8412634141899923931268) (lf 90166262431780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15705358542) (lf 123151745187880)) (node (node (lf 10330573028833030733832) (lf 6789140484234552836104) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 8117504253868195217548) (lf 3227943) (lf 981879284283686956)) (node (node (lf 125355869642914) (lf 738667310608580620) (lf 125355869642914) (lf 125355869642914)) (lf 1098999269653250196) (lf 3457393) (lf 981896874993221696))) (node (node (node (lf 13221666949) (lf 1053968764158951526) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 6789122479731647971354) (lf 1515577) (lf 1515577)) (lf 195719848542276) (lf 85765396955164)) (node (node (lf 14026940557) (lf 134703328460868) (lf 14026940557) (lf 14026940557)) (node (lf 8486466157489704943750) (lf 7674737338654227218470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007269) (lf 918844280247222312)) (node (node (lf 88521223397525) (lf 7305676339897124077576) (lf 88521223397525) (lf 88521223397525)) (lf 1695943) (lf 3522869) (lf 128649974513716)) (node (node (lf 31339370061861) (lf 675621313871790100) (lf 31339370061861) (lf 31339370061861)) (lf 53332287348809) (lf 9060122664) (lf 117655261069376))) (node (node (node (lf 79174032212100) (lf 1103473177566429196) (lf 79174032212100) (lf 79174032212100)) (node (lf 5033746499) (lf 747685504979615776) (lf 5033746499) (lf 5033746499)) (lf 1892579) (lf 900805692213428252)) (node (node (lf 12013756563) (lf 5903624711100845686792) (lf 12013756563) (lf 12013756563)) (node (lf 13490512009) (lf 882802290296651824) (lf 13490512009) (lf 13490512009)) (lf 925761) (lf 119854284357672)) (node (node (lf 6509830173) (lf 891787499318853640) (lf 6509830173) (lf 6509830173)) (lf 8265082710607389065360) (lf 3195211) (lf 136347495825460)) (node (node (lf 26941055131661) (lf 7674593213570546450452) (lf 26941055131661) (lf 26941055131661)) (lf 1794139) (lf 9060220980) (lf 1117019159478976576)))) (node (node (node (node (lf 1597573) (lf 8043735291414593568844) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 7305631311597431685142) (lf 62125695672361) (lf 62125695672361)) (lf 53332690018385) (lf 136348770959424)) (node (node (lf 112710479093893) (lf 1103478676735262756) (lf 112710479093893) (lf 112710479093893)) (node (lf 117111747289283) (lf 7305703376888051138596) (lf 117111747289283) (lf 117111747289283)) (lf 15772246187) (lf 94562295316520)) (node (node (lf 1543675913) (lf 6125012661583527231496) (lf 1543675913) (lf 1543675913)) (lf 44535388872717) (lf 3326223) (lf 1026915279751872556)) (node (node (lf 12013887651) (lf 6051225687487578062860) (lf 12013887651) (lf 12013887651)) (lf 1531272257522516036) (lf 3391845) (lf 136347495825466))) (node (node (node (lf 1409392645) (lf 1035945569556414550) (lf 1409392645) (lf 1409392645)) (node (lf 1387139475112869908) (lf 7674638250666331865110) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 7181475939) (lf 1026938371845161046)) (node (node (lf 1187857) (lf 1103483075587145776) (lf 1187857) (lf 1187857)) (node (lf 56630151028807) (lf 7674638259462424887334) (lf 56630151028807) (lf 56630151028807)) (lf 974931) (lf 112155286781992)) (node (node (lf 120407060603027) (lf 7674584199774221926408) (lf 120407060603027) (lf 120407060603027)) (lf 8707854109071898083468) (lf 3457321) (lf 1026915280557473836)) (node (node (lf 125355869642884) (lf 792710506137124876) (lf 125355869642884) (lf 125355869642884)) (lf 48934106488855) (lf 3252619) (lf 981901273039798336))) (node (node (node (lf 188423) (lf 1103463281693196296) (lf 188423) (lf 188423)) (node (lf 66524279119913) (lf 720660608680460314) (lf 66524279119913) (lf 66524279119913)) (lf 195719848296484) (lf 1008892084880736284)) (node (node (lf 11879587985) (lf 5460866824533992112136) (lf 11879587985) (lf 11879587985)) (node (lf 40136939708425) (lf 792726998811541546) (lf 40136939708425) (lf 40136939708425)) (lf 7986798679) (lf 109958679560232)) (node (node (lf 121506572181645) (lf 7305703361494888349704) (lf 121506572181645) (lf 121506572181645)) (lf 62128917192777) (lf 3547567) (lf 1117002666804314164)) (node (node (lf 10920724719606218145828) (lf 7674539170375017906196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5973401673) (lf 112159246352424) (lf 1035947767908483136))) (node (node (node (lf 106507) (lf 1103496267310956556) (lf 106507) (lf 106507)) (node (lf 15235326147) (lf 7674638256163890004000) (lf 15235326147) (lf 15235326147)) (lf 16711999717) (lf 1026906483658850332)) (node (node (lf 5704491029) (lf 7231790284410349322248) (lf 5704491029) (lf 5704491029)) (node (lf 936859236700815496) (lf 96763332198448) (lf 936859236700815496) (lf 936859236700815496)) (lf 3482023) (lf 125351842578472)) (node (node (lf 10805805200) (lf 936823495592640520) (lf 10805805200) (lf 10805805200)) (lf 1728595) (lf 3211601) (lf 119852807749690)) (node (node (lf 1351106279510409228) (lf 792714904183635988) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 120960977617050) (lf 136348770959412) (lf 918844282663174216)))) (node (node (node (node (lf 1204363) (lf 8265105231896812109908) (lf 1204363) (lf 1204363)) (node (lf 91880723694654925561987088) (lf 6125057705276382412822) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6510338081) (lf 1008916276754251848)) (node (node (lf 7526974222789667537028) (lf 134701180977188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 117111478853765) (lf 828752497295687716) (lf 117111478853765) (lf 117111478853765)) (lf 15906726061) (lf 1008900880973791272)) (node (node (lf 3825393673) (lf 6125039683181291503624) (lf 3825393673) (lf 3825393673)) (lf 112713566560397) (lf 3408153) (lf 7822320301741961707564)) (node (node (lf 29140078370853) (lf 7674539165976971395084) (lf 29140078370853) (lf 29140078370853)) (lf 121510330785989) (lf 3539301) (lf 981894675969933376))) (node (node (node (lf 9463472261) (lf 1035947768579670106) (lf 9463472261) (lf 9463472261)) (node (lf 1515699) (lf 882787996242837526) (lf 1515699) (lf 1515699)) (lf 15369789603) (lf 1026943869403299936)) (node (node (lf 5435957261) (lf 134701986283568) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821732469624815622) (lf 7453313359374526644262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1666396739890462770) (lf 116553870213160)) (node (node (lf 981870491076804746) (lf 6789149491433807593480) (lf 981870491076804746) (lf 981870491076804746)) (lf 5302214727) (lf 3457325) (lf 7516667956)) (node (node (lf 15503515811) (lf 936825694213242892) (lf 15503515811) (lf 15503515811)) (lf 14430126278) (lf 3187075) (lf 1053958868151468096))) (node (node (node (lf 1237127) (lf 1103478674856214536) (lf 1237127) (lf 1237127)) (node (lf 8120639529) (lf 6493992592248802672672) (lf 8120639529) (lf 8120639529)) (lf 15906676933) (lf 7822194192156302082076)) (node (node (lf 1812127763) (lf 6493884492663606050824) (lf 1812127763) (lf 1812127763)) (node (lf 48933703852101) (lf 891806190613872682) (lf 48933703852101) (lf 48933703852101)) (lf 2007277) (lf 963886874261880872)) (node (node (lf 990878240020267148) (lf 792708307516522504) (lf 990878240020267148) (lf 990878240020267148)) (lf 114912858317001) (lf 3342661) (lf 1026938369496236084)) (node (node (lf 90068884478223274941366282) (lf 7305631310497920057364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510288981) (lf 125353386082344) (lf 1026943867054456896))) (node (node (node (lf 1155211) (lf 1103489670777962516) (lf 1155211) (lf 1155211)) (node (lf 14161633475) (lf 909815091565248544) (lf 14161633475) (lf 14161633475)) (lf 16644882660) (lf 1116978477548437532)) (node (node (lf 117108525670533) (lf 666607517547266056) (lf 117108525670533) (lf 117108525670533)) (node (lf 99740291179273090748661770) (lf 936856480538820676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227913) (lf 918828887084269612)) (node (node (lf 15033704592) (lf 6051198665889813790732) (lf 15033704592) (lf 15033704592)) (lf 14430150867) (lf 3391829) (lf 136347495432250)) (node (node (lf 1062946280693907620) (lf 882786896731209748) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832853205) (lf 136348770959418) (lf 954873079682203720))))) (node (node (node (node (node (lf 548869) (lf 9150566955237920948296) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 909808494495481876) (lf 3288719399) (lf 3288719399)) (lf 15101304989) (lf 117657073008704)) (node (node (lf 80999653353768227677749252) (lf 134700241453078) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55530505183301) (lf 6789149506826970382372) (lf 55530505183301) (lf 55530505183301)) (lf 199018786078794) (lf 963856089681149980)) (node (node (lf 954848892909928580) (lf 6493929528659879837704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8634004080183119200394) (lf 108857960104006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293453) (lf 1116987273641361452)) (node (node (lf 11208532131) (lf 7305577262904345001996) (lf 11208532131) (lf 11208532131)) (lf 14430134467) (lf 3211615) (lf 981901273039798330))) (node (node (node (lf 1597603) (lf 981901274516242516) (lf 1597603) (lf 1597603)) (node (lf 11879678096) (lf 6789149499130388987926) (lf 11879678096) (lf 11879678096)) (lf 15101296848) (lf 1026932874287022156)) (node (node (lf 81605370723245044590002182) (lf 1103490771497566246) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125908377182341) (lf 891802892078989348) (lf 125908377182341) (lf 125908377182341)) (lf 1925351) (lf 116553870114856)) (node (node (lf 5972959241) (lf 6125057697579801018376) (lf 5972959241) (lf 5972959241)) (lf 121509793800333) (lf 3277089) (lf 954857686519414828)) (node (node (lf 125905692565667) (lf 7305631306099873546252) (lf 125905692565667) (lf 125905692565667)) (lf 1098999269653364884) (lf 3457387) (lf 109958679560256))) (node (node (node (lf 11074117765) (lf 9150639026026098540640) (lf 11074117765) (lf 11074117765)) (node (lf 12416508055) (lf 936831192174034966) (lf 12416508055) (lf 12416508055)) (lf 15772442787) (lf 1117018061242564708)) (node (node (lf 9731940489) (lf 134702523154488) (lf 9731940489) (lf 9731940489)) (node (lf 8486430125394151096454) (lf 7674728331454972461094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1728691) (lf 128649974513704)) (node (node (lf 15944730714125) (lf 747672311242735624) (lf 15944730714125) (lf 15944730714125)) (lf 1712335) (lf 3424565) (lf 119852807749684)) (node (node (lf 31339370061863) (lf 7305586274501646270484) (lf 31339370061863) (lf 31339370061863)) (lf 48934106603593) (lf 963856091493089308) (lf 1026938369496236096))) (node (node (node (lf 4899020805) (lf 1103496267042521096) (lf 4899020805) (lf 4899020805)) (node (lf 1597507) (lf 6494001599448057430048) (lf 1597507) (lf 1597507)) (lf 56631493189671) (lf 85766202408988)) (node (node (lf 10403111059) (lf 630578720528236552) (lf 10403111059) (lf 10403111059)) (node (lf 13490512069) (lf 7453367408067613327408) (lf 13490512069) (lf 13490512069)) (lf 991329) (lf 1008923970718318632)) (node (node (lf 6375596055) (lf 882780300064096264) (lf 6375596055) (lf 6375596055)) (lf 123709085556881) (lf 3293511) (lf 125351842578484)) (node (node (lf 128654337392778) (lf 7674584206371291693076) (lf 128654337392778) (lf 128654337392778)) (lf 6510288969) (lf 900814492534374444) (lf 125351842578496)))) (node (node (node (node (lf 1138821) (lf 1035937872975020104) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 81370169409556) (lf 35737416622125) (lf 35737416622125)) (lf 53332690034775) (lf 9060614208)) (node (node (lf 95118293082253) (lf 134700912541728) (lf 95118293082253) (lf 95118293082253)) (node (lf 97926681079912863791333380) (lf 765702102512386084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307900334283) (lf 9150593952646429409308)) (node (node (lf 14429642899) (lf 675614716802023432) (lf 14429642899) (lf 14429642899)) (lf 44535388921925) (lf 3244303) (lf 954857684640202796)) (node (node (lf 11476983971) (lf 666609716973174796) (lf 11476983971) (lf 11476983971)) (lf 8043744303020015894674) (lf 3342687) (lf 123152819290170))) (node (node (node (lf 1409359877) (lf 1117009263874408532) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 765694405930991638) (lf 1466531) (lf 1466531)) (lf 123709823778976) (lf 1026937272333533268)) (node (node (lf 1695883) (lf 134701315244070) (lf 1695883) (lf 1695883)) (node (lf 8412670170696942895236) (lf 6789167522324991524902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7583965233) (lf 7516618792)) (node (node (lf 1269787) (lf 7231862342004387381256) (lf 1269787) (lf 1269787)) (lf 8707800064226900869260) (lf 3309863) (lf 8412724198492798189612)) (node (node (lf 1026915284114751620) (lf 6789149493632830849036) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1761367) (lf 3482023) (lf 112157702848576))) (node (node (node (lf 13221798021) (lf 1117019159479058534) (lf 13221798021) (lf 13221798021)) (node (lf 35737953542185) (lf 7231844337501482516506) (lf 35737953542185) (lf 35737953542185)) (lf 195719848542244) (lf 85765799608348)) (node (node (lf 10805715081) (lf 134703462678598) (lf 10805715081) (lf 10805715081)) (node (lf 1646665) (lf 891803991590617126) (lf 1646665) (lf 1646665)) (lf 2007253) (lf 954873077803057192)) (node (node (lf 121506572230805) (lf 765686709349597192) (lf 121506572230805) (lf 121506572230805)) (lf 1712209) (lf 3359035) (lf 7516717108)) (node (node (lf 26940786647049) (lf 6789095454835348815892) (lf 26940786647049) (lf 26940786647049)) (lf 66526963769431) (lf 9060220968) (lf 1117010363385823296))) (node (node (node (lf 900799099506311300) (lf 1103478675124649996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 13356277955) (lf 765699903489130528) (lf 13356277955) (lf 13356277955)) (lf 15504007367) (lf 954848888547180572)) (node (node (lf 14161240211) (lf 6051198663690790535176) (lf 14161240211) (lf 14161240211)) (node (lf 14027399365) (lf 7674737344151785357360) (lf 14027399365) (lf 14027399365)) (lf 794689) (lf 1026943867054456872)) (node (node (lf 6510092321) (lf 7674755336560062316552) (lf 6510092321) (lf 6510092321)) (lf 941365585509941392) (lf 3244363) (lf 109955995140154)) (node (node (lf 24741897609229) (lf 747678907909849108) (lf 24741897609229) (lf 24741897609229)) (lf 52232909840411) (lf 116557292929076) (lf 128650377510976)))) (node (node (node (node (lf 1204359) (lf 981896876469731404) (lf 1204359) (lf 1204359)) (node (lf 62126769446957) (lf 7674566193072293806102) (lf 62126769446957) (lf 62126769446957)) (lf 6510338137) (lf 954873081225707592)) (node (node (lf 112711552835717) (lf 1103489671851704356) (lf 112711552835717) (lf 112711552835717)) (node (lf 125907840311491) (lf 7453277329477995986980) (lf 125907840311491) (lf 125907840311491)) (lf 1062978719843958954) (lf 900814488306286632)) (node (node (lf 5972877333) (lf 6493947543058389352456) (lf 5972877333) (lf 5972877333)) (lf 1495239061920104516) (lf 3211543) (lf 1053936877918748716)) (node (node (lf 15235113123) (lf 6789095450437302304780) (lf 15235113123) (lf 15235113123)) (lf 1531272257522515988) (lf 3424613) (lf 918844280247222336))) (node (node (node (lf 2483134469) (lf 1117010363386036310) (lf 2483134469) (lf 2483134469)) (node (lf 11363446580124630417428) (lf 792716003695263766) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15504023779) (lf 117656804786262)) (node (node (lf 1140957193) (lf 1103489672657010736) (lf 1140957193) (lf 1140957193)) (node (lf 56630687899719) (lf 792724799788285990) (lf 56630687899719) (lf 56630687899719)) (lf 974899) (lf 7516667944)) (node (node (lf 85772310036618) (lf 738665111585325064) (lf 85772310036618) (lf 85772310036618)) (lf 5436465227) (lf 3195179) (lf 9150611975841031946284)) (node (node (lf 10846892702916925472774) (lf 7674674273965792755724) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 47834326425623) (lf 3408249) (lf 1008922871206674496))) (node (node (node (lf 319495) (lf 1103464381204840456) (lf 319495) (lf 319495)) (node (lf 8120639541) (lf 738675007189975066) (lf 8120639541) (lf 8120639541)) (lf 15369789637) (lf 85769423487004)) (node (node (lf 14027071633) (lf 6051162634893771505672) (lf 14027071633) (lf 14027071633)) (node (lf 48933703852103) (lf 828755795830571050) (lf 48933703852103) (lf 48933703852103)) (lf 2039929) (lf 954875276826345512)) (node (node (lf 720662262378037388) (lf 7453277314084833198088) (lf 720662262378037388) (lf 720662262378037388)) (lf 101553310987325458780586000) (lf 3178821) (lf 981896874993221684)) (node (node (lf 10920724719606218129416) (lf 693635712381304852) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8120901719) (lf 116557292929064) (lf 1053962166686400576))) (node (node (node (lf 221195) (lf 1103473178103300116) (lf 221195) (lf 221195)) (node (lf 13624729795) (lf 792721501253402656) (lf 13624729795) (lf 13624729795)) (lf 15504023753) (lf 1035913683047809052)) (node (node (lf 5704687637) (lf 7305577260705321746440) (lf 5704687637) (lf 5704687637)) (node (lf 1663051) (lf 7674737355146901635140) (lf 1663051) (lf 1663051)) (lf 3514795) (lf 1117018059967332392)) (node (node (lf 123156108116112) (lf 74773099642888) (lf 123156108116112) (lf 123156108116112)) (lf 5839167571) (lf 3244369) (lf 123151745286202)) (node (node (lf 95119232770189) (lf 7305793440084505690132) (lf 95119232770189) (lf 95119232770189)) (lf 120960977551514) (lf 9060220986) (lf 7896161336625625464904)))) (node (node (node (node (lf 1335435) (lf 9150548947436481200212) (lf 1335435) (lf 1335435)) (node (lf 91882494582086001678942224) (lf 6493992586751244533782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6510288977) (lf 1026930675263766600)) (node (node (lf 7527046280383705464964) (lf 134701181026340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 125907571875973) (lf 7305793448880598712356) (lf 125907571875973) (lf 125907571875973)) (lf 15906676941) (lf 1026915279751708712)) (node (node (lf 5972877321) (lf 6493974564656153624584) (lf 5972877321) (lf 5972877321)) (lf 121510062301381) (lf 3490073) (lf 7896107278036934131756)) (node (node (lf 55528357437477) (lf 693631314334793740) (lf 55528357437477) (lf 55528357437477)) (lf 121510330785941) (lf 3408231) (lf 1008916274136809536))) (node (node (node (lf 10000343173) (lf 1117012562409291866) (lf 10000343173) (lf 10000343173)) (node (lf 12416606375) (lf 7674737329858134196246) (lf 12416606375) (lf 12416606375)) (lf 15772475619) (lf 1035951068658057312)) (node (node (lf 3288473609) (lf 1103489673193881656) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768226848774) (lf 7674674288259443916838) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007251) (lf 117653516058664)) (node (node (lf 119857170497674) (lf 7231871349203642138632) (lf 119857170497674) (lf 119857170497674)) (lf 6375989323) (lf 3244337) (lf 109955995140148)) (node (node (lf 126455045701766) (lf 5903633724897170210836) (lf 126455045701766) (lf 126455045701766)) (lf 14430126230) (lf 3219847) (lf 116555749425216))) (node (node (node (lf 1368199) (lf 1103483072902791176) (lf 1368199) (lf 1368199)) (node (lf 2031801) (lf 7453223284083444187168) (lf 2031801) (lf 2031801)) (lf 15906676901) (lf 8043555121041219354652)) (node (node (lf 10134659219) (lf 7231754255613330292744) (lf 10134659219) (lf 10134659219)) (node (lf 44535120437257) (lf 7231952435987167510576) (lf 44535120437257) (lf 44535120437257)) (lf 2007261) (lf 1008922871206674472)) (node (node (lf 990879889489035404) (lf 7305793433487435923464) (lf 990879889489035404) (lf 990879889489035404)) (lf 123709085573325) (lf 3162439) (lf 119854284357684)) (node (node (lf 129204227498147) (lf 7674566191972782178324) (lf 129204227498147) (lf 129204227498147)) (lf 66526426865737) (lf 126452897726504) (lf 1035951066443415616))) (node (node (node (lf 1269899) (lf 1103496267847827476) (lf 1269899) (lf 1269899)) (node (lf 15235375299) (lf 909815091967901728) (lf 15235375299) (lf 15235375299)) (lf 15436906696) (lf 900805694897848348)) (node (node (lf 85771907383428) (lf 666607517949919240) (lf 85771907383428) (lf 85771907383428)) (node (lf 129206509478091) (lf 107758448476228) (lf 129206509478091) (lf 129206509478091)) (lf 3293449) (lf 954857684640104492)) (node (node (lf 1335331) (lf 6124985642184786214924) (lf 1335331) (lf 1335331)) (lf 14698586323) (lf 3473749) (lf 109958679560250)) (node (node (lf 1062946280693907596) (lf 882786897133862932) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14832853197) (lf 109960223064128) (lf 8265105225299742343240))))) (node (node (node (node (node (lf 548871) (lf 1008916275210747976) (lf 548871) (lf 548871)) (node (lf 3154468903) (lf 909808494898135060) (lf 3154468903) (lf 3154468903)) (lf 14832804045) (lf 123154362794048)) (node (node (lf 81000833945388945089052676) (lf 1103472079396962336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55531042054213) (lf 7305658340891777351716) (lf 55531042054213) (lf 55531042054213)) (lf 199018786078762) (lf 8634058096983858167836)) (node (node (lf 116558702747780) (lf 7231799291609604079624) (lf 116558702747780) (lf 116558702747780)) (node (lf 8634058124478226456714) (lf 936859779073704010) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3326221) (lf 94565516656684)) (node (node (lf 11476967587) (lf 7453151215494289850380) (lf 11476967587) (lf 11476967587)) (lf 14430134419) (lf 3244383) (lf 116555749425210))) (node (node (node (lf 7158066364012550996100) (lf 9150566961834990714964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450128) (lf 7674593214670058078230) (lf 1450128) (lf 1450128)) (lf 15101296800) (lf 1117004867103031372)) (node (node (lf 1187979) (lf 1103492970520854566) (lf 1187979) (lf 1187979)) (node (lf 8412670172896167502018) (lf 936838888352776228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925327) (lf 117653515960360)) (node (node (lf 5973155873) (lf 6272631650169745866760) (lf 5973155873) (lf 5973155873)) (lf 130305886822541) (lf 3195173) (lf 8412679162496524402732)) (node (node (lf 125905692565637) (lf 7674566187574735667212) (lf 125905692565637) (lf 125905692565637)) (lf 1098995421161226388) (lf 3539307) (lf 1117002666804314176))) (node (node (node (lf 13221601413) (lf 1117015860944175200) (lf 13221601413) (lf 13221601413)) (node (lf 1466519) (lf 82469681037334) (lf 1466519) (lf 1466519)) (lf 8634112179769926238370) (lf 136348502524016)) (node (node (lf 10805715085) (lf 1103490773510832196) (lf 10805715085) (lf 10805715085)) (node (lf 8486466154191170060422) (lf 882796792335859750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 134155586912434) (lf 7516717096)) (node (node (lf 18143888187405) (lf 6494019600652427411464) (lf 18143888187405) (lf 18143888187405)) (lf 13893198023) (lf 3473717) (lf 123151745286196)) (node (node (lf 26940786663433) (lf 7453160227091591118868) (lf 26940786663433) (lf 26940786663433)) (lf 66526426882133) (lf 1116978478823964700) (lf 1035945568885194816))) (node (node (node (lf 4899282953) (lf 134699301928968) (lf 4899282953) (lf 4899282953)) (node (lf 4765294659) (lf 6789149504627947126816) (lf 4765294659) (lf 4765294659)) (lf 1612353544697692230) (lf 981870486714007580)) (node (node (lf 12013723795) (lf 5534689829625983565832) (lf 12013723795) (lf 12013723795)) (node (lf 110514274869385) (lf 7674728336952530599984) (lf 110514274869385) (lf 110514274869385)) (lf 991297) (lf 117655261069352)) (node (node (lf 1318945) (lf 7674737322161552801800) (lf 1318945) (lf 1318945)) (lf 123709085524113) (lf 3342663) (lf 1117018059967332404)) (node (node (lf 1417261) (lf 6494001592850987663380) (lf 1417261) (lf 1417261)) (lf 8120967257) (lf 963864887317676076) (lf 1117018059967332416)))) (node (node (node (node (lf 1204357) (lf 1053952271484534856) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 6051252714582900473878) (lf 35737416622121) (lf 35737416622121)) (lf 105784551419033653416149022) (lf 9329049664)) (node (node (lf 112711552868493) (lf 1103473179177041956) (lf 112711552868493) (lf 112711552868493)) (node (lf 117111478853827) (lf 6789194542823244169252) (lf 117111478853827) (lf 117111478853827)) (lf 15772442827) (lf 1026906484464451612)) (node (node (lf 117657878806662) (lf 675614717204676616) (lf 117657878806662) (lf 117657878806662)) (lf 44535388921869) (lf 3260687) (lf 963864884029161516)) (node (node (lf 12013854883) (lf 6493929530858903093260) (lf 12013854883) (lf 12013854883)) (lf 1744981) (lf 3514795) (lf 1117015860944044090))) (node (node (node (lf 2483101701) (lf 981902374027870294) (lf 2483101701) (lf 2483101701)) (node (lf 1466515) (lf 7231916392896497319958) (lf 1466515) (lf 1466515)) (lf 1859683) (lf 1117009264881107028)) (node (node (lf 1695879) (lf 1103478677137915946) (lf 1695879) (lf 1695879)) (node (lf 8412670172895966150788) (lf 6789194543922755797030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317723467824) (lf 136347495333928)) (node (node (lf 50031738724379) (lf 7305649318299359805448) (lf 50031738724379) (lf 50031738724379)) (lf 8707854109071898132620) (lf 3326247) (lf 1008900882047959084)) (node (node (lf 125355399856260) (lf 7674593209172499939340) (lf 125355399856260) (lf 125355399856260)) (lf 52232775721031) (lf 3359091) (lf 1117004865827602496))) (node (node (node (lf 1105927) (lf 1117021358502314090) (lf 1105927) (lf 1105927)) (node (lf 4362543157) (lf 7305631313796454940698) (lf 4362543157) (lf 4362543157)) (lf 1603336999258325028) (lf 85766202261532)) (node (node (lf 11879456905) (lf 134703462727750) (lf 11879456905) (lf 11879456905)) (node (lf 44535120453701) (lf 936839987864404006) (lf 44535120453701) (lf 44535120453701)) (lf 8121147495) (lf 963880277192015912)) (node (node (lf 88521223348365) (lf 6789194527430081380360) (lf 88521223348365) (lf 88521223348365)) (lf 62127843418185) (lf 3522875) (lf 136347495432244)) (node (node (lf 31338833158153) (lf 7231817312605183361044) (lf 31338833158153) (lf 31338833158153)) (lf 6510288983) (lf 9328656424) (lf 1008926169741606976))) (node (node (node (lf 109960357789828) (lf 1103483073171226636) (lf 109960357789828) (lf 109960357789828)) (node (lf 13624713411) (lf 7231916398394055458848) (lf 13624713411) (lf 13624713411)) (lf 1892551) (lf 963856087936139292)) (node (node (lf 1220629) (lf 6124985639985762959368) (lf 1220629) (lf 1220629)) (node (lf 13490495625) (lf 891809489148756016) (lf 13490495625) (lf 13490495625)) (lf 3187075) (lf 123152819290152)) (node (node (lf 87046201075363972919820304) (lf 909801897828368392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1008921229322158224) (lf 3490125) (lf 116553870213178)) (node (node (lf 26941055082509) (lf 7674611227969055965204) (lf 26941055082509) (lf 26941055082509)) (lf 1558295504352788506) (lf 117656804573236) (lf 1117021358502264896)))) (node (node (node (node (lf 1335431) (lf 1008918474234003532) (lf 1335431) (lf 1335431)) (node (lf 35737416572945) (lf 720658409657204758) (lf 35737416572945) (lf 35737416572945)) (lf 53332690018337) (lf 963880280480464968)) (node (node (lf 112711552966797) (lf 1103490771363348516) (lf 112711552966797) (lf 112711552966797)) (node (lf 125908377182403) (lf 7674638258362913259556) (lf 125908377182403) (lf 125908377182403)) (lf 15906726117) (lf 918828887084204072)) (node (node (lf 2214780937) (lf 7453178234893030866952) (lf 2214780937) (lf 2214780937)) (lf 121510062301387) (lf 3227927) (lf 94565516705836)) (node (node (lf 8338730055520019054755) (lf 7231817308207136849932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1531270608053633044) (lf 3457381) (lf 954873077803057216))) (node (node (node (lf 4630618117) (lf 1008926170815397978) (lf 4630618117) (lf 4630618117)) (node (lf 1387137825643986964) (lf 792716004097916950) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772459235) (lf 117657073221718)) (node (node (lf 2214731789) (lf 1103490772168654896) (lf 2214731789) (lf 2214731789)) (node (lf 98530627489893313900199942) (lf 7231952430489609371686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059) (lf 109955995140136)) (node (node (lf 981870491076804746) (lf 738665111987978248) (lf 981870491076804746) (lf 981870491076804746)) (lf 5436465223) (lf 3244331) (lf 1053936878321745964)) (node (node (lf 88859811084653856798556166) (lf 7674728317161321299980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232641372183) (lf 3449251) (lf 1026937269984591936))) (node (node (node (lf 581639) (lf 1103472077786349576) (lf 581639) (lf 581639)) (node (lf 4362543145) (lf 6789149501329412243482) (lf 4362543145) (lf 4362543145)) (lf 15369789605) (lf 774704901304713244)) (node (node (lf 14027202705) (lf 6124949611188743929864) (lf 14027202705) (lf 14027202705)) (node (lf 44535120453641) (lf 7305793452179133595690) (lf 44535120453641) (lf 44535120453641)) (lf 1693419988264353848) (lf 1008918473160097832)) (node (node (lf 990879889489084564) (lf 7674638242969750470664) (lf 990879889489084564) (lf 990879889489084564)) (lf 101553901283135817486237712) (lf 3195205) (lf 116555749425204)) (node (node (lf 1400875) (lf 6789122476433113088020) (lf 1400875) (lf 1400875)) (lf 53332287332425) (lf 117656804573224) (lf 119854284357696))) (node (node (node (lf 352267) (lf 1103478675661520916) (lf 352267) (lf 352267)) (node (lf 14161600707) (lf 882793493800976416) (lf 14161600707) (lf 14161600707)) (lf 16711999689) (lf 1053928081825726492)) (node (node (lf 46732801187861) (lf 7453151213295266594824) (lf 46732801187861) (lf 46732801187861)) (node (lf 58829979623499) (lf 891820484265033796) (lf 58829979623499) (lf 58829979623499)) (lf 3178761) (lf 136347495825448)) (node (node (lf 15033704604) (lf 5534689831825006821388) (lf 15033704604) (lf 15033704604)) (lf 6107603027) (lf 3260753) (lf 128649974513722)) (node (node (lf 130304007577765) (lf 7453367392674450538516) (lf 130304007577765) (lf 130304007577765)) (lf 990912328639266970) (lf 123154362794042) (lf 8043735289215570313288)))) (node (node (node (node (lf 1597579) (lf 8412697198885266473044) (lf 1597579) (lf 1597579)) (node (lf 11879678096) (lf 7674584207470803320854) (lf 11879678096) (lf 11879678096)) (lf 53332287299617) (lf 109960223391816)) (node (node (lf 7527046286980775231620) (lf 1103478676869480486) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 125908377247941) (lf 7674728330355460833316) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 94565516541992)) (node (node (lf 2214764553) (lf 7305631303900850290696) (lf 2214764553) (lf 2214764553)) (lf 130306155323589) (lf 3195163) (lf 900814490990870572)) (node (node (lf 55528894308389) (lf 6493974566855176880140) (lf 55528894308389) (lf 55528894308389)) (lf 117112149942421) (lf 3359083) (lf 1026930672914726976))) (node (node (node (lf 11074084997) (lf 1026943867859796064) (lf 11074084997) (lf 11074084997)) (node (lf 12416606359) (lf 891795195497594902) (lf 12416606359) (lf 12416606359)) (lf 15504007363) (lf 123154362925152)) (node (node (lf 5435957257) (lf 1103490772705525816) (lf 5435957257) (lf 5435957257)) (node (lf 118210990497987) (lf 828753596807315494) (lf 118210990497987) (lf 118210990497987)) (lf 2007219) (lf 119852807749672)) (node (node (lf 1286173) (lf 7305658325498614562824) (lf 1286173) (lf 1286173)) (lf 6375989319) (lf 3309873) (lf 112155286831156)) (node (node (lf 26940786663461) (lf 6051207677487115059220) (lf 26940786663461) (lf 26940786663461)) (lf 118211594469526) (lf 3416479) (lf 1117009263874179136))) (node (node (node (lf 1630343) (lf 1103489669972656136) (lf 1630343) (lf 1630343)) (node (lf 172627285393450) (lf 7674584212968361459744) (lf 172627285393450) (lf 172627285393450)) (lf 15369543845) (lf 8264916049926136627228)) (node (node (lf 10403094675) (lf 7305541231908302716936) (lf 10403094675) (lf 10403094675)) (node (lf 48933166948361) (lf 7305739412282139934768) (lf 48933166948361) (lf 48933166948361)) (lf 1941725) (lf 1026937269984591912)) (node (node (lf 6375612447) (lf 7453367386077380771848) (lf 6375612447) (lf 6375612447)) (lf 123709085573321) (lf 3211591) (lf 1026943867054456884)) (node (node (lf 94569476931722) (lf 720657310145576980) (lf 94569476931722) (lf 94569476931722)) (lf 5973385289) (lf 9060614184) (lf 1053965465221333056))) (node (node (node (lf 1400971) (lf 134700107235348) (lf 1400971) (lf 1400971)) (node (lf 8338874188302428700867) (lf 936836689329520672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16644882632) (lf 9150485866255372320796)) (node (node (lf 954848892909928580) (lf 5903633718300100444168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 120410282221763) (lf 909835982286176326) (lf 120410282221763) (lf 120410282221763)) (lf 3178765) (lf 963864884029063212)) (node (node (lf 2617548835) (lf 6493920523659648335884) (lf 2617548835) (lf 2617548835)) (lf 14295916739) (lf 3490133) (lf 1117002666804314170)) (node (node (lf 1062944631225090188) (lf 7674737328758622568468) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832853149) (lf 109960491499584) (lf 963880278936961096))))))
set_option maxRecDepth 524288 in
private def p18072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c22645a388020e8a083c38307e50406083800f020115a61be85828563112c2b485a2854f0a9c00982b097e7032c04e4bf18a9608c25f7c3fb06fa0e925f6c37d07512fae1bd83a697d30dec1d24be7853e11825f2c4d916d12f8e2ab8572887310ec21c802697c30df41f84bdf82e202c25eec34909552f6e25583450849098e115826297b3061c0f143ef86ee0fba5ebc07b018e02c25eac00f03512f4e023809a97a301240d74bcf8a02157a2d8c2b90b6201a25e6c14701092f2e26581ae979302e4188803701112f1e05c8311006e13ba571cbc515de0b7c5714bc585a60b645744bc38076026a5e0c0e502692efe2508330963f010458f4bbd88be0abc1fd83a497770e0c1fc83f09773037c5dbc14b02692ed605d8037062602225c8c497172103b609a813901da0fc25d9c02f00d12e0e2228b829763111c2634baf880e2eb626684e0975701ec0ad4ba9881213825d3c23f04f309e413b84c6974b0d0c1624ba386f60e8a5d0c0d7044d2e7e19c8508973b03241134b9b804203f2594c00d16512e6602d80b0972f034c1b64b9586f6160a5c9c267056d2e4621b8494971f08ac12f4b8d8626021a5c5c407074914160f5850497130d0c1614b8788de0b2a2c7c0c70b1d2dfe01282aa9483132427049c7938e044c5204a0589f601a24e3c9c7023a28125b9c26705712cde2b883548b830bec5c280fd08ae16f607184c68b77117c0d54505810a14140ed421d843a086e275821a8b6f09cc13884c68b5f058c28445ad864e13822d4c03d165116960818595881205622c7c36f16fe0db2277c07309dd158e02f8b36800b015c00242fb8092158a0dac07316e501a6028806880ab01540da408980e602220edc07703b504c603a81308577015c15d42b980ae0ae2042c073010901e603c82fa856f015c15b42bd80ae0af20dcc055037106de02a81b68217014c08542f980f20be2043c073010d022e039808a80d7016c03545698b6e1652284c5bb0a11154e2dd85688a9f154c2a7454b8aa6152a2bfc58f0afd15be2c7856e8a47163c291459f8b5a16922cbc5ad0b2d12ee2e084ba8b1b17042cf45518aa216322bcc5510af1156e2a8855a8b1316a42c445258b5214922abc5bd0aad149e2de8526897716bc25d4b8580922cf2181c0810605027e03d809e813b01ec04e430581020c120dec05d0379079603f81e483bf01fc0ef41e380fe078a1d2c4cd07490b1602f82c480e30164038409b80f6026a04cc07b0131043e02d810e88c3132c23043ab899a0eaa1d3c4cd074d0e8e26683a2875313341d4406d80b201b209bc07d026d04d603e8134827701f409d42c780be0b1a164c05f05910b0e02f82c2966309d45984b2581a22c925c1c443004d2e062a3853b8b5a14ea5bfc32316312df60d6849d09c129060918a408597017c1654b7b81aa0db25bbc073017207bc01a80848a1f01745bb40a58a1e02925acc03b00b22d625bcc03f16552cfe01f8b3e89df13bc0444b4f80b6043c0078b4e96ef11c40de45b18aba13da233c4670b6216722b5c5bd0ad52dd603f80b0860f0204183430981020c225b9c02b011116fe05582268b670cd4028826b05ae0ae2286c0a50a1a13ec03445138a260292284c509014916c62df85b10975162e02480fc8a73162c29c45598b6615625b8c18703f9159e2a8856689df13bc05241f5808a07d40c381a88a17142c0524b6f89f6140a5b6c059007a2d3a5b2c05916c92dae2bc85510a0d141629c858b0a0914ce2d685328a231444052457b8b7e15ea5b4c22b04652d9e115826096cb033c0354b63845608c25a9c0c716a52d861a280b096bb03340b94b5580b2034417880708a5716cc29544fb8b6613ea28bc053014a145c085454d8b821532280c5bd0a0114d625d8b550b2114b62de85348a5301545ae44f1814a021c277c5090b7613fa002c5290a5a13bc27884f70aca00125afc50d0149001600280688ac316cc2b04b5d830606da592c03f164901ae01e806a8a2f145c2d9850c8a7f13c429f4005800a0ae25a9c07b029e2d4a5abcb570a512d6e2dd85288a3f16f428f455d8b76157209cc07d02712d66062806a96af16ec27b4b558b8216ba0f0c07f03c11686278852c836716fc2d041ab835600440d9413d80fa039409e4b5380860262037c05900dd16ae02e8185037913ce27985aa96a3004c01281a8969f03340354b4d80fa04f22c1c4cd0532101c1d144d98b0615320c8c4cd09b1063e0c78191098d2d2e0978148969316d42a1c5bf0a852d1e5998026968b086439945838b82150228ec377072913d62a4812b09ea14722a2c5c10b05148629085b70a890dc60108023088d0ca6203849d053e0ca21b4c36901560dc25a1c3c516830dd41c94b3f80b2033c0354b3d81c203f258dc27516352cee040834704ea0c2259cc0dd01f9158e07e8021035d14662b185a90a312cde162846d88da131a59ac0ad015e009a599c1890316131a598c05f068e0b0a597c0e307192cb626083bc96570334594c05900d52c9e06e80fe964b0164178806c964712842704b218992136258fc05905de01b258ec0d3044d2c6e040834706052c6621184e085c70d0c02f82e304da0b1225ec4a1097a2c5e20584e08b2716fc2c94b15897a2c4e2508b1188061382587c35f06ce02c209bc0ed026d2c361bf8381004d) (ReplayFast.packedGroup 6 0x5400584cd0205316e4b6831111c5314e05780a906320db2624c4cb1857127458b43cb87960d345278640954702a40bd499987c626645514acb80be01745668c5b15952a8e55282e11545293e271863e946f27fc1708a0091fb016402f88fd11ea271602d89c5023a28024d2c2d905ae28224ccc1c30bb123f647e82d9141923f602c88fc92b723ec16a88f890f70b3461e43cb88220f2a2d8c40710f50f2e16680af01520f2c1b785b090f7005400581028b6316c402c83e512e1178e240847f086a11821e5c4e507960b64169887b0b620b341a680af0152017400b836f159e2bec1f18aa70386178a317c05b148602a408b817b14fd0f8e22f8bd087970d344ad83e307ae0f2c317862b0c71256e2d882cd015e02a402f836f1601243e2a1823890f716c416680af0152017c43d836f13fd21ee2d882cd05b230f450446438032002c26684cb055a21ea316c62d149e05144d2462d828e05044cc462588b613822d8c353069a16c22f6c4e509da18422eec19f16c516c627286468007002400185b08bb72f3c04345d58032002c22d82ac876b127c270434d8bb617542f6890f069a02a40bd800b002e29ac0e181c718a606bc23c8c47044e29d21a6c0a902f6017c02d80150016312450b8a7902260ed41a645db8baa17b4054805d00b2002c00b894302f6248c6238479044e25640d78935037e31222eac5ed121e02a40bd85d3015205ec02c89231892175430382270c7e08644ac45d586a605b430645d380be016c16b8a3f0ba3045c53c43b593be18ac081434d869a017c02c85d90bae17441da82f308f211dc14085df0bb617741a884310ba6112c14c8599185617522f6c95b121e02a4005801702f618542f6862508f206bc62f8a368bdb17c41e783db0bde18ac2f64625869a017c02c82f308f218ec32183510c4a0a641ed862c98bf067c054822700b6016462f8929023a287262fc0a900b601640e3890102f6317608c891894370ecc50d4ab18bd6067c3044a87950e07345584c5b80be017402c82d505c224fa62ccc5907860f5c30b4c598c360f143184c57833e2fc262ac1bf038625625f8cbf117ed185650c862b0c29314e02d805918a3288449a811714c1313e4768115120131360e3812313c5256e2ec895b079e18ac2eb4c4b920a04544784a378016005c0d7801514d62b4451581030c5628dc1e785d90be2067c31d4a6b80ba016c02c89431452045c5354ad180ba016c02c8ad11206048c4e04ad180ba016408e811511dd28ae02e805b00b228aa51bc00b002e06bc02e805b00b2175c2f78633033e28ae492811d1435286650c863107ca185a50cc3cf07a6186a315c05f00b60dec1df46158c2a0f7c1ed861a8c2b18ac1f2861492b717641ed85d4921f286402d8a4712b6243c054817b022e2a0250cc95b1456243c02d80a902f6049450c4a2b92b60474487c05f00b601644ba890f076625aa4adc05b00ba01644ad8ad1128a0474515495b80b6017c1e085d712b602a40e3822700b62bcc08e8a3692b7016c02f83c100b225cc5d0863512b6175c10c8602989317640b685cc988f186c0b685fc988b0c742704c4381ea2da42a4857f183d310660c8b68987f071c0e18a8e8b9730fc2e6824f0b9530fe12b82510bd530f605780a906dd001600281b69877099c16882b69873040c07e8a0588120e8a051c2b9014606da036c355140a15d201dc03b00d930de0098019003e009458683a6985b2cd41624bdf86960b125ddc0ab02f5169e18d854f84de0c0a288c05302ca144213ec27d098d01b6062806c899f095c12786ae896b0a940248460896310946008b0e891f0d24247827d06090b8e6168425048e0dec26683bb074611b4171442997be10a2130c4cf09a212d425884e509c6139c5dd85a70a9e1f843e58c370fae0fe4083812d04c21de261bc60d0fd2183c25484a501621fb43bc825f04c20764096812f0e2e19e4046840517be05625ddc7e10f962eec30687e90c1e12a425280b10fda1de4242848705ee0bd40ec87ad0e2e100c1b2808f09420cba5ddc7e90fae12945dd87ed05ea12122dcc54b0b72135a61ac05b021e006c0584c3380ba06f400e80b08afb0dec2634451807a01ba1ccc287073215f42c085970a96114425b8234983710cc22544b3896612d460d4429880a10a22b7c56f0b310ac621982b109090a76250809703f90a46148829d004d30c6219844d17e32fc42cd4c2f81de08d22fdc5f90bf530b61bd83bc985715fc1c949d788160cba4e6c9d7139a050c4c04c2387f2308a614c44d184f165c2a34c2588022fa2594c0a71651308e040807d07e930861ed851c982f020403e83fb182d307e1ba83c90729122617b8488983b0ddc1ed80f518370e541198c198a9616022d2c07b0036003403e85a502a9305e1be83f6982b137c0ac4c1388d6131a608c4330899266e05382228dbf051c0a0899a8bf3138c2fc46d5828a26a20c6c18d0379065636f86d5050a1b320c9c193032a131a53ec417083e25ca53dca7d1612106453d4a7d8826107c53e4c0f81a602c2606c34b0591302e0c381de9803016c6004c0988661142603c30f061a260a427c4e709d6213a602c4eb1079300e4c5811d12ed300602f83c097ff0fb417c4bfd8092040a5fdcb6f01092fe60758b4c8303080c0c081e903b52fde218844c97eb)) (q (ReplayFast.packedGroup 6 0x8400781ae8d9709e45d24003817a000a15dc267057500161a484930955000e00180048c870124082463585123022111c2230daa294a318c0d701a610aa314c0cf044d0a1e14482870d95188e0628bc28c070df41f945e78882009a2eac26d1711174e134830d05f117462378bde8b632a1c0e385b08b1f004c1378c38831f063c0de455785b60c4c01b80bb066e099c2c78c3b0abe15842ab857505160f6c1aa458f85b60c4c01b80bb07920f3c1458be306a916061e483cf07aa20aa084c07100de02ac00982c28187016c166858f0186042416c82d7148630f406185810b1d170e08f8a168b030b3402d810905b20b4c51d8581084e0b3408482d900b60b5c52182d314762be44428b188213016c02c82cd10aa243416a82d11216241c57c85c3021113c609088fe897b102c0ae436b880e0ea2193c5a1036d088e0a381411339030e11181130185042660085d28187088c08a805910ce163c11180ef0152044449180c312c60b3c4b8817b02e6108c1d58c0112ea0edc3148283050e188c6158632818701641118111124602a40bd82cd0b02163c02c822301de0444491836b12e20cdc02e89430152013c00c800b02e604fc46f8b1d0baa116c4ac83a517d20aac10280c3097a0c2c193860311ca0424039803309e10dae02c886715f22c6457c80af015231141b545c38b0213822c7c2230b1e044c02f805b024628fa2d8c1c3152516b60a380b7010d163e111805900be016c484811512d1160600c800b080231ba277c4c107510f8e203837b07510f2e0f78088864b0c942d6431d859a1202159c5810a9608e2112c26109ad088e11282cd0032005400582230806101420082a9056603fc1e542b3802a002c07f805f00b20acc47a82df13e90ace16c82d111e5088e111822518020b3405780a906d60c741598a190797017c02c88fb14020b4c4fd42b3844a0b3411180af015216c41b54223844a088c600805f002e13bc159858f07c60f2c56585c3160229e416e841913322bda2e1c2cd00be016c62c82df05c22bd451e83a1076218a21f1c2b30b1e3004166805907c6316416c82d5075e0b4431483a112c10f8e600805d00b6005c46782d305ae2bec5678a4307c60edc55381c30bad163e054815102e90ace00a800b080a100407f42258446300402e805b00b2005c11282b309de163c2e8833f0bce25644b8890d1286030c10282cf076e258c2e183e30a2224d42d0862f82fe06fc02a45e798020b342128a188ba3017c02c8c0100b6259c4b4890908260ec421286308b1f300402f805b0b1e2b2c2e882e1147a2bb41d886348ba3017c02d8a3f084a2a8c2e8458f85b20b5c212862e8567089411182cd015e02a402d804f002e179c43d858f05a60b6458288830c86272c51a8a3b017a071c57c83e3163228841b68a17005e0c2c190815f05662642321c2230b1e0b3411285e705a60b6444183b7059a300432186351789220e02e8643158d163e2f382cd00be01742c78acd05be190c561458f8bce21ec166805f00b6163c4418a3f05be28e457c8b19024a284a2c7c2250bce0b3402f858f15c622dc633458f844605942f3887b059a02bc054805f009e005c102811d022e233453c8b1915f22bdc2c78c5306da2efc4dc8aff09320cf40f18bc703d62b6a31ac1c70bad179e112822318020b3405780a900be016c02c800b002e2344433895912d224341db836d11be128424c83230bce078c31a88e491bf016443384e091a3088c1128c01059a02bc054805f00b60164005801706da2344430895312120ec427084a109320c8c2f381e30c6a237a468c0a9059a02bc1b68059075e0b443218c6d12a20164600800b002e138425084990646179c0f188dd0c6b2df431a464398d2319a2e9c2cd14310896166805f00b2089427785d311ea214c47d82d118ce23ca2e9c22509de0b342e982d305b2190c63389fa8ba7017c4e244ef80be13bc4d28a3689df017c02c895b11e908961118c5f059a089421382cd187a300427785d31432233e600805b00b2248c4b8890d08320edc31845d380b60b5c16c8a7f022e290a277c2cd187a300402f83cb1432174c58043cb9802017c02d8059123e25a453e8909076218c2112c4e1015e02a40bd8425172e12841124223859a23f41e584ef119e0b4c16c8afd11a2088c58e842c84470b3416982d915fa2c1405780a904460db257ecc7115f9234627788cf11a223f2631c1a104722c0e613845291a30b3416982d9160a2c0c4684b0598d2232a581c2d905a60b342708af915f9234616c82d305ae0b3402e805b009e00640058017159e234457d8a4315e213841f180bd038e116c2ea8aa7055618ac017830b09420c9c4dd81ef18e60aca294c2070a512be605780a918c5233e27788cf11f9088e5918222919f0b3405780a900be2c1446782df05c22be45818c6b18c931ce08485e698e3006400583a118df100c154496b85a2254a277c96b11f90ace102817f03de13bc04482b30a0614ac0db4c6d80be0164433886105a2217a62ec90118ba24d231ac1eb03de249a301c6350c0608542f34c698032002c26684cb055925ae166805f00b225d44b582d505a225cc4b28c6918d70064005831d07420aa2634c05900be25ac4ba82d112ca0b544b98869059a319e05780a918cb1384631c31f06d93186054822698bf) (ReplayFast.packedGroup 6 0x265661284010a7b012c1d1452b992a26540a28a4a843b07bc05c852b0a7a087264cc0df01c60fca64bc409075132560a38994992702d40344a4d880e0eaa4eac42501aa109a4d1c9d5028a05044d149d5932e051c52649a1934226124e8c98b13aa050c4ef49cf939e050c4ec49a193b6050c4e84995934205044ca47678dea1abc0d086a08c8b066c0ce87668be719142f481a10be532460e38a28991f323c09281171469323e64889048c0f323c0928606992304644ac4a2d822e28b2647c93502322402628ca35120a0b645184be78b7a03f25d6cb3317a12d261e884d104a6135c5a48b9691cf04644734aa38326077a527c40117592886135833b0571285e0078a168e0f1c0c5b48706942f008c155455b8ab6141a4d8c49b14811906072810e8c7f00f4081463d819a05ea1a3c34704ea0b2a31dc3f907e518e626283bc8c672c341d1461b870e0efa301c04d1361000e10280028bdf0d0c1dd450d80a214322e4c07f00f607e42e445d7867e30ea20dc33b04d60ada20ac3fb0c050d362ec841b069a139431c434d8bb2106c2f780c30c2e0d3420a805b00b2002c00b8479154618cc2eb81af033e3142303c117144117b605e8068883717b42ec83cf0bb202a420d817b00be016c50b83b714f117b61a685ed0bb117de24983048be302bc24d84aa897708ac25d45d98bb218fc2fb80c30c3611dc2f845f789c619022f8c5f117ce181a2f8c63d149e1904061861b0be211e431d8431033e21542cd854b16c617da5f3c24d0be124262018908977f025c5df495b8926256a442c49d17cd0f2e05c83ca816f02dc4424c8d87f2041a626c0dd021d0b8e20082e28b1f09ec2c7432d83863132195c32d09be0caa2dcc5b916d1322e0788b68991303dc5b442a980960aa2643cb4b0a422da2629c07b01020cc2569c10d0779133e1be8381169909fe1c2827e84b7314c267825a83b307640f84a8f84ba2a3a546c29f0665272e14b837f075126c604089ca935726ac56989b303da2a624d5c9ab03d207bc4d849ab935607ac5464c8598fa320e1c184c684bf076412f4c81808201ba467c037119d2f560108bd4939709bc01345c38b86277c47d81171395170e59a85c312192cd608881131245253e13d830287e3043c124425b84aa096c351413387160ffc1f883f3060a04cc59a492b98fa131a468c94f125623445424c7f83362d8a570c24915ab03a42634a9b95c22a6c0f48ad498fb08b463f494f98fa253a63fc22f004d31f60e681bf127531ee1c3822f098d31e62048b0d004e03e41d247f587b61fd24a7caaf11a2253a63bc04b0205314e62984cf04a21b22520c405148116f607085bc98eb126c2704bbf88162efa1f8c3ff07e131ce37b824d0fe131c626a89c498df126c636c40509c131961c483048e47006c632471d87c20f5427387b08e371c6c1ee83c70e391c6e39183d10e350c6618c84e096072c0c11845e5818617923f6c4e30fd931ae0d0819f0d4131a613682c6890b10cc242471789ce138c38b437586ee0dd43e04c6789c6139c3de4c65801a040c5d5439981ea0e6262fc61109d6191a602cc050fb117f606185fc86bb0d941ae80b098b310241d245e7898e10fe21f85e698a7133c3a74c4596d60d5260cc55309fd266660c83968c6b266431a4c3f89d213b43de40a5814a16242074a3f81ea28fa61ec409174530ae0898a34890f10cc2434c29834230c2610c0110042040a13ec34904fa0c221c6c02507190c5617b8314983f09e416548299332114a3dac7b509d620a2604c04302051fd61f283cf0fe91ff61ef83c90ff92f8e06a817a97bf08643844bcd808e056a5e3c21504261b025a1c283168520ae07a8c20813b055c0ad80c701390f5e00880250551024e205849d0026024c15189fa878b0f141eb83e70b0220721e2c82b178e0f12415c81b10560f443fc4bc7878e0f743fe43c590120f14418430786920c1a312c4cb0c492f16053817b0b492eae03e8baa978710ec0cb4bbd818e05ea4fdc9fb06612e9619880cb06dd2e5e0cd8230971b2ccc0d44a39834228e25bec023002603f2582c441098d2bfe02582aa95fb30a411c4af987f62eb2565c3fb06fa2a1e0268049075129f60d0819f0d25294e0778238947f0f7c1cc4a3d8512112a51dc5470b2e2fda13ec27b04f928e60cf869a946f139427386709433032c04d4845908a23f627288fc9427067c5fb4a0185122d024fdc30906820cca4fac9f509d2138c41549f59052139441649c5938a13ac27384ed108d27164e284e509c61f824e2c7f109d21f8a422c7ef09da21123b1c76309ca139c3a347638ec613b43a749a58046004c081499d802606ba3f6c4e70fd9006600c80af061126662bf859892b70d240f28025061125562da83958a8615ec11984b9072924c606a836e89b313645b1491f923e13ac2768760923f1d1c274874c92130d842124843921213b4275884292131f7c27487ec834f069c23049078d2203dc41648fd89ce1f7a400c4e909da1d321ebc3d707b20f0c400406d817e01b247ac04d1779141605c850491e7033403848df81a605ea1e5c035079523460e48c3e899f0964267457d899a15f2467c0bb171922160198bcc8ba70cd42e945ad806616b20dac0b50369220e4418931038e2a52441c1bf0386255243dc0f5183d21560cf844c8dab))) (q (q (ReplayFast.packedGroup 6 0x166c2a58b630be933662fe84e308ee184266bc1cd12852f360258bcc826f0df409b4aa3954612523c9c4e90f25269e20483aa8ddb0c3c0da46ab8dda1aaa424c849028a050c4ee484980aa05044d3481189ba10923d3c8110f4a138c3d3481189ce13ac40846138c1e184a3f3c7e709d6212266ac21104321ce25b5c335061e0d545b5808899a710041d54cd1961a0ea2667c11113e532ae27186c698e70de43d9478389c61e0a5e7c4e709c61eb2372cc730ed50f661e383d90dc91a8637b86a1042a1b22597c39f165d081e3218cab08c1060e0c1820703b52d7e03485d7005a01522fbc3490bed28ee4bf8bcf176916be03a85ae889f0b5c001436f8862067c227407780ee080c5af40d781ae0dba2eec19f14761772666c0ab02e5332e64d84c11109177612685dc969704bc5f2452396d21524291816b16953326275878c998f13a43eb4cc589d61a2a661c19f0d81330633c80f10e9932be1a4830299271bf409088e6988301ec0fc401b803603f2290c101132a03f20a4c12f191214840a44be185d2174219ec07507da0cf40524bc186f6168a59ac2cd00d128e62128b35084d1d6627587928a3b310428e474f94721d3a331c66301e603c43ac468184561a025b0c23f077d1cee3c3866901ee1cea5a3c2e508c1041e5e08106897f12fc262897c966b03545b04133804204ca582c30d0a1d25fe19b897e9603035c10f45d78056324a1d7c3af0bad2bde1fd8be094b3053c52c4af58296296a4cac37b1329170602485c08267003c0994505840614124eac115166926f61168b0492cf06ac0d78187149525760248b469037124c5ec47f98ff226f416c82d505a225823fcc7f910360b7c16d896690372bd4170895c8ff31fe457b47fd88021092139c27303211da60dd81968e971da4275874a8ff332bc580436d93aa0db4212418b8316115c5e8414981ee052211bc44d184e08da10ec1bf04391d960cd819d0ec91fd63fa87fd0ff20f4c40d4cbf880e0e8a65ecbd50c8508de11582369977067c65cca3b047109260c78248947b10c451e427386f62fa41d1804b055609cc13683bf047e15f258bc499162d2e2624b8b88996f06842c9854319421132500c3c3140132d608b811911c92c0e07880f50cd91b661158b02850f2584187895e832b0a1c0ca86d897ff012c4d282ac8da309e41614195832a0a1c14186d0850f0a1c0ca434186820c0a57ec33d17fd055e0ac804302ad2996024804502b505e605381789433010c50c4a5b81be04ea52cc0c70137010c04d491b84f20b1a48cc19f15f9169e24a81ff0692169a3abc19f0eae08e240ec81d123224740e18a64923307340df891a903b296c48c81c714b10dae150836a8eaf309c2274681833e30c2330c4a1040112c605584b1085610140b945818b0203cc07a86608b031a04078875687cf160440e83e107ce206a659c69101e21daa40ec581106216041ed881c995f26f416e8968987712841b64b9f86f6326a4c5c2991499260624f846091a703045cf405580aa234c4c0898a980700c416e8cae973311bc6064979809a117c0d7497785ae32ba0dcc1b9024f00bc5ab405592ee01544bc898b0486049a5c9c03f00dd2dce19b82cf16e526064c08c02971310dc2304afb84da2bea5a7c0d716c12cae24981e48a33042c28c841a930304a41218980931b0ba45c44985838e17b24c1c0d100e125fe1678b9292fb064c0f2497792ee015465940bf817e14322d0c34b059515960698b988a1f0cd41348078824f049c4c04055996a26144c68b4f0a1e25f40668b1f1316260c61d85650b42089c4bf820500a9143e59580110a1d32d617588f292f709e4162405592f605fc02a81bf163a25fa4bdcb7912f532ce659897895ab039c56a4b5796ae01a2659c119131532c61778c80931b0cfc4c64b4f875a32c45a7897699630ecc4c54caf817e01a2603c04116552f965f28b6695f70b942e849cd811a05724dec9bd12c60b5c57d49bd859e0b4c4b8441f883e104c531452b8a56273237ec11d024604944de465b8f7e19ec07b874e8caf1bf432d80f50cad1bf607880f30df9262660389f8930f261c50183111311261e189830d130d218e42f868310c506162658185035d32b6264825d04b621ba082c04302091a0e02384cb099a1a0a655c04b02091a0e13786829953132412e825b10f10d5e5b58356994f132412e825b10b92e063518a7d0d85274606780709343124c19749278022009415648db893a236a111c22313a1236e203829f18a52366006801d035d183e27384e30c1d23562508b1683b331fc5c081d88c5b18b44d041ed91b207b446a81e911b507b60f581ed1251184e30984eb0c91236646c892703de251a277c407053e13bc4424ca580fe02045c841a7893e0a940d34ca383fe032404d443b8876069444243b589960ed251cc4e30e991d7e26584c909011cb602681ae8e0302fc05e88b8837305fc0e181b88d571aac3af819d0e011bb651c872d03361bb2650c4b7046114d629a844a864f15940bf8205064d327e3df84e30f7932760bf81b7840a06da2aac55d0aa91a0e18d82ae8bb702ec20d830f0bb5198e34180f50cc52ea62668ba895c313341248ae10afa043a5bfc01116fd027e021809e9937101c14f83a282df10640b74c9587f2101409d4a4b89be07f2319c4090c65) (ReplayFast.packedGroup 6 0x244e27384e30fca32dc38b425989c609623efc4e50fbd244602582ae8553131c2db839f0551237617189c491af10b41f3488398e61ec243dc0f1190d1fce26087f3087121560248026901f12845d7480d89961274588477989ce1de233ec4e30cf9202e5c884a7060503fe2de80fe870f0e1c569452b8a5628da368c2970da10f660718c768493130c26084cb189a09221e6c3d907991b4621a82a50da1201e26a825a8fe703e464b479f899610dc63d437186e216f23cec28f0a291e6e26684c68e3f13341be84c68dbb14f401346d1899a060c28f43cd8db60f3436e459183f616440fe453d8a7a0e9234ac3430da10966273874c84ab096412a874c8cfb139c33c464789c6139c3f244d989b22e3a306c37713322da204bc09708160562304c609012e187a2c8c045035d16361ea84d101e216e2243c5910b1a121a2ffc499175d042e306810b050e17fc31dc40102611836143810b08021832319c4df0401187e2048bef074a0e040ad46078c0e3174530811d141d185e1158c2880bb017462d830d062623820adcb4d02b518262048bef074a0eac1c0837f169a182230acaf71699184611381f88c1b04c42758620850f0a1c1a64609979a0aaa301c1fb173a07fa2f8c1ef0d2917ae20284248017002c66845e780162572214c00b085110fe005843e8bcb002c2f345df8016180a2e5c00b169d147e005892a8873002c21c4519801618ca28bc00b190914560058c7886bb002c1ae44ff801631f2148c00b05210fd60058b74867f002c60742b380162f5a058c00b01610ac60058b0e804f002c013418380162c320a5c87b049e0aca098c00b1471044e31d8c6507e903b607683f48217042c08987a501860cfa089c10b050e030e1fc80c28217052c24081310216060c089880b0f4a1c7c3a881a1045603d41278237185210c440784a51019044e08984eb0e121cf40d080f5046e10cc21887a3094a1e820c1c1830992235415887a50ea20e3633e824f02d205221a6c7a5067f13b440342b189421324588828789d20a1a10bc4a1012e07fa098c131042e1e52098c18302620ac4145814a856306b440784eb0f450a2e17b828905610a1e275879c842f13ac3f94083825e020c4c9420f80420e320f6c4a7129d06b6252847c8307200c0b0c4eb0f35052e3fd84eb0f2d04c6405811389d61e7a085c77d09d61db206dc4c700162e0a061c00b184628e2057c14b02e502a61498cbe80eb29640a780fd0202038c2c1405f95aa043a02ec28711b9016e133828a80b306fc42c4019928224cc0df8956802f279c47881c313c500561fd8bec801717ac054805b00b2002c00b8015015e006402e834d0b8605cc08981ad00be11dc2f88a4080bf006400b85eb0bbe005402e834d00b2016c2e185cb163a017c10c860880bf016c02c8959185627ca02ec0190bbe016402e89350c1a31844ac405d80ba177c0e38c611289017600c85df00ba29ac5458b1d0c1a2ad200cc5df0bca184458e8019128a071c0e68a2a803317942ef8611163a017402d805900322414027c903037e240200cc5e50bbe184430a8b1d015205cc0a7814b027e172c02e8059009e006449c891311ae28ac10b820f00ea05845bb84ff0c8e142200cc5e50bbe184430a8b1d015205cc0a7814b027e017c02c833f037e254c48a83b301b6058402c805f12a6177c061810b0a321454441852d0a3e04c41f5801912b6120c0f68183128d0cfe2f285df0c22185458e80a902e6052c2e5805f00b224bc49489110766085c107807502c2036c28b833f126d18562ef805b00b22b4430b8b1d0c2a06fc6274617824604740e189be8c2b016c02c8c4a8c23005c00a800b035e044e08985ea8bcb00542f5805b00b2005c2f2834d192618422f2cc610bbe017402d80590bb3207464781250232181c0df8902869b2f44089c47904b902be2ef85cb0152017402c85d902f605b40578611069a318440e40af8b9617640b680a902f6177c02d8059015d00562ef80c30152016c02c801502f6311c30a80af9246170c535834d0386298200acc610bbe030c2e5805f00b6016400a80af0c3e086448289530766300430b40af8bbe016400a80c30b9621544ac4015815e177c2f58015002e179448e811312d625144f9858b17a217d412e496b8bbe030c42a85ca923b017402d8c911469179605785df0186172c2f288558432187a2f2c11d024a048c2f5805b002e25144e18a1117a2215412e40af8bbe172c054805b00b2087c2f28211191e02bc30ec91d1422047453a40af815e18724a2c5df00ba251408e8a9903862ad24a2c05d00b6287447fc1c3144518762ef85cb0bca0844054821f0186016c02c800b002e06b430e819d1252287408e8a98815f02a40b985eb015e09742398a41092e12aa1a6c015069a2ff242ac0a902f617d40b9466187d60c0a323c05f00ba01644a2833f127d18ae24f8ba88c23016c02c86fd11fe0454475460d80ba01640e681bf1285182e2c9854319422152304c4e70c8d17f604b86608beb127c52045df8b9613ac2ef45eb8b96139c5908c5e869b18ac1a645cb8b9617f22e6c95112d625620e2c1c51251172e2fa86110bd602a402e80590016005c2e6822708f206bc2e588d08beb138c30645eb8c1a17f427186110b9a17ac23c86088bd7336430584310892092c2f58ab110aa)) (q (ReplayFast.packedGroup 6 0xb8408e89c88eef253456d82d315b11da63f9870305a225423a3c47302151c7605382268e2f2d644c9807083db2eec49841df83be07b2381c7eb15251bce10c89468dcb23c408a8c508dbf108c098465389da194a2c7c58f05e51a7634e821116891a7634e82150de5095612a86e48c5b268c31682cf1092294442486df13a5069e26081a703051b8e5be8c3688ff0d2c23f46a996660f7234fc45512391466224847a87e304b45b3425781ee1b8a0e4c1c904b5093e127825104ae1d12127c6bf049e1aa21d2c21904221c0a130c3a504c21a7a1d2c19d03421ab20e7c5ab07e1072e262822d045e14f41d2851901f907261258b20838b13b435541c1838207240e289248383072c0e081cf12711be628c80fb0536325a36dc0fd00291b3e2758746883f2e2c15583a687bb064c4c443d1883e2aa21e3c3d1078e0f74367455588921be202dc55500b5056e0688332812302440ad46b380fe310228cc79d0a311ac62f38677804a26722dcc2ed0745163658a85a289a3154c59b40ed811a03b43234149829224aa076c80701d90e5e144839681db03b45e7425382d221ea076c4e701da09642dc84e50b1a094c3ba822b198630c2129c58d0866094c1158c31033e193c2688c1b0b36152c64544d185c60a0466985a301de0dcc5b485410976134435e42538866199407882530d61163626a88450cee1ddc171858d0f9103b627382590b721354359822b01da30c40cf864f0db6306c2cd854b19121aea36dc2890d7503b642287bb0cee03b414480f70c1a1f52359c7770cca1dbc219828901ee1d5c35845b989ce32ac271874d033e1de41158bf1094a1fa22d3c3eb163511fe3118bd305e5052e07a814a889f071c22740ad86be02b2220c4410db502a61bf80a8867b058c19e4075808601d2227c337089d0fa60cf86b284c3067c38141bb8512114a083c4e30b010236083843504c22604308808d034e0a5c27f84d5086a09740dd86d0811b041c21a82611302127c23a84a507ae24ac0238955131207ec046822684c3041c130847509aa138c273871712d61e9c3bc86c70ed21d32130c4d504b6041c23a83e909aa09740838221094a078454d8716820f041c6384133852e0a9460b84ff026610e438f4107820e10141308bda852302ec5b54261820e135423f8b8905da17aa083c80704c2041c4da426189c6139c13087790e9a33042dc4107820e135446e41498086254a083c8070e3a1e3426a89c50f3e2e240a48437194a127c26a829107f20e0c08342918b4e0a420a4c1490f1b135449f471d8e3a138c33e84e70f7a12cc3a6414989aa271421b8b89092e13543c689f705da088412e825b0186202c0c688d10856059c27386b10d7e193c35d81490d4527ee2d887eb125d2476260891d192d27de177846093770dec5698999854a0a5c194415b8812003c07d815a840f16f4103495587ae07923b4c22b16911b6e11687688d9b0dec5f4853d15a603f226bc2ed08490f4636683d10db512ce07b84b312aa135a4c9c0cf0401254e0f2898887d3138c1f483e10ff5041e08383bc8f1b135423f409d969a02722d3c1dd0b4d1a863c686a08da713ac369493f938a261c49f461180fe01ec0538610927f26ec21541ed83da2e42426cca50f1d1a4e2758692885b23cc5aa842c8fd716c449f81bf12a51e3666a87f119aa1e32243c48718210a5614a89928f272ccc5d8409d94ca02723c7c4a701611e3610987188ddf13b437742f583ae0bd45c846f18fd62132374c7930f1d0f3627184e50f190a46148847e8017266400543c3879a1bc437483c30dc5273e1b083408ef713a43e547598eb21dea4ddcccd095520fe4dd84eb09da20fa4ddc7db09d21f92405c80b04de2e424d1c9a3139e01523f5c4eb0fd525de017897693730bbc1d1465f82da197a234c43108d11de62718778936b138c27383d50f95239624c8b108cbf05a432f4331866223924c8cc0b0929262665181fa86630cc44dd4987868a12aa477c987131227da21ec43d0af923b647681bf11dd0b5e4ac8af105ae2bba49ec991196a26a2124c43504910cc617082d7137104a620383308237046c55f811d1449046e094811b1451143649f82d1127902fe05f850d016a26d213dc27b1825279e4f38c55126a071c54c49e7956a335c5454943926a2a9c16b8aa4855b012c15642a7854e1fe2398c7311285272e4a18acd05ae2b3a394cb410e511cc656382d31599074639c84e90e6107260e881cf03922a0a46dc02d005601523f9c2df05b22b8c0e68a9c8c2b12745d741bb83762b82194c43909fe15f2089c8db053e1fca005c00b09dd02661c086148017236c14f8407093a272c4fd8045001610ec04c80ab01960c2419440ed87f203b41a483050226008c09a49e380fe01ec053822703f9270e26083a6937f01fc03d81fe9107183c098437586ea220a4ccc29f0029264e24e85e292d7135427188dd0f9525760b5871092b705a433c494784221ca24a2c4cb093e31b249bc2130e1d17f658e85fc925707940ff4923802201ba48ec0fb01f210e237cca7d1702067437c4915880a04c233cc67902da1a2a0b7c27707450306060816e87b30e7c1ec458f84e22cba099c02302650876102821c8963008c2c7425384a62462056c0ad0961234e0af88d28373070c0dc416f82be05ba001c1c70005) (q (ReplayFast.packedGroup 6 0x1b652d8a5680a7034455e8ac100a6015e2098abe80a72b040298ab90a1226b40478a67019a034c004807915750026066893b0056034c55780d1157a0ce437a80b300120d540368573038214040da81e703d61a52004c0d3155e0334039805701a22af419c86f5016602ac05388a106160c4c064848f156e2ab4137854f04060c1424180090a6e14b429c84fb0a1614440528163144a013452b80e50a2d00260f5820304de015c0ed818102fa002454285df0716033c03b816302ca295c0728a24819f158415b83ad076e23d46268a24811f01cc02b80d1157a0ce437a80b30156057c04788d30a1615c42a2852d06aa24ec185830f0626033c55d8ab7155e010417786a4811f034455e83390dea151449d80cf155e080c556808f0aea15cc2b0856b0a02082c55d826b061e106c57e82f9076e295c1f5813d1449082e0688abd01920f2c54281871655032618583130bee09bc55b408f8dea034455e80b311420d54185830f011e2aea062c3eb0a9d029649d81c112ee2a12047c5f704f60012029c0d1157a2b0419c8551014a2aec13a820b135a0314064893b155e080c0298aad0aea17dc27d808f0636206c55b81c11805082e5608551014a2aec0688abd0672082c283857900a5082e5608551014a2aec13a80a7041624ec06780cd155e299c1018aad0bee124c1858b3b079616b41fe8a8513d232640c388548417029455d80d1157a0ce41058aaf01a619aa105c2750dea080c0298aad0aea17dc27d830b0bae082c0da40a581a22af419c85530aea15cc27d85590ad614040528aaf01a6033c1d840a581a22af41018487135a02942e988cf07d60fb409f813914ad121e062893b0dea034455e8afb156e00c41868c0304d22c1414681cd090d154e37a80d1157a02cc1aa830d014915460038513935a142606280c7076319ac49d40538dea034455e80b306aa0c2c58d88a108de123c6418346800f034455e8ac106721bd40598073000e289402981650a12144c2b8855106aa0c2c1878abb16360fac20782e787622afa003c0d1157a2b0419c86f5016602ac053800714ce03342b2893b00a200ac03c8abb04ea154c2d78a570c320b9c03646199276029c0e080e5114219041dc8abf0bce048c4f445538dea034455e80b30ae20d54173c313014b2bec55b4079927600ac55780d1157a0ce437a830f052201b40f381eb0382302c556400780e6034455e8ac106721bd405283ad05ce154c46980510002001c49d80cf155e186455d830f052201e40f381ef03d6120c5428bd915591866028893b05d62cc2173c6f501a22af4059857106aa0c4c1878ab715762cc455f82e70ca10296560815f00e6034455e83390dea02cc30c8509014a15c41f5835506160c3c372461982ce1bd4068805112760bac21586188e07046451246f581a22af455f82db156e0b5457d8ab88dcb2c6c55d46a584de17dc18282ab155a120c22f818115091a5640d8aac81a3034449d80d50cd715145334651824a24ea2b1c2e90ac515160928abe8817194407886a487df13ac41a43bd920e1daa17ac84d0955098e20584cb1645083e64485410a8a15341f782f504c5077e21283f90806101426f87fd085620445908b1d077a2d7415384730476090c0808ccd078212ac1598437098e083c4a781df0402117c3fc851d0cd50a9e153810a8cd71e5439e87970d2a19aa34ecacf15e2071c4b843b38766279a1decb990ba22c841c28ba707791a5607b88ee862309a41888afd1832021a322c01117351886265847a8bfb1d9c2fe864518d61c122fec6f50c8a1cd214ac4d5052a0232291c4eb0e791476275834c81270a8c5c48092871b1024139434d8efa0d341c685230ff50e363a880f50392030c3d28803071a14741e482d68a47188431d438d85c61d4431087fb018604c4401840507190b5e16b8798866303c429141d98422076216bc4eb0ffd0a8610981d98336076214ec69d0e2507160e28554832f1c0c23b819702ee33343fe835d16f5065e20483ab0e06065c2df833e832f11dc16b84730e060dfc150818305560a740cb86df03d9065e20484c50982065a14ec187053a06aa0cbc5fd08e2065c0f0849913410b5e1bf837b098a133434a82c30ffa2eea150c37b08e611dc603804d05421c0c26084cd0c1211dc08584631642017c3cf87d50dca0b5c19886790482272a3eac10b0dca250a3cfc6df06d11c4e3f286c304261c4a3cec92915260b6454c47498e5608443754703814e05ec0538401175605ca37ec4a90161145e28b810e8c5f08143174519859e140c2ac856104ce2dcc14684630a3119e60bf821d037e06da0aec15d02b2037c31f45c38d5605b42aac55517021d240cd87128b63137c314820082d719e40b5895b0fc107060e088d0865f0134023892a863301ec040832e81af035c10040b996fe25e203bc0b900ed0c5e18b831887671c0c2d885c3037e1fac1d989028b8724bc1d989008b6316c40e681c714350cb6091832d023a2702278c5c30dfa1e744ea84f08f3b1bf447388ea8f1b2b340df8aa48e1b1e3410c82130e191e3639282110f791b9e3738a311466263c2ab8a2e8dcf0464373427984f21682381c7030766287447f89048dcf29cc4cf8a6f0aae29c22ecc5d913cd1b961e9878d0dca1a6637986990d7a085437346f38de624dc3e5478d8246) (ReplayFast.packedGroup 6 0xf403940d1880611e424e80d0856f28345238111150109ee23c824684df132413c426b87921ed2132c10117fa23545ea4253886e11f2090c1211039093622b86d48493100c1da420f990211441d5412193ce048400b40cf842612e4067406d841e01b43ad420f833e083a123c201007e259a11ac6d517f90856398850d05be0b645614213851220a41cb4211921a25d41db8968841f066c393420d96d202ea105c2330e95080e5aa80d509e107be34782190ce5078e4f3804f802e0cb40f18115009d005e00b88ed039a071c4f041eb89d61ae20f1c32d1895076610982190e29073e071834d04262f7a0e0c21904221cba0dac4ed0fd106a62748bc6830306040af419d8e5e08443f041898426060610c84e90e2105d63738a75199e28d20b2c16b0426051a0b1c6e714e9057e08784e902b72f1c34d4159869625ea0abc1bf1259051e32f895d0cb1050e658845117d50506608874a827b2b8c2e6400b853e002c665804900e701cc1d5413589d21ed2079c40b01e603d4325411b854a11f2015c04b16fa03f40158afe821f1b1c07486ee800f0b3c0034105849a076207fc7790eb103de0618b4c81d709643b540e98186072407386550d8e1bac35682530d69014e07b8b4a806f00dc02940e78bc22452072c6c709ce1bda071c6d30d6d0386367876081a70dec37c40d1807601c4640815a819f067c2298c27046903265ca888504ba0922060c19f043207543058530817733243ba408f8176023a05fc0b517f62d7a057c885011902a61e0863908de1b2a053c4c50702073a052c12f041d028605486dc80b705640ab80cb00b5022e5c98716810f313408780e9074d01e61728c6880ef085410986a280db1a9c0ce86fe80d701ac0d589c51106100c20280ec80d7088435081ab0bfa096c547405b864630ec5f9405787d60c22029c33706260b3c03640518686158a015c4550b79001e4bf80370626016a000c001000e299c0bd800714ce014c55e80771276046c55f812313d23134028800101ba14844508b1900d604fc0578c8d1582295c02b89ad005602d44d28c77156e0c4455d8317068101ae2118bc106f60c7c2f7836c80a3001c53380771276046c55f812313d203745db806b155e01dc49d811b00a62af403c835f00020fd455682031582104455f812313d231341d68057135a02d40288a57191a0cf455d84b1139d01e6000800702f6299a03bc00100e2014c1788abc80e7040407e80e30745015e0038a6716b224ec55f811b024601cc4f4405380a62d6402b40738086053c59c405780a6001c533807713d22d4c021814f14b224ec02b800100e62c9c2c6817480af014c0038a671142015c1928a5880e7046c49d405780ae27a2029c00714ce2c740298ab7135a000458f893b005601cc09f8abf02360b8409189e9189a01e41d684b104da2aec2ed8ab880f301cc0008053156e2c7c49d8abf024627a408d8c4d01ba0b844d680bb00f20b941ec83ba80f3012c09f89ad127600ac4508079055a0aac1cf830b010e140c27d85d70382022646c86b080f32abc4d6845f08b62a140e082010be101ce0008053156e2c7c49d8abf0236048c4f480dd009603f2036c0bb06ae021a029c00100a60b3416e80711275014e029806b800e2c74533405380a624ec4d68aaf00da1564029893b155e26b4035806d8626140c2b681b50796079c0f58a85155a061c40d81e31576120c287406b955e24ec18980370502158427d85d70382073402b89e9009201ac0368ab9023631341dc8c3880db099c19b82b912fe0a34269843117ea1674234406b93d2037408d4053935a000403882eb157e155c55c40358a3604aa003c0010a8a24ec0038a25022216a44f44007800e27a40908abe800f151449d806b0003144c560805314ce034455e841906721bd4059807300f20d542b985710aee140429280070182021c00080350056234c542893b167e2abc106808a800f02244f4805314ce001c09f814300d901e60688abd062601e455b408981a22af4560805314ce106419c86f5016600cc0a3808f156e01e4622808680f3001c0688abd01560c2c187854f1575014e02989e9019a01de49d805782462afa029c0ab056626b4066893b0056001c5608053098a1bd40688abd014e22840708af514ae058c02b80770312179c13281af0352112422f81e7156e0c4c5da855b051901de05582b3135a01cc066893b0056034c55780d1157a2b0419c86f50166070454285d7017e07bc27c82030a022ab4376808901922aea02bc0d3155e02ac15989ad019a24ec37a80d1157a012402581c1150a2adc2eb81ef00132dbc5da400780a613140688abd07d6001c0048a5707e6137c1fe8057135a050c0a28a6713d203340698aaf00ee012402581c1150a080455b81ef06261a5a03bc05307d6001c0048a5700ae26b40a289e9082a04fc26188a101fd015e02983eb0012105452b8007027e031c533814113d203840824009800e04fc02980eb0269001e0688abd1582015c03b8a6701a6033428489ad15820294050800700f22ae40048aba814b02cc0688abd0dea2b0419c8509135a01dc53380cd1276034c55780cf00a6103c1d680a5144a039c08740cf8056161c2c2858909f614042bb85d7010a084c1ac407780a6091c03b40a585ce2b02047c313188a233a03bc703157d))))) (q (q (q (ReplayFast.packedGroup 6 0x8942da8543034e2d8c0cc846105020694131809d0af608a427187290e4908a626a819b09c603920d3c1a5011a12742658c6d0799023612c82250b6a150c0e481a7011a06645b18782834f09640e482250b6a150c046819916c6027423a857b09c61e1c3c48b430699069604e8259044a16d42a181c9034e02340cc81a4834f027423a825909aa069c11483c5078e066c124871a8453096404e81a70452093c27186e103360924392424f89aa08a404e89f48453127421a81a703321184151828108ea0a5412c82250b6a15ec0e484b3086a132c1c98b4106e6171428f41a7813a09640e482250b6a150c0d2cb630472138c39d409d84b210d4057809d044a16d42a18199039204ce11c8b6309c603c4334409d8812027421a80af034a09640e482250b6a150c0cc8b630bf2069c21a84cb03921b4411484c6813b129412c81c9044a16d42a18435015e066404e8a53053e293204ec259044a16d42a18435015e066404e840903921c7c0998228813b08942da854304b210d405781c90332294c2048bd5013908a62628229185e0ea2119cb9319021182112c23309ce138c26a81c9138a183c11280c304b21f5c4da88dd122a319c029867c84670724184822509ca02ec27383e10ee20b8c3b7420d893a2a32103c4cb040d05a6647861c82b3038426c80ba829730fc3da412b8176139437440cf8512067c0e480ce82270e1415f83ba81ef13240ac40d189d604aa05cc0d101720c1c09540d188e604ac089812b04ea0bfc09582cd181a0bf417f80670256093c16683d3056a25a4479803b130611445c98c8100de27440688b890022003c0a582ff03ca03dc0fc862d02aa1a1c32e82a10ccd052e17f8745043209cc576412b85fe1bac033875d059a1f5c095872b04421d240cd8169105e0f4c0a5882509da20dc200842d12b105a617f82cd065e02a62648b21048602a40ef412b8eba0bfc05c88390dd6019c0e4820d012a20941ef80f504da13b428d8837025625140b48688841b0bfc05c88390dd6019c0e4875d105e0f4c3c5822b18862094315868902d203c427a8232817308343ae81c905fe02e441283df064a0e62106c4eb041909ce1a78754841b1f5c35f80b90e8a112417f820d033e072451f40b9817209fc18d40b9817209d418d40b983920bfc18d8449059a067c03380c104e61004171842d0f820f4c49a831101721eaa139c2ff0636072403380c104e50c6e3eb831b065f13b441b431b8eba0c6c192c19f021d0c6e171882f05fe0f4c2008449059a1bac2168067126a0c4440a80b981720a144b14311901e06aa17fc2ff049620f41a6875d08ee20ec23c88390dd61f5c2ee878a861f18d4500430987aa0892125c4e70fad032606484ee82c3058412542ff82c2138c125c4eb0fb105860b0827f04ea11dc0898b21049611e417f830789d61f4217fcc57045613ac3b942fd89d61f0213fc4eb0e8909d627586be84e713a43e7411389d61f4a049c08d0126044c057426d81ea0e5212bcbfd099a179a116c2cd16ad085e12b86ae841b207c3c281c90456067c36c81351862208c27188270992085c3fb82850419085e23b8bf110410836472881283bb1ed407a80e08327030c183406587020df41bf80970122009a00dc00d0035018e032806301c5062e10680e081af2dc41004097804a126c222809681a701fc196409783ba0cb204ac8dd01a6127c04b80950afa11644df89ba81a702541bd84cd012e034c29e8be901ae16dc0c88bad0c2214540c9821715fe0b940a4c243077d035e18480fc81a7025c04a80d706f6133426f840708120e842be85b701a626f423b832f083d034e223879300220f7204bc09501ae0dec5d18c3d197e2fac26f857d0c8a062c0a44095812a09b4117822d01ae0dec1398c3917d50256136822f045a035c04b84070942314c04a83e3004e03f413a8bbe812f09b4069822f045a130c06b84070942314c04a83e3004e03f413f809705fe2fe2136c2fd045a08bc188807b004e09b418788dc86230dec17e822d045e0c44013826d077e08fc147831b03221202188c31b045a08bc17e80d30b4a03f41888be8863708b406b849f08be24aa17ec22d01ae09cc04ac37b094202541b58049125509ce1bd853d09be10241978beb170a0522069c22f101e0bf40698bc10802072c4cc827311b9034e11682fd101e0c6c24f817701a60e3446e431b975205da17ec2fd04a50c4626f81af137d0bf66128401076a08bc1bd84cd01121842129cbc502f1035e06b8253045e126c1928ba901f9035e192849b00960124021899506222e54203812906660bf406b431184a60c4411d819086230c94129804b0092126c26184b50086080401e800d06220c6c160847a8637172c179431183920c94025804901f60c440768995007a004c18d83690ba21fe2192c32515f62faa196ccaf09290c961bd83ba8623126c57c430f86f62d840c84253862215f42218437088a10f424d8beb061e043439689bf004e0a6c129431f804e2f1407e43118afa0c4421b849b06f6133404489bf01b6010c24881fe863720143a9877f10120cc433f4311821a0c3e596857c861709843994309821a0c24172861a8613008c18482ad142e101c36643098996003c0868b2d17cd0c1643c84e085f3259456481c715d50b9e175810885bb105c1e842b98756) (ReplayFast.packedGroup 6 0x2e54021825d00d6032423a80a71719042600084e0820f329446c40e580022d8426340d187fa01a205ac00111a901a603480b5198e1f3a05fc2c700f205ba05cc297054a13fa05bc3e501c501a60688068816b0bfc1668069015202e2051c34f01c501a60d38c0480b30004589402d833e08a2000c00109920972000c1c90ebe00b4461800105d60bbc45f88c5117a155c5ac886e805b0004178875e80130b6c071400386962e1a000c107000602dc26584c90216118c00480590002216c457889f0e0214a45ad84f7063a02dc26584cd176601a44498029005a1b54081887680030164004810b020e000c05180bf016e1c0405a84c909b602dc26581ab0b2205f400886d508c6096c07284f716b606dc12e800081cb1334034802d020632a205fc00909b602dc26580a3035616440be81fd099201640858463020e000c4328859036e14bc240846f0ace0b340864059820e016405f8ca7099613340e3823510ea048c45540bf816e041c02c885b117602dc26584cd024608d443b4009816e03940c38bcb0092002442d8877024622ea004c00901ca061c5e5804d0052132c0d581e703ea042c0838003099202fc0e388a910d6228c5da83130a3211bc45240bf800603940fa81871796013401484cb0356079c08584c90211002607281f50006061c5e5804d009200a426581ab03ce042c08384c9001202fc084c86510a2217c5da83130a3211bc43040bf89b6137419984cb099213340848873119221f40ca82cd017e069410b410988c60424451844f08de231a084c463180613dc27c855d0a022dcc5da846f10e1002605b88b910b621b445a80091805039605b80a31126041c44f885b00061c04264810b08c6132c24082cd0371028e264810700b2042c2318003016e132c26d80e50212219442c8c9d0a5e1204051846f0ace0b34100810d90c228845b988628213042c264810700b203942318003016e132c26d8701021222a424080a308de0b3410088a5176613dc2ae85b316e6229c34188a28213042c083805901ca00bc2318c9d16b613dc05a898481cb118c083800310ae223c086889880b3039402c8857038e223a02cc1cd00b1039605b885b1126070c44f40a38216118c26584c909020b340848107016e0394051889309c617f2051c4630146215c447810d889e11bc44b4109820e000c05b8865115222e444c8701038e049c64e410789961324238847a816b132c264831c8147132c26484cd0219000e1a2875f0006132c26480a311360ba408f847a814705843af82cd000602dc0c2810905da041c0e7815d0496028c27b80b51126261444740b5859a02dc0fd889f038602d2051c0b70aba2d6c05180b71126223c44881c70a510576166824f09ee15745ad8249059a02dc051c15d116e227c45a82670386028a0aec1cd193a057445183af1159073e0018161039e090412581250392222a127c0b7024a22240fd8886849703541fa41fb839a17b20e7c0b709b607ec0e74249912e22541d7889c839f132c264806a830b118c08541618992132c0b0846308f505863af82e910c20bb442f800310ae219c05b885b02c221640c281bf064d06161d7886882c30724120885c82bb02dc45b8c9d114902d616680b700d2049405a8889024601d443b411f859a118c05b886711762334176802f039a02f4465806904ce13dc2ae8b5b08e222ac051c17f0145042626584c905d2120205ac0b7017a02d443641078212217c01c88568007132412e81c9000622f402680b70996133426d81ab0cee2f2c157832101ad000e05b84cb0992133433b81c911662174018848108f60ba41668463117e23140838001038e261400184f7067615745ad88c1057614a41d688b107860d842fb410789ba136c083812306090426018802f1129041e0248184816f2c7426e84cd020e02dc5ac815c816f132412e81c9016e0422083c11f099a04042648161020e198a0b0c0b709ba1324266885316aa235c43f411f899a040405b84c902c20f9c446811f10fd058626e84268213222c26e84db10ba042408f8c4d060904260848880821b06942fe40b7963a042c26584c900d62e845ce862903ce12040e48463075a132426682cd058209746538cad1116230c45f83371476045c15e88bd1102157c086850118ee02dc654410b89921882084c85d022e222a071c0e3021214743d041098e8e1e9a071c7a7069a13ac143873d0392038c05482d70eda310c527810881c70d3429187a70a3a042c24b87a3093a1e5426f83b50e120d3426a82870326030c0b082f701c608840e7819b08ba2a52114c1c90c15069663881a5122a101439141a789c6092a04ec2250b6a072404e41a5844a16d42a181c909aa319c12c867d191203fa09cc299065504d60708b63017504be3e384eb106502be34f80ae8077327c08487b908ee1ef435d803b0269042608487b70f7a138c27487bf0f6a1aec23c803a8213327c3a087bd086213a43da80c3034a1e5c05487b106ea0ad426981a708cd00ee300891501861ecc3b7879700ce07243a0866d02022c0c09c8c87025e059c474803b1902260c05481090c59069623c81a4834f08ac3b741a5834a180448a41a58d761edc0e487411606069448c847d086612943dd41a58e8211e423b87b70f7232ec35d409d92260962046c9b5011a127421a82590392)) (q (ReplayFast.packedGroup 6 0x97409d852a81131b540448c9681e708942da859308a60a040d285a3182223f204bc01100421b6c04b40e9896e082a058c4e30161005600a80688163139c3d680ad813a12845d781a4813b112404e40a98e5e07040ad407994f62c1a033c0010c7d01660d2882c809f0e7c156403380ce038a014c1a10471008e0118b21009e00a42378078805300a459082410046013c1218cb1006602a40ef8b01015a0ecc02c8156815b077c1a28b210476008c12180b108e60bd422a8365015902c61a2847d028a11ac058835d015b08a410140a98052008c590823b027209040278243196200cc061806908f20bb426b890904421ff4202891103c603a402c84eb06f203ca027c24315f60f02011c033164200a409380ad0442008c5e080a90482090c08989e707822f8421284050202013a011c0231732008c056802904422c84093803308ee09bc2d084c5045e08f411f801303a9008e01180ad00520884093803304ea04f4071847706ce0d7c61980e306be0d9c61a83b300b1008e59080ad024e00cc014822100462f0405482410486044c1e08be1084a10140808581002d008e0b9846f02e602b401482211642049c01985a1049e008c0098277039e08f40eacc3903c505ce05680290442049c0198275027a038c23b836706be30cc61a815784420ecc31b86f30dbe05a209ecb210482055a056c10f018604f45e081730152044c0a280ad06060ac405889150856031c0ec4173921202a209ec1e9080610940f4836106ca04f44c68c0d003e1bf209ec127005207a41b2821f06c2038c09e803302e611f40ea86fc82e700a409381e906ca087c1b080e3027a00cc5c481e102e507a60938033005207a423984791712038c606822103c204f40b9c1730d2507a60f48405028a04c20f4c1e908020eac00d813080ef068403b41e98052030c275837501e700ec07985550d86084c35c41d9820203cc47781ea83ab01fc0b985c88327076439b417382e6064c0ea81e9153a0b6455041d595ae0b643bb419382e60b7c169877703d22a920b9c19302e607a44a682d11295064e49681e9129105ce49782d11269051608784eb0b9d049e09380cd16aa17ac0b9412796aa10aa019c029035611e40ef8029164206ac22e8b25149e049c5208cbd011d00a6014803300f6098a097cc1117ee212a019c03300520d1421384df13c604bc1b380b0825f00cc2138029174204bc26f80d7149611f425281e4825f00cc2138b21080a137c0ea8401042a115c103808f848613c2019c029068a075421180d50262236423982f480530754097827908560d2c46c82b3025e07545908279069611bc255848303be0b3457d842b163a09043fe86d50186051458d821503ce01a42088131080a3254058864312ce02cc121802904fa00cc047827f0326282213fc58101e613ac34e83910075023e4fc8ac512c22b9c0e380f280670ce4019808f07da0a444cb408f938e257a019c27f138e23dc4708033011d09f613e828504fe0a0c584428585f203cc4fe428384fe25bc0918a0684ff2c1419a830d09a109f64b98b0b023a291213cc47903bd051620184a1063204c2097c12f042a09d40ea804d08be19dc07189090ffa0aba019c14500660a4448b42758ff20bcc071421583aa2de4592842a83ab0754318822703ab075410a840508061acc1318275016211fc0ef42758d66098c063842a84c7032c1a280b0842b1acc0984157842a279c4fd87690fe60b440ab41d58d6618cc09841939392047447c412f859a077a02cc4eb001500b609c8afe801707243e5829500161f14097874303261ea435e819f005a14c402c8699035608840ea806101c62a6417082df0f3a2a5c2ea8a90825f1af43a1800b052a09f423b812e83271d0c13e84e90f86002c0c9847704f1064e27487c300161f14071834f050a030c03481930f92306c2b7831483271f14071828503261c3c0d086d90ee1064e13e89b1093609fc337400b8f960a54131803b0d7a002c3d4874304fa1f2c14387c90326030c13a847900d219bc07182f70bea0a0c38782210d32066c572845f1529098e302877b0c761f0a005c7430f960a1c35e82630cde09d401d8407001509d613a829484c71f243e582630e1e0a843b8429589d21f0a143c743092e09f43bd87c3050e290433742878ef61f0c24b827f84ea293c01d427d8f96138c3e642798d7a04be09787c5033e072413c803b080209f407783ab05020dbc2cd854b16c61dc213ec7c5033e072465c812e84f304bc21881c901ea246213ac0c300d2014c3b84273818601a2000c00106e10996000826484cf0004354402b800200aa028c00100a1093e000827881130004044424b800231ba124c00112f9036e00080da8453000415442178002246a106c00108d907f600085e480bf000402f41fb80022a8a0fac001162d073e0008ba68373000460941b78002147a0d3c0011759063e000818e830b00042de416f8002307a0b0c0011379057600085c0827300042db412780022c6208fc001098d03260008c7481330264064898b00360d8c1ad80b0813303241b083630132160a086ca6314920fb452e409982f6000420384e1062e0c8c04c8c148193203c2b480c8821700045c640c9800217fc14c8b950192160c262827d02722d6423b827905e503264c584070192083403540c98002) (ReplayFast.packedGroup 6 0x9441178026808b014403580590306030c406804480a3072402c8053025602d462481f502ae0144022405393ea01ac09580f5039201645b485410a9a03cc04180f503922da42a4857f1056014c057408381a20fc4143406b834a06ca02cc0830122044c04b8059003e033c0984059812602440858059015203ac07f806b01de025404680ff0122025c07581130f1e02ac0b8809d0a8215345b3812d02aa032c214409d8122016405480eb01a603fa04ac0e9020a043a035c0910216016405480ff01d608ac12a8b690a821534035825f011901ae03580910216016421b8497094a02541a38c0d13222d1a04ac09101d603fc12a8b690a82025c139837902b6134c25d80590a8e14cc05480e70336056c12a80e7044205040e9846504ba2b7a035c091021601ac02cc091012e09cc07f80eb01620954049824b128a023402282f700b22da42a3859f0909016604880970126092c0468945008a10cc148827306f203fc075822b022603bc04f80f500b21bf40ad84d30a6a0a0466940938122095404b827301fe03ac056813d1695024604e8095138a03fc0468093008a13ac3a782070121027e0b889cc8127251413980ff04b60a24275809301e22d2a04ec095047a023407f81cf03d2027a04ac1c9138a0a2404e8094813f13ac048409d8936032452780a4812b073c4e280ff045609cc03581a109d6029c11081410122078c0cd85470a7613cc0f981f1095e075c1898b91094e09740628adc810710444e240518c2e023200fc01f11ba11e45cf814300a22f0461e86e306d201ee2e8827480a3237400f847908e60e1c1bd82a5052e1154194801d185a0394590401f80f606441bd808302920dec04a80ed09be087c203807b0322048421e8409013a007c200805108fa05dc04a82eb05ca08845f5809f01b21e3a090c4c301ca169c0fd408380f6064411d808301da10241bd811f013a06e4223409d82721b8a041c0ed08120dec00880250c8a107c5f582e5077501ee07684011389007e0768407043e102404a807d003a003403d81b1003e02742fd8133026a020c093401f801a025400e81b1003e03b4204840106f605e400d899b1652107c23b81bd02420512076c2e3107e04ec076837b085e2e8c0c88afb01c904ee171891f17d22e8c077813b0502075209dcba3050202540e4810f18c61a4a076c0c30089034e0ef810e819f0a44056825501d605cc4e28215169603fa052c0a5052213ac0568059012e095410a805301fd029605280450522034c14a80ed080204ec01d80cf01210a5627480e8814b271407f828904b608542008291052a02942758092814b085420080a503650a5605680a500b10a4620289c481030204128428d869219820c1c18300150a2e2d48274847b13ac0534231846208f412840f381e613a40854289839e03aa143c21300d10a16166828c81c70b3c071428385aa038a13fc2d901c509f616f80e284f30f7c071427786a6038a138c2d101c509be1e980e284c70ad4071425987d62d32034c3f300d109461fb8068847b0c040344231871201a2117c38b00d108961ff8068843f0fec034421587f201a2109c38300d1059e0b382dc83b30df40ec420b83922462103c1c90d0107ae011863c81830724060417b804605ea0f4c1c90541074e0e481d2809f09c402741e383922e5a0efc1c918fd016e26f805a83b30dec2c741d584a21d5a050c407014107460e48c56839f13ac3a741c181c22f9405d41a58392310c07f40c3838216642bf89c50c2623740618915026206cc034840306ee06841448397034a13ac09d41c1938a184c46e80c3026201a420181a103660a2c51e808d094a056a0d9c03b09d601620d2c9c5018601a4075825502e6183407f41a1816213ac0694045808a1f9a0c1c04507dd05ce02283bc82b701143784157808a07420a0c0450d4104f60228cb28277011432d4135808a17ca099c0450c4d049e02285c682270114324410b808a20d2079c045106103b602287e281d301143f840d3808a1eba058c045103102be022868c815b011434840a9808a1ce2053c0450e31027602285e8812f01144234093808a19ea048c0450d910236022884f0fdd02261be806880ff02a4388406581321202022c065008a191a032c1a500fe01940cc8259100e08942da85430265019626a806501d901fe27281a500fe024c60b80ae80ff06640d28409044a16d42a1880709aa04d4171808d128a09740538a870215019624e8099053e178a022c1c9013a135405681a5008a13041bf837d044a16d42c9854300ca03b40cc8453089a0a0425b80890936025c196807f030601241188cd30ec5022611285b50b2602b403280ed0332113425b854304620502032c0890c1e01140d28199013a0df411285b5036601a4058844909aa0194219848903ae024423d84410305019602281a5013a02b403287ec811301140d2809d015a019411285b50b26304422981410502243c27380ef19a61f7a032c37d06fe130424d80d300c9011611285b50a86164c0d280ad008a03b404480f301de28141408c1b01d2112a079c08901e60694056804501da08942da8593192e0a0460d874b033e139c3624089834a02b402280ed0812032404e4045844a16d42c981a5015a027422484d503321b5422982810b4603cc0448097035e0114565804902ee))) (q (q (ReplayFast.packedGroup 6 0xe40cf80e1007705b41ed803a807324cc4b08039027e08840f38b9d11c6089c05980850a0615642df80970956126c301800512da017413482848083004c05b823516b22d945b681010c7e037406f8c1500a602fc1008b65046a2db40368041154e170c0588a7480db1a640368a9681831aac07080bb046e20fa05fc2eb0c3502f6120806a808b03dc02240ad83d60112041c197008901de0bd8044805f0114017801300d611dc03b80ad048a020c03085bf031e06f41ec8025184209d400f82ca8107020c57840ad95662b3c58e812514d1020e08e8a3280ef00bc00980230386011423c808300ee08d40608a9711be02fa041c22103562a5a03bc04508ee11e4030801f000e031433b81a705f607645d48425059607dc6268bbb02d1008e0878023007f13ac3514023808a043c23b8479004600c627584e9010500be02280bd0062071c01f802f02fe2cd427c84fd0a4e14fc23c810f015a01dc0e380c2815b068c0f3829c807f02b40098045007e01ac553811d0486287a060c5eb020102b60188013015a007c06080c5954e04746268a1e8183071c05e802f045a18ba05fcaa7024a297a056c04508f2007c030801311b219dc36a825703b211dc2d040318062004c0228477000e007c03080ad017e0e8c13a837f0b4102fe1cf818e815b2b3c08e8c4d144d00c60098c21015a01ac0608045002600c40568477037a02f4544802f166a13e4280810118ee04fc06e8b77144e26bc08b814f14d100c602280ad017e031405e801308ee06f45628a8900622cd427c8501159e0404092813f14d22ddc03a89ae818b01ac060c1cd15122a9c122811d143d02fe6108012815b02b400940b788f20112056c045007f11e411a4013808a02fc0098477141216ac4f580ad11f20bac17789ff13f200fc2af83af141500fe02280bf002611e423b85ab13d602b447c803f035e061c4f7817d018227c410280b703ce14b428081db090603145ee8a02818b011406089f1017e004c23b85ab13d602b447c82ef13f202dc0f38bc916b20152056c0c113e202f405b81e71412004c0e3810f018a01140118b35015a2ef446d40c5840a13f429f821a818302fc0608b3f11f103065048b1d015902fe05f80b70c2227c42df8a09067e18a405688f8817f004c060810f13ca02dc0f3806b017e23e405e802f166a13f429f80c3048227aa061c0bd040a086a05fc0450412004c05b89e508ee02fc4f5862f16b2087402a40c1808a08244f280b7002611dc0e681bf11f227ac05fc18d16b207e205bc045002611e411089f1053a06ac4f2826109d61552058c29d033e0e942aa40139412004c05889ff04fe32c447c40b195f6004e50489f904fa23e40378a0913f209c44ff80130ba102a60548a42815f285453f811502322772056c12502462772054c1111411029e16482c5003e2692052c4550309028e13c80b70f69028601980c0813f001c00f80be813b0114011891e8137001c039409788ee011204ac28313f5024e0228c3f00461ed2048c4e90cd102365d28368810f09dc05186d681071b043ed87dd0862082a01ac0f504da00d2026c4730089011e0d4818080830f3c135400d8fea29dc53f80e314f1001e0228b21003e011c04380450082013420384090c4611e426f80070b622cfc12340078812001c1ce8041009a0bac17884070c46011c2008177043e007c110808302e9001e020804d05d60bc420384090c46011c2008177043e007c1c7800d0442020c3738aef15d22bc44d98a35000e2bca041c69902ee057c0b28189033a02061e7840d150101360228409080205dc020847908ee007c040839d034e00341108c4d031e17640af8168808f10242008177074232c40474041808a1024200840709be05dc0208473009a01ac023839b0742320422a879b047e13c2023c01f0dc60b1c13a8451138608ca020c041081210040bb801f011a011c1738082811b101c020840106d211f4228808b88de09d2023c4090082007c023840102ee087c20383a706d209d41108623026e021c0ba869904de088c15b840d00f901062048401074201ac020823f02ee3204278404187420e6c0358139083e0104040c409080205dc0474047810210242008177003e137c023839d0116020e04384f081030e6c204800d89be011c4f1800d08aa02e43cd400d89be003402389e3080e099c0d7898903ca12940f2847d051e12440db40478746137c2d18cbf074e28140238a19009a2e8406b8bd1040101ae5908044809b011423c8368808f011402383a7074632fc502801f009a09d403581a708e63032035c045074e11e40d3404d808a137c3118b6504f61142023c047074e007c2288275009a083410b404d874e00345028b3c808f011465f8a05074e007c23b804d0136188c0558046809b01141d18477140a0e9c00f86330c5216fc023c27516fa0b2a006c045003e004c29e800d08ee0a6c1d3803d0092010c3198ba10b7e0b2c13a400d8a7a1004008800d001e0284009801f008e0e9c01e8049008601ac31985bf0585011e29e84df009a011c0ff811b094a12fc0dc4079821a059c03c8aab07da295203eccc50ce101ae025806586d209d202cc10f033e1e42029c0230089014603e8080808b0144022861500b1014602c80650089005604482570029001e1db8006808b011414440278462) (ReplayFast.packedGroup 6 0x151c2cb8031107e06ec40b401f91f627cc0e389ec802b00cc05188fa8023000405e809301ea004400b81ab16a216ec05b807a80130004029809d004a001c00f8cb116b22d5403180af0296072403080f5006a01544ec800905d60052003c001000e0eac0318cb109e100960058001003e2d640aa812d00c600040058cb1134e2d540298025007610840544025839207740e0401f80d60004047400b813a01ac012824300a605dc00084f10c522d545ac8cb1001603c402a8013002a007c0b5402580d6090c0298177000213c411d82eb0089007e0788013095a05d200ac9df13b2155c4ed400b80d6090c0298177000213c43148b5516b232c411d80bd002a093c0ba801f0456009401386710c9e19d400583cf03a207bc05b8b93009d009e02982190ca500960bb816b0d161a1405783cf14f229dc01b89a8803f193433282190cd10056029801f0006024c00a8091017500560e4822b183a01f2001cb2d00c900060e48025016e000c000810f002a025c0778053107e027411c85470b2e284c0174003804a02dc04b80ef011500060018101016a00040648225134a009405b823502a618cc2df8661093607fc0eb8ba1029a054402980790052014c001810100020324112814d004a02dc11a849b02a607fc0eb86331742054405a89a50b7e198403c8053004e00e2014c025016e043c013c053107e067c48f40018006009405b8235012e30840008c0903ca009c0fc85bf0955009e01381c9004a02dc0088015012e014c077883f108604bc219859b0182152c40080290e0d009e01280b7012e014c0778087004a02dc001809700ce088405e82350022279c1ed8c3e804b000c4d28053017a01cc22885d104ea2e841b482650037028c02e400380a6007c0038027003603ec07c802506fe0f640448259000600ac04b84a900de09d402b81ed00b60232015c4ab130e027a012c007021200940298027005a006c07c8259000e018c1d18cb10056026403682490946010c01e80408087014c46f8b9d182900f605e81f900ea1762016c02b000e0e8c00d80f901f6014c23e802d02c20a4c18f402d80d608ec016402b800e02141d1402580d60724003805101020e8c0368cb1003603e407d80ef00a608ec12181fd08fa02642dc8069002604b45dc81c10c0e00940e48be500b20d441f48780804b13b4012873e80372df4322805302ee009c05e80430036003c0c280dd049a026c22a84471962025c2ec802b101e088200dc04300362df40298177003e02f407e858b009600f403185d90b96000c13a404396fa19140298177004e007c087804901fa162c025803d0086018c0f2800304ea2e840fc804702d101265be864500a605dc013800f030a0374126809b08aa111c65880970c0e0714407802a804f001c0248089074614f40288081035a0a3c0e581b701b6111406f8027091a0422040c089000e0e8c02880b71936115405c82288093007c6268007012a13041bf83d9099e02045d080a102ba012408380c90a2a1e3c0d580b7000902865aa80bd00a62f8c2ec80108103007c001800700a609d41078b59015a18a415c80b701323054064828d035612540eb80790b861aac040869902c501e60e4807902b1027e055828a812b01ac003823b023e122c084408b80a613a4043c03101c1019603582130149018e121806a80bf03d461f404f84c61e32012c3510e990086385872101421bea00ec4490b8500563b2830a8023014c0204005924600140108011002a01ac081808e802b014c02780250042007402f847d053e332c00a805f009e11f414f80ab093a001c01282c504ea02340658ccb030e0eac21d82210042007c002817d00ae120c035858b048604fc0b4869904de24f410880630a0a28b4536405f803e004400e80210156009402782c506d209d45bf843909fe0014114808680bb279c020404f809e0174250804d0356013c02e849909420784220405d809a009400882ab00a611bc032404f809e01ac23782430781013e02e805306d2013c012801d0042004421f805d09fe047c02f808b0206080a045c0cb015600940448129094a015a027c05d003a0084008843f004a13fc08f804d009e017c101405d8022009400e84ff009a008421f8005015601741618275023e013c043c05f09e10176008804d0042001400f892704ea040c27883b902c1008e0878195010e26dc5738ac50cf22a7a002c0c701aa0334002804d08de09d44938161009e020a002c06b00a6031c06a80cd01560094162847d04ea117c22d81771752001200cc019012a279a002c011004a007427f83d713ae00141208bc28027008c03580130116027c02e839f047606e200cc69d13f609fc00c405d88a2017413a40a58476047a045c09f0046004c228804d17fe022a04fc0230026027c22882750696029a04fc013004601cc23e8085800e1892039cbff014a31da036c45f034d0176237809e8083043c01cc4e909d61b02017c1b51081008e011802f002602f401c804100a601cc485805d00da2482039c01f189901b608c897080bb2504003801f016e094c5dd88df0396255c04b81bf02de24cc0ec81a68083004c01c800716b22db401e80411372133c2ca4041800e0bbc0394039817a004c0178041128202dc11a8101134a24cc0df897112ae1c742df8221016a2444029833f1242)) (q (ReplayFast.packedGroup 3 0x2c002807701aa00640088014800b002402680bd03560884001809700a6001c00d4003817a002400584a5012e0134231800100a632c45ac8b55015a18a4038806f1726001c002800f014607940fc89ab002612f40aa806304b205d4001807f053a003400e80230e1a064c379830f0041004e3148009012e014c056800701462e4c5ac84a500e200140f289ab03f2000432b814713bd002e237800980160004029800917760acc30f80130139005601f810e8027014c02080530026017c0ee401380160024056805311be01dc06a8011016a000405e8013002e066400a80b7003e009420e87b4804b072402983db0316) (q (ReplayFast.packedGroup 1 0x2c001800500c613c40bb807701aa182405a82a6800b014c0028177000a014c5dd800905660004003808318b1001e1108009012e000c02681ab017a) (ReplayFast.packedGroup 0 0xa60004004804d012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18072 : (runProg 6 (evenMask 217) (s18072,get4 s18072 0) p18072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s18072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5678,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1128 u94 94),(R Z7154 u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2386 126),(R Z4432 u96 96)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6194,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1712,(R (R Z7483 u108 108) u111 111),Z1712,Z1712⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z5018 u120 120)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6750,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1914,(R Z7823 u108 108),Z1914,Z1914⟩,Z3373,(R Z5201 u90 90)⟩,⟨⟨(R u1 Z817 1),Z6891,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2119 121),Z3715,(R Z5536 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R Z7211 u108 108),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,(R u64 Z2474 64),(R Z4504 u120 120)⟩,⟨⟨(R u7 Z314 7),Z6410,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1756,(R Z7542 u108 108),Z1756,Z1756⟩,(R u126 Z2818 126),(R Z5071 u84 84)⟩,⟨⟨(R u12 Z559 12),Z6788,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1963,Z3454,(R Z5265 u120 120)⟩,⟨⟨Z882,Z6936,Z882,Z882⟩,Z2180,Z3803,(R Z5593 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5844 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z7279 u108 108),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,(R u121 Z2548 121),Z4666⟩,⟨⟨(R u7 Z343 7),Z6546,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1799,(R Z7594 u111 111),Z1799,Z1799⟩,(R u121 Z2961 121),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z653,Z6813,Z653,Z653⟩,(R u71 Z2007 71),Z3563,(R (R Z5342 u90 90) u96 96)⟩,⟨⟨Z972,Z7040,Z972,Z972⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),Z3881,(R Z5617 u96 96)⟩⟩,⟨⟨⟨Z141,Z6002,Z141,Z141⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7407 u108 108),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,Z2611,(R (R Z4949 u90 90) u120 120)⟩,⟨⟨(R u65 Z421 65),Z6725,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1836,(R Z7693 u108 108),Z1836,Z1836⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5154 u84 84) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6858,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2067,Z3645,(R (R Z5400 u90 90) u120 120)⟩,⟨⟨(R (R Z1073 u87 87) u93 93),Z7082,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,(R u12 Z2258 12),(R (R Z4180 u84 84) u120 120),(R (R Z5635 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,(R Z7163 u108 108),Z1182,Z1182⟩,(R u126 Z2393 126),(R Z4446 u96 96)⟩,⟨⟨Z270,Z6306,Z270,Z270⟩,⟨Z1729,Z7496,Z1729,Z1729⟩,(R (R Z2744 u54 54) u61 61),(R Z5033 u120 120)⟩,⟨⟨(R u12 Z500 12),Z6757,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1923,(R (R Z7837 u108 108) u111 111),Z1923,Z1923⟩,Z3382,(R Z5235 u96 96)⟩,⟨⟨(R u65 Z845 65),Z6896,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2126 121),Z3754,(R (R Z5556 u93 93) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5771 u120 120),Z35,Z35⟩,⟨Z1235,(R Z7223 u108 108),Z1235,Z1235⟩,(R (R Z2504 u111 111) u128 128),Z4554⟩,⟨⟨(R u71 Z319 71),Z6430,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1760,(R Z7558 u111 111),Z1760,Z1760⟩,(R u127 (R u119 Z2868 119) 127),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u12 Z566 12),Z6795,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1971,Z3498,(R Z5282 u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6942 u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2187,Z3823,(R Z5599 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5860 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7293,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2560,(R Z4724 u120 120)⟩,⟨⟨(R u71 Z363 71),Z6610,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1816,(R Z7609 u111 111),Z1816,Z1816⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5125 u84 84) u96 96)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6821,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u119 (R u71 Z2019 71) 119),Z3569,(R (R Z5346 u90 90) u96 96)⟩,⟨⟨Z978,Z7048,Z978,Z978⟩,(R u12 Z2246 12),(R Z4124 u84 84),(R Z5621 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z6018 u111 111),Z164,Z164⟩,⟨(R u1 Z1666 1),Z7418,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4976 u93 93) u120 120)⟩,⟨⟨(R u65 Z428 65),Z6732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u116 Z1850 116),(R Z7708 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5163 u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z6865 u108 108),(R u12 Z770 12),(R u12 Z770 12)⟩,(R Z2077 u120 120),Z3661,(R (R Z5412 u90 90) u120 120)⟩,⟨⟨Z1077,Z7097,Z1077,Z1077⟩,(R u12 Z2262 12),Z4248,(R (R Z5644 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5705 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z7191,Z1193,Z1193⟩,Z2454,(R Z4462 u96 96)⟩,⟨⟨Z290,Z6354,Z290,Z290⟩,⟨Z1741,Z7514,Z1741,Z1741⟩,(R u119 Z2758 119),(R Z5054 u120 120)⟩,⟨⟨(R u12 Z547 12),Z6765,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1931,Z3388,(R Z5240 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z6913 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2151,Z3775,(R (R Z5574 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7241,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u57 Z2509 57),Z4594⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z6454,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1764,Z7581,Z1764,Z1764⟩,(R u57 Z2939 57),(R (R (R Z5102 u84 84) u93 93) u96 96)⟩,⟨⟨Z621,Z6800,Z621,Z621⟩,Z1975,Z3509,Z5296⟩,⟨⟨(R Z915 u90 90),(R Z6978 u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2196,Z3835,(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u12 Z1408 12),Z7302,(R u12 Z1408 12),(R u12 Z1408 12)⟩,(R (R Z2585 u54 54) u58 58),(R Z4911 u84 84)⟩,⟨⟨(R u71 Z367 71),(R Z6674 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1820,(R (R Z7627 u108 108) u111 111),Z1820,Z1820⟩,(R u57 Z3021 57),(R Z5132 u84 84)⟩,⟨⟨Z691,Z6831,Z691,Z691⟩,Z2044,Z3613,(R (R Z5360 u90 90) u120 120)⟩,⟨⟨Z987,Z7061,Z987,Z987⟩,Z2250,(R Z4142 u84 84),(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z6074,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u65 Z1694 65),Z7437,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 (R u116 Z2646 116) 119),(R Z4984 u96 96)⟩,⟨⟨(R u12 Z452 12),Z6737,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u116 Z1863 116),(R Z7723 u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3326,(R Z5176 u84 84)⟩,⟨⟨Z799,(R Z6874 u108 108),Z799,Z799⟩,(R Z2082 u120 120),Z3689,(R (R Z5512 u93 93) u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7123,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2342 u111 111) u125 125),(R Z4286 u90 90),(R (R Z5650 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5750 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R Z7199 u111 111),Z1200,Z1200⟩,Z2463,Z4485⟩,⟨⟨Z294,Z6382,Z294,Z294⟩,⟨Z1749,(R Z7518 u108 108),Z1749,Z1749⟩,(R u126 Z2806 126),(R Z5064 u84 84)⟩,⟨⟨(R u12 Z553 12),Z6779,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1953,Z3427,(R Z5245 u96 96)⟩,⟨⟨Z864,Z6925,Z864,Z864⟩,(R (R Z2162 u46 46) u58 58),Z3782,(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5825 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7265,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2541 121),Z4614⟩,⟨⟨(R u7 Z337 7),Z6514,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1788,Z7590,Z1788,Z1788⟩,(R u57 Z2947 57),(R (R Z5116 u84 84) u96 96)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6807,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R u7 Z1986 7),Z3524,(R Z5310 u120 120)⟩,⟨⟨(R Z941 u27 27),(R Z7018 u108 108),(R Z941 u27 27),(R Z941 u27 27)⟩,Z2230,Z3864,(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u12 Z1413 12),Z7398,(R u12 Z1413 12),(R u12 Z1413 12)⟩,Z2596,(R Z4924 u96 96)⟩,⟨⟨Z386,Z6719,Z386,Z386⟩,⟨Z1827,(R Z7663 u108 108),Z1827,Z1827⟩,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z5142 u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z6835 u108 108),(R Z702 u94 94),(R Z702 u94 94)⟩,Z2055,Z3635,(R Z5380 u90 90)⟩,⟨⟨Z1032,Z7074,Z1032,Z1032⟩,Z2254,(R Z4162 u84 84),(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6130,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1701 65),(R Z7470 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2706 116),(R (R Z4988 u96 96) u120 120)⟩,⟨⟨Z473,Z6743,Z473,Z473⟩,⟨Z1893,(R Z7800 u111 111),Z1893,Z1893⟩,Z3352,(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z6886,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R u57 Z2095 57),Z3696,(R (R (R Z5518 u93 93) u96 96) u120 120)⟩,⟨⟨(R Z1123 u94 94),Z7147,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2377 126),(R (R Z4412 u93 93) u120 120),Z5665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5684 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z7158,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2388 126),(R Z4434 u96 96)⟩,⟨⟨Z267,Z6206,Z267,Z267⟩,⟨Z1723,Z7490,Z1723,Z1723⟩,Z2719,Z5019⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6751,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1919,(R Z7824 u111 111),Z1919,Z1919⟩,Z3375,(R (R Z5205 u90 90) u120 120)⟩,⟨⟨(R u1 Z823 1),Z6893,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2121 121),Z3733,(R (R Z5539 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z7216,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2495,Z4518⟩,⟨⟨(R u7 Z316 7),Z6418,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1757,Z7547,Z1757,Z1757⟩,(R Z2821 u120 120),(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R u12 Z561 12),(R Z6789 u108 108),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1966,Z3456,Z5268⟩,⟨⟨Z887,Z6938,Z887,Z887⟩,(R Z2183 u108 108),Z3805,(R Z5594 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5847 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z7283 u108 108),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,(R u121 Z2550 121),(R Z4682 u120 120)⟩,⟨⟨(R u7 Z344 7),Z6550,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1813,Z7605,Z1813,Z1813⟩,(R u121 Z2962 121),(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z654,(R Z6814 u108 108),Z654,Z654⟩,(R u71 Z2010 71),Z3564,(R (R Z5343 u90 90) u96 96)⟩,⟨⟨Z973,Z7042,Z973,Z973⟩,Z2243,Z3939,(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z6006,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7408 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2613,(R Z4950 u90 90)⟩,⟨⟨(R u65 Z422 65),Z6726,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1845,Z7705,Z1845,Z1845⟩,(R u64 (R u62 Z3275 62) 64),(R Z5155 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z6859 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2069,Z3647,(R Z5401 u90 90)⟩,⟨⟨(R Z1074 u93 93),Z7084,(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2259,(R Z4182 u84 84),(R Z5636 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5695 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1183,(R Z7164 u111 111),Z1183,Z1183⟩,(R u126 Z2394 126),(R Z4450 u96 96)⟩,⟨⟨Z271,Z6310,Z271,Z271⟩,⟨Z1734,(R Z7497 u108 108),Z1734,Z1734⟩,(R u119 Z2746 119),(R Z5039 u120 120)⟩,⟨⟨(R Z519 u27 27),Z6759,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1924,(R (R Z7843 u108 108) u111 111),Z1924,Z1924⟩,Z3384,(R Z5236 u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z6897 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2128 121),Z3756,(R (R Z5563 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5772,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),(R Z7224 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2505 u108 108) u111 111) u128 128),Z4562⟩,⟨⟨(R u71 Z322 71),(R Z6434 u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1761,(R (R Z7561 u108 108) u111 111),Z1761,Z1761⟩,(R (R u119 (R Z2874 u87 87) 119) u120 120),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u12 Z572 12),Z6796,(R u12 Z572 12),(R u12 Z572 12)⟩,Z1972,Z3501,(R Z5289 u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6955 u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2188 u108 108),Z3829,(R Z5600 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5863 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,Z7297,Z1394,Z1394⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z364 71),(R Z6614 u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1817,Z7613,Z1817,Z1817⟩,(R u126 (R u121 Z2996 121) 126),(R Z5127 u84 84)⟩,⟨⟨Z679,Z6822,Z679,Z679⟩,(R u119 (R u71 Z2022 71) 119),Z3570,(R (R Z5348 u90 90) u96 96)⟩,⟨⟨Z981,(R Z7049 u108 108),Z981,Z981⟩,Z2247,(R (R Z4126 u84 84) u90 90),(R (R Z5622 u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6050,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u1 Z1672 1),(R Z7419 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u119 (R u116 Z2640 116) 119),(R Z4979 u96 96)⟩,⟨⟨(R u65 Z430 65),Z6733,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u116 Z1854 116),(R Z7709 u111 111),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z5169 u84 84) u120 120)⟩,⟨⟨(R u12 Z771 12),(R Z6866 u111 111),(R u12 Z771 12),(R u12 Z771 12)⟩,Z2078,Z3663,(R (R Z5415 u90 90) u120 120)⟩,⟨⟨Z1079,Z7102,Z1079,Z1079⟩,Z2295,(R (R Z4262 u90 90) u96 96),(R Z5645 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5709,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,Z7195,Z1195,Z1195⟩,Z2459,(R Z4464 u96 96)⟩,⟨⟨Z291,Z6358,Z291,Z291⟩,⟨Z1743,Z7515,Z1743,Z1743⟩,(R u119 Z2761 119),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u12 Z548 12),Z6766,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1937,Z3390,(R Z5241 u96 96)⟩,⟨⟨(R u65 Z854 65),Z6918,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2157 u46 46) u58 58),Z3776,(R (R Z5584 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5808 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7243,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u57 Z2512 57),Z4598⟩,⟨⟨Z334,Z6494,Z334,Z334⟩,⟨Z1771,Z7583,Z1771,Z1771⟩,(R u57 Z2940 57),(R (R Z5104 u84 84) u93 93)⟩,⟨⟨Z632,Z6801,Z632,Z632⟩,Z1976,Z3512,(R Z5300 u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6988 u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2198,Z3854,(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1409,(R Z7303 u108 108),Z1409,Z1409⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4914 u84 84)⟩,⟨⟨(R u71 Z368 71),Z6713,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1822,(R Z7639 u108 108),Z1822,Z1822⟩,(R u57 Z3032 57),(R (R Z5135 u84 84) u120 120)⟩,⟨⟨Z696,Z6832,Z696,Z696⟩,Z2047,Z3620,(R Z5361 u90 90)⟩,⟨⟨(R Z992 u52 52),Z7063,(R Z992 u52 52),(R Z992 u52 52)⟩,(R u12 Z2251 12),(R Z4146 u84 84),(R Z5627 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6082,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1695 65),Z7439,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2694 116),(R Z4985 u96 96)⟩,⟨⟨(R u12 Z453 12),Z6740,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1866 u108 108),(R (R Z7727 u108 108) u111 111),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3335,(R (R Z5180 u84 84) u120 120)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z6875 u111 111),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,Z2083,Z3690,(R (R Z5513 u93 93) u96 96)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7124 u108 108),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2344 u111 111) u125 125),(R Z4308 u90 90),(R Z5660 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,Z7202,Z1203,Z1203⟩,(R u64 Z2464 64),Z4486⟩,⟨⟨Z295,(R Z6386 u108 108),Z295,Z295⟩,⟨Z1753,(R Z7527 u108 108),Z1753,Z1753⟩,(R u126 Z2807 126),(R Z5066 u84 84)⟩,⟨⟨(R u12 Z554 12),Z6780,(R u12 Z554 12),(R u12 Z554 12)⟩,Z1957,Z3433,Z5248⟩,⟨⟨Z875,Z6927,Z875,Z875⟩,Z2167,Z3783,(R Z5590 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5829 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R Z7268 u108 108),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,(R u121 Z2542 121),Z4650⟩,⟨⟨(R u7 Z338 7),(R Z6518 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1789,Z7591,Z1789,Z1789⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R Z650 u93 93),Z6808,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u7 Z1990 7),Z3531,(R (R (R Z5337 u90 90) u93 93) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z7027 u108 108),(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z3866,(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u12 Z1414 12),Z7400,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u116 Z2598 116),Z4927⟩,⟨⟨(R u1 Z398 1),Z6720,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1829,(R Z7669 u108 108),Z1829,Z1829⟩,(R u126 Z3204 126),(R Z5148 u84 84)⟩,⟨⟨(R Z703 u94 94),(R Z6836 u111 111),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2057,Z3641,(R Z5384 u90 90)⟩,⟨⟨Z1046,Z7075,Z1046,Z1046⟩,(R u12 Z2255 12),(R Z4166 u84 84),(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6138,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1703 65),(R Z7475 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z4989 u96 96)⟩,⟨⟨Z484,(R Z6744 u108 108),Z484,Z484⟩,⟨Z1894,(R Z7808 u108 108),Z1894,Z1894⟩,Z3353,(R Z5197 u90 90)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z6887,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,(R u121 Z2112 121),Z3708,(R (R Z5519 u93 93) u96 96)⟩,⟨⟨(R Z1124 u94 94),(R Z7148 u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2380 126),(R Z4416 u93 93),(R Z5669 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5685,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R Z7159 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2390 126),(R Z4436 u96 96)⟩,⟨⟨Z268,(R Z6218 u108 108),Z268,Z268⟩,⟨Z1724,Z7491,Z1724,Z1724⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5026 u120 120)⟩,⟨⟨(R Z491 u90 90),Z6753,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1920,(R (R Z7827 u108 108) u111 111),Z1920,Z1920⟩,Z3378,(R Z5206 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6894,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2123 121),Z3752,(R Z5543 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5765 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z7217,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,(R (R (R Z2501 u108 108) u111 111) u128 128),Z4530⟩,⟨⟨(R u7 Z317 7),Z6422,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1758,(R Z7548 u108 108),Z1758,Z1758⟩,(R u127 (R u119 Z2862 119) 127),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u12 Z564 12),Z6793,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1968,Z3472,(R Z5274 u120 120)⟩,⟨⟨Z897,Z6939,Z897,Z897⟩,(R Z2185 u108 108),Z3806,(R (R Z5595 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5848,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1375 91),(R Z7284 u111 111),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2551 121),Z4688⟩,⟨⟨(R u71 Z361 71),(R Z6554 u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1814,Z7607,Z1814,Z1814⟩,(R u121 Z2963 121),(R (R Z5123 u84 84) u96 96)⟩,⟨⟨Z657,(R Z6815 u111 111),Z657,Z657⟩,(R u119 (R u71 Z2013 71) 119),Z3566,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨Z975,Z7046,Z975,Z975⟩,Z2244,Z4088,(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z6010,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1659,Z7412,Z1659,Z1659⟩,Z2629,(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u65 Z424 65),(R Z6727 u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u116 Z1847 116),Z7706,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5158 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6860 u111 111),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2071,Z3649,(R (R Z5405 u90 90) u120 120)⟩,⟨⟨(R (R Z1075 u87 87) u93 93),Z7090,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,(R u12 Z2260 12),Z4206,(R (R Z5640 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5699 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,(R (R Z7167 u108 108) u111 111),Z1184,Z1184⟩,Z2402,(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z287,(R Z6334 u108 108),Z287,Z287⟩,⟨Z1735,(R Z7508 u108 108),Z1735,Z1735⟩,Z2751,Z5040⟩,⟨⟨(R u91 Z535 91),(R Z6760 u108 108),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1925,Z3385,(R Z5237 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z6898 u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2131,Z3757,(R (R Z5569 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5786 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7234 u108 108),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2506 u108 108) u128 128),Z4566⟩,⟨⟨(R u71 Z326 71),(R Z6438 u111 111),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1762,Z7568,Z1762,Z1762⟩,(R u64 Z2898 64),(R (R (R Z5085 u84 84) u90 90) u120 120)⟩,⟨⟨Z599,Z6798,Z599,Z599⟩,Z1973,Z3505,Z5292⟩,⟨⟨(R Z913 u84 84),Z6961,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2189,Z3830,(R (R Z5605 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5866 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1405,Z7299,Z1405,Z1405⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u71 Z365 71),(R Z6638 u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1818,(R Z7614 u108 108),Z1818,Z1818⟩,(R u126 (R u121 Z2997 121) 126),(R Z5128 u84 84)⟩,⟨⟨Z685,(R Z6825 u108 108),Z685,Z685⟩,Z2030,Z3589,(R (R (R Z5349 u90 90) u96 96) u120 120)⟩,⟨⟨Z982,Z7058,Z982,Z982⟩,Z2248,(R (R Z4138 u84 84) u96 96),(R Z5623 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6058,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z1689 65),(R Z7430 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2642 116),(R Z4981 u96 96)⟩,⟨⟨(R u65 Z431 65),Z6734,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u116 Z1856 116),Z7713,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u64 (R u62 Z3280 62) 64),(R Z5172 u84 84)⟩,⟨⟨(R u12 Z777 12),Z6869,(R u12 Z777 12),(R u12 Z777 12)⟩,(R Z2079 u120 120),Z3665,(R (R Z5509 u93 93) u96 96)⟩,⟨⟨Z1082,(R Z7103 u108 108),Z1082,Z1082⟩,Z2310,(R Z4274 u90 90),(R (R Z5647 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5729 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1197,Z7197,Z1197,Z1197⟩,(R u64 Z2460 64),Z4474⟩,⟨⟨Z292,Z6370,Z292,Z292⟩,⟨Z1744,Z7516,Z1744,Z1744⟩,(R Z2770 u125 125),(R Z5061 u84 84)⟩,⟨⟨(R u12 Z550 12),Z6768,(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R Z1945 u46 46) u54 54),Z3424,(R Z5243 u96 96)⟩,⟨⟨(R u65 Z856 65),Z6922,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2159 u46 46) u58 58),Z3778,(R Z5587 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5814 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1312 u58 58),(R Z7244 u108 108),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u121 Z2535 121),(R Z4610 u120 120)⟩,⟨⟨(R u7 Z335 7),Z6502,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1773,(R Z7584 u108 108),Z1773,Z1773⟩,(R u57 Z2941 57),(R (R (R Z5112 u84 84) u93 93) u120 120)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z6802 u108 108),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u7 Z1981 7),Z3519,Z5301⟩,⟨⟨(R Z938 u27 27),Z6996,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2204,Z3859,(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u12 Z1410 12),(R Z7316 u108 108),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u116 Z2589 116),(R (R Z4918 u84 84) u120 120)⟩,⟨⟨(R u71 Z369 71),Z6717,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1823,(R Z7648 u108 108),Z1823,Z1823⟩,Z3071,(R Z5138 u84 84)⟩,⟨⟨(R Z699 u94 94),Z6833,(R Z699 u94 94),(R Z699 u94 94)⟩,Z2052,Z3632,(R Z5365 u90 90)⟩,⟨⟨(R Z996 u52 52),(R Z7064 u108 108),(R Z996 u52 52),(R Z996 u52 52)⟩,(R u12 Z2252 12),(R Z4150 u84 84),(R Z5628 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6118,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1698 65),(R Z7440 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2695 116),(R Z4986 u96 96)⟩,⟨⟨(R u12 Z456 12),Z6741,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1871,Z7798,Z1871,Z1871⟩,Z3337,(R Z5181 u84 84)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z6878 u108 108) u111 111),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R u57 Z2086 57),Z3691,(R (R Z5514 u93 93) u96 96)⟩,⟨⟨Z1108,Z7145,Z1108,Z1108⟩,(R (R Z2345 u111 111) u125 125),(R (R Z4370 u93 93) u96 96),Z5663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,Z7204,Z1205,Z1205⟩,(R u64 Z2471 64),Z4490⟩,⟨⟨Z296,(R Z6390 u111 111),Z296,Z296⟩,⟨Z1754,Z7539,Z1754,Z1754⟩,(R u126 Z2815 126),(R Z5067 u84 84)⟩,⟨⟨(R u12 Z555 12),Z6782,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1961,Z3437,Z5249⟩,⟨⟨Z877,(R Z6928 u108 108),Z877,Z877⟩,Z2169,Z3786,(R Z5591 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5835 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1369 91),Z7273,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u121 Z2544 121),Z4654⟩,⟨⟨(R u7 Z340 7),Z6538,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1790,Z7592,Z1790,Z1790⟩,(R u121 Z2952 121),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6810,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u7 Z1992 7),Z3547,(R (R Z5340 u90 90) u96 96)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z7038,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z3868,(R (R Z5614 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z7405,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,(R u116 Z2599 116),Z4929⟩,⟨⟨(R u65 Z415 65),Z6723,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1831,Z7689,Z1831,Z1831⟩,(R u126 Z3205 126),(R Z5150 u84 84)⟩,⟨⟨(R Z704 u94 94),Z6856,(R Z704 u94 94),(R Z704 u94 94)⟩,Z2058,Z3642,(R (R Z5394 u90 90) u120 120)⟩,⟨⟨Z1056,Z7077,Z1056,Z1056⟩,Z2256,(R Z4170 u84 84),(R Z5633 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6150,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1704 65),(R Z7476 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z4999 u120 120)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6745 u111 111),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1900,(R (R Z7812 u108 108) u111 111),Z1900,Z1900⟩,Z3357,(R Z5198 u90 90)⟩,⟨⟨Z811,Z6888,Z811,Z811⟩,(R u121 Z2115 121),Z3712,(R (R Z5529 u93 93) u120 120)⟩,⟨⟨(R Z1126 u94 94),(R Z7149 u111 111),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2382 126),(R Z4422 u96 96),Z5673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5690 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1141 7),(R Z7160 u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2391 126),(R Z4442 u96 96)⟩,⟨⟨Z269,Z6294,Z269,Z269⟩,⟨Z1726,Z7494,Z1726,Z1726⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z5032⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6756,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1921,(R Z7833 u108 108),Z1921,Z1921⟩,Z3380,(R (R Z5232 u93 93) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6895,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2125 121),Z3753,(R (R Z5548 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5766,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),Z7222,(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,(R (R (R Z2503 u108 108) u111 111) u128 128),Z4548⟩,⟨⟨(R u71 Z318 71),Z6426,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1759,(R Z7557 u108 108),Z1759,Z1759⟩,(R u127 (R u119 Z2865 119) 127),(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R u12 Z565 12),Z6794,(R u12 Z565 12),(R u12 Z565 12)⟩,Z1969,Z3489,Z5279⟩,⟨⟨Z909,Z6941,Z909,Z909⟩,(R Z2186 u108 108),Z3809,(R Z5596 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5850 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R Z7287 u108 108) u111 111),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,Z2556,(R Z4722 u120 120)⟩,⟨⟨(R u71 Z362 71),Z6602,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1815,(R Z7608 u108 108),Z1815,Z1815⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R Z5124 u84 84) u96 96) u120 120)⟩,⟨⟨Z663,Z6818,Z663,Z663⟩,(R u71 Z2016 71),Z3568,(R (R Z5345 u90 90) u96 96)⟩,⟨⟨Z976,Z7047,Z976,Z976⟩,Z2245,Z4116,(R Z5620 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z6014 u108 108),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u1 Z1663 1),Z7413,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2634 u52 52) u55 55),(R Z4971 u93 93)⟩,⟨⟨(R u65 Z427 65),Z6731,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1848,Z7707,Z1848,Z1848⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5162 u84 84) u120 120)⟩,⟨⟨Z758,Z6864,Z758,Z758⟩,Z2074,Z3651,(R Z5406 u90 90)⟩,⟨⟨Z1076,Z7096,Z1076,Z1076⟩,(R u12 Z2261 12),Z4218,(R Z5641 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5702 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,Z7188,Z1187,Z1187⟩,Z2423,(R (R Z4460 u96 96) u120 120)⟩,⟨⟨Z289,Z6350,Z289,Z289⟩,⟨Z1740,Z7512,Z1740,Z1740⟩,(R u119 Z2757 119),(R Z5044 u120 120)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z6761 u111 111),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,Z1928,Z3386,(R Z5238 u96 96)⟩,⟨⟨(R u65 Z851 65),Z6906,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2136,Z3763,(R Z5570 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5793 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7240,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2507,Z4582⟩,⟨⟨(R u71 Z329 71),Z6450,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1763,Z7578,Z1763,Z1763⟩,(R (R (R Z2901 u52 52) u54 54) u55 55),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z609,Z6799,Z609,Z609⟩,Z1974,Z3506,(R Z5295 u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6966,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2194,Z3833,(R Z5606 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5869 u120 120),Z88,Z88⟩,⟨(R u12 Z1406 12),Z7300,(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u71 Z366 71),(R Z6642 u111 111),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1819,(R Z7623 u108 108),Z1819,Z1819⟩,(R u57 Z3020 57),(R Z5129 u84 84)⟩,⟨⟨Z689,Z6829,Z689,Z689⟩,Z2042,Z3596,(R (R Z5350 u90 90) u96 96)⟩,⟨⟨Z984,Z7060,Z984,Z984⟩,(R u12 Z2249 12),(R (R Z4140 u84 84) u96 96),(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6062,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u65 Z1692 65),Z7436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 (R u116 Z2645 116) 119),(R Z4982 u96 96)⟩,⟨⟨Z440,Z6735,Z440,Z440⟩,⟨(R u116 Z1860 116),(R Z7714 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3318,(R (R Z5175 u84 84) u120 120)⟩,⟨⟨Z782,(R Z6871 u111 111),Z782,Z782⟩,(R Z2081 u120 120),Z3677,(R (R Z5511 u93 93) u96 96)⟩,⟨⟨Z1088,Z7113,Z1088,Z1088⟩,(R (R Z2320 u46 46) u61 61),(R Z4278 u90 90),(R Z5648 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5735 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1199,(R Z7198 u108 108),Z1199,Z1199⟩,Z2461,Z4478⟩,⟨⟨Z293,Z6374,Z293,Z293⟩,⟨Z1746,Z7517,Z1746,Z1746⟩,(R u126 Z2803 126),(R Z5062 u84 84)⟩,⟨⟨(R u12 Z551 12),Z6773,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1952,Z3425,(R (R Z5244 u96 96) u120 120)⟩,⟨⟨Z859,Z6924,Z859,Z859⟩,(R (R Z2161 u46 46) u58 58),Z3780,(R Z5588 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5820 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7245 u111 111),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2538 121),(R Z4612 u120 120)⟩,⟨⟨(R u7 Z336 7),Z6506,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1787,Z7589,Z1787,Z1787⟩,(R u57 Z2946 57),(R (R Z5115 u84 84) u96 96)⟩,⟨⟨(R Z647 u79 79),(R Z6803 u111 111),(R Z647 u79 79),(R Z647 u79 79)⟩,(R u7 Z1984 7),Z3521,(R Z5307 u120 120)⟩,⟨⟨Z940,Z7011,Z940,Z940⟩,Z2207,Z3861,(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u12 Z1411 12),Z7322,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R u116 Z2590 116),(R Z4921 u90 90)⟩,⟨⟨(R u71 Z370 71),Z6718,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1825,Z7660,Z1825,Z1825⟩,(R (R Z3095 u52 52) u58 58),(R Z5141 u84 84)⟩,⟨⟨(R Z701 u94 94),Z6834,(R Z701 u94 94),(R Z701 u94 94)⟩,Z2053,Z3633,(R (R Z5379 u90 90) u120 120)⟩,⟨⟨Z1023,Z7072,Z1023,Z1023⟩,Z2253,(R Z4154 u84 84),(R (R Z5629 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6126,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1700 65),(R Z7464 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2700 116),(R Z4987 u96 96)⟩,⟨⟨Z459,Z6742,Z459,Z459⟩,⟨Z1879,(R Z7799 u108 108),Z1879,Z1879⟩,Z3351,(R (R Z5190 u84 84) u120 120)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z6884,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,(R u57 Z2089 57),Z3692,(R (R Z5517 u93 93) u96 96)⟩,⟨⟨Z1115,Z7146,Z1115,Z1115⟩,(R Z2346 u125 125),(R Z4394 u93 93),Z5664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z7210,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,Z2472,(R Z4502 u120 120)⟩,⟨⟨Z298,Z6406,Z298,Z298⟩,⟨Z1755,Z7541,Z1755,Z1755⟩,(R u126 Z2816 126),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u12 Z557 12),Z6786,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1962,Z3443,(R Z5255 u120 120)⟩,⟨⟨Z879,Z6935,Z879,Z879⟩,Z2171,Z3801,(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5840 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1370 91),(R Z7274 u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 Z2547 121),(R Z4662 u120 120)⟩,⟨⟨(R u7 Z341 7),Z6542,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1793,(R Z7593 u108 108),Z1793,Z1793⟩,(R u121 Z2953 121),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z652,Z6811,Z652,Z652⟩,(R u7 Z1995 7),Z3550,(R (R Z5341 u90 90) u96 96)⟩,⟨⟨Z971,Z7039,Z971,Z971⟩,(R (R Z2239 u108 108) u123 123),Z3875,(R Z5615 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5998,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z7406,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u116 Z2602 116),Z4930⟩,⟨⟨(R u65 Z418 65),Z6724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1833,Z7690,Z1833,Z1833⟩,(R u126 Z3207 126),(R Z5151 u84 84)⟩,⟨⟨(R u7 Z714 7),Z6857,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2061,Z3644,(R Z5397 u90 90)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z7078 u108 108),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u12 Z2257 12),(R (R Z4178 u84 84) u120 120),(R Z5634 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6154 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1706,(R Z7479 u108 108),Z1706,Z1706⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z5000⟩,⟨⟨(R Z488 u76 76),Z6749,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1902,(R Z7819 u108 108),Z1902,Z1902⟩,Z3372,(R Z5199 u90 90)⟩,⟨⟨(R u1 Z814 1),Z6890,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2117 121),Z3713,(R Z5530 u93 93)⟩,⟨⟨(R Z1127 u94 94),Z7153,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2384 126),(R Z4424 u96 96),(R Z5677 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18072 ok18072)
